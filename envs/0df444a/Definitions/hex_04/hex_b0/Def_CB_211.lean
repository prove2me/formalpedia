-- Prove2me | Definitions.hex_04.hex_b0.Def_CB_211
-- name    : CB_211
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:55:59.331781+00:00
-- url     : https://prove2.me/theorems/04b0be1d-f77f-53d6-bb6f-5f796541fc2f
-- title:
--   Coordinating Boundaries library, part 211
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.GLOB.PolyG1`, `Solutions.GLOB.PolyG2` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_189`, `Definitions.Def_CB_28`, `Definitions.Def_CB_60`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_64.hex_83.Def_CB_189
import Definitions.hex_2e.hex_e8.Def_CB_28
import Definitions.hex_ab.hex_19.Def_CB_60

section
open Classical Turing Turing.MultiTapeTM
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP)
theorem lenU' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {l : γ → List α}
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).length) encIn encUnary :=
  (ComputableInPolyTime.length_list encA).comp hl
theorem lenB' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {l : γ → List α}
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).length) encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp (lenU' hl)
theorem rangeB' {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (n x)) encIn (encList encNat) := by
  have h1 := ComputableInPolyTime.range.comp hn
  have h2 : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encIn encUnary)
  have h3 := ComputableInPolyTime.mapWithInput (f := fun _ a => a) h1 h2
  simpa using h3
@[fun_prop]
theorem sumN' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ}
    (hf : ComputableInPolyTime f encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (f x).sum) encIn encNat :=
  (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.binary_sum).comp hf
theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
theorem size_le_self' (n : ℕ) : Nat.size n ≤ n := by
  rw [Nat.size_le]
  exact Nat.lt_two_pow_self
theorem prod_poly : ComputableInPolyTime (fun l : List ℕ => l.prod) (encList encNat) encNat := by
  have heq : (fun l : List ℕ => l.prod) = fun l => l.foldl (· * ·) 1 := by
    funext l; exact List.prod_eq_foldl
  rw [heq]
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (list := fun l : List ℕ => l) (init := fun _ => 1) (step := fun _ c a => c * a)
    (by fun_prop) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun l => (encList encNat l).length)
    ⟨PolyBounded.of_forall_le 1 1 (fun L => by nlinarith), ?_⟩
  intro l c a ha
  simp only [len_encNat]
  have h1 := size_mul_le c a
  have h2 := elem_le encNat l a ha
  rw [len_encNat] at h2
  omega
@[fun_prop]
theorem prod' {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (l x).prod) encIn encNat :=
  prod_poly.comp hl
abbrev encIA : IArc ↪ List Bool := encPair encNat (encPair encNat (encPair (encOption encNat) encNat))
abbrev encDag : List IArc ↪ List Bool := encList encIA
abbrev encIdags : List (List (Bool × List IArc)) ↪ List Bool := encList (encList (encPair encBool encDag))
abbrev encPre : Pre ↪ List Bool := encPair encNat (encPair encNat (encPair (encList encBool) encIdags))
theorem dProd_poly : ComputableInPolyTime dProd encOut encNat := by
  unfold dProd
  have hB : ComputableInPolyTime (fun d : OutL => d.2.2.1) encOut (encList (encList encSt)) := by fun_prop
  have hf : ComputableInPolyTime (fun p : OutL × List StL =>
      p.2.flatMap fun st => st.2.2.map fun a => max a.2.2.2.2 1)
      (encPair encOut (encList encSt)) (encList encNat) := by
    have h1 : ComputableInPolyTime (fun p : OutL × List StL => p.2) (encPair encOut (encList encSt))
      (encList encSt) := by fun_prop
    have h2 : ComputableInPolyTime (fun q : (OutL × List StL) × StL =>
        q.2.2.2.map fun a => max a.2.2.2.2 1) (encPair (encPair encOut (encList encSt)) encSt)
        (encList encNat) := by
      have h3 : ComputableInPolyTime (fun q : (OutL × List StL) × StL => q.2.2.2)
          (encPair (encPair encOut (encList encSt)) encSt) (encList encWArc) := by fun_prop
      have h4 : ComputableInPolyTime (fun r : ((OutL × List StL) × StL) × WArc => max r.2.2.2.2.2 1)
          (encPair (encPair (encPair encOut (encList encSt)) encSt) encWArc) encNat := by
        exact max_bin (by fun_prop) (by fun_prop)
      exact ComputableInPolyTime.mapWithInput h3 h4
    exact ComputableInPolyTime.flatMapWithInput h1 h2
  exact prod' (ComputableInPolyTime.flatMapWithInput hB hf)
@[fun_prop]
theorem dProd' {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL}
    (hd : ComputableInPolyTime d encIn encOut) :
    ComputableInPolyTime (fun x => dProd (d x)) encIn encNat :=
  dProd_poly.comp hd
@[fun_prop]
theorem iw' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → ℕ} {a : γ → WArc}
    (hD : ComputableInPolyTime D encIn encNat) (ha : ComputableInPolyTime a encIn encWArc) :
    ComputableInPolyTime (fun x => iw (D x) (a x)) encIn encNat := by
  unfold iw; fun_prop
@[fun_prop]
theorem massPos' {γ : Type} {encIn : γ ↪ List Bool} {m : γ → ℕ × ℕ}
    (hm : ComputableInPolyTime m encIn encP2) :
    ComputableInPolyTime (fun x => massPos (m x)) encIn encBool := by
  unfold massPos
  simp only [Bool.decide_and]
  fun_prop
theorem idags_poly : ComputableInPolyTime idags encOut encIdags := by
  unfold idags
  have hB : ComputableInPolyTime (fun d : OutL => d.2.2.1) encOut (encList (encList encSt)) := by fun_prop
  have hf : ComputableInPolyTime (fun p : OutL × List StL =>
      p.2.map fun st => (massPos st.2.1, st.2.2.map (iarc (dProd p.1))))
      (encPair encOut (encList encSt)) (encList (encPair encBool encDag)) := by
    have h1 : ComputableInPolyTime (fun p : OutL × List StL => p.2) (encPair encOut (encList encSt))
      (encList encSt) := by fun_prop
    have h2 : ComputableInPolyTime (fun q : (OutL × List StL) × StL =>
        (massPos q.2.2.1, q.2.2.2.map (iarc (dProd q.1.1))))
        (encPair (encPair encOut (encList encSt)) encSt) (encPair encBool encDag) := by
      have h3 : ComputableInPolyTime (fun q : (OutL × List StL) × StL => q.2.2.2)
          (encPair (encPair encOut (encList encSt)) encSt) (encList encWArc) := by fun_prop
      have h4 : ComputableInPolyTime (fun r : ((OutL × List StL) × StL) × WArc => iarc (dProd r.1.1.1) r.2)
          (encPair (encPair (encPair encOut (encList encSt)) encSt) encWArc) encIA := by
        unfold iarc; fun_prop
      have h5 := ComputableInPolyTime.mapWithInput (f := fun q (a : WArc) => iarc (dProd q.1.1) a) h3 h4
      have h6 : ComputableInPolyTime (fun q : (OutL × List StL) × StL => massPos q.2.2.1)
          (encPair (encPair encOut (encList encSt)) encSt) encBool := by fun_prop
      exact h6.prod h5
    exact ComputableInPolyTime.mapWithInput h1 h2
  exact ComputableInPolyTime.mapWithInput hB hf
@[fun_prop]
theorem idags' {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL}
    (hd : ComputableInPolyTime d encIn encOut) :
    ComputableInPolyTime (fun x => idags (d x)) encIn encIdags :=
  idags_poly.comp hd
@[fun_prop]
theorem hiL' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {k : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => hiL (pl x) (k x)) encIn encNat := by
  unfold hiL; fun_prop
@[fun_prop]
theorem loL' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {k : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => loL (pl x) (k x)) encIn encNat := by
  unfold loL; fun_prop
@[fun_prop]
theorem blL' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {L : γ → LInst} {j : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => blL (pl x) (L x) (j x)) encIn encNat := by
  unfold blL
  have h1 : ComputableInPolyTime (fun x => (pl x).2) encIn (encList encNat) := by fun_prop
  have hr := rangeB' (lenU' h1)
  have ht : ComputableInPolyTime (fun p : γ × ℕ => decide (hiL (pl p.1) p.2 ≤ (job (L p.1) (j p.1)).2.1))
      (encPair encIn encNat) encBool := by fun_prop
  exact lenB' (ComputableInPolyTime.filterWithInput hr ht)
@[fun_prop]
theorem brL' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {L : γ → LInst} {j : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => brL (pl x) (L x) (j x)) encIn encNat := by
  unfold brL
  have h1 : ComputableInPolyTime (fun x => (pl x).2) encIn (encList encNat) := by fun_prop
  have hr := rangeB' (lenU' h1)
  have ht : ComputableInPolyTime (fun p : γ × ℕ => decide (hiL (pl p.1) p.2 < (job (L p.1) (j p.1)).2.2))
      (encPair encIn encNat) encBool := by fun_prop
  exact lenB' (ComputableInPolyTime.filterWithInput hr ht)
@[fun_prop]
theorem globL' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {L : γ → LInst} {j : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => globL (pl x) (L x) (j x)) encIn encBool := by
  unfold globL; fun_prop
theorem mkPre' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {d : γ → OutL} {L : γ → LInst}
    {q : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hd : ComputableInPolyTime d encIn encOut)
    (hL : ComputableInPolyTime L encIn encL) (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime (fun x => mkPre (pl x) (d x) (L x) (q x)) encIn encPre := by
  unfold mkPre
  have h1 : ComputableInPolyTime (fun x => (L x).2) encIn (encList encT) := by fun_prop
  have hr := rangeB' (lenU' h1)
  have hg : ComputableInPolyTime (fun p : γ × ℕ => globL (pl p.1) (L p.1) p.2)
      (encPair encIn encNat) encBool := by fun_prop
  have hm := ComputableInPolyTime.mapWithInput (f := fun x k => globL (pl x) (L x) k) hr hg
  have ha : ComputableInPolyTime (fun x => q x * dProd (d x)) encIn encNat := by fun_prop
  have hb : ComputableInPolyTime (fun x => q x - 2) encIn encNat := by fun_prop
  exact ha.prod (hb.prod (hm.prod (idags' hd)))
end CoordBoundaries.Throughput.GLOB
end

section
open Classical Turing Turing.MultiTapeTM
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP)
abbrev encCand : Cand ↪ List Bool := encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))
abbrev encSt7 : St ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair (encList encNat) encNat)))))
abbrev encPJ : Pre × ℕ ↪ List Bool := encPair encPre encNat
section Gen
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop]
theorem dagI' {pre : γ → Pre} {B si : γ → ℕ} (hp : ComputableInPolyTime pre encIn encPre)
    (hB : ComputableInPolyTime B encIn encNat) (hsi : ComputableInPolyTime si encIn encNat) :
    ComputableInPolyTime (fun x => dagI (pre x) (B x) (si x)) encIn encDag := by
  unfold dagI
  have h1 : ComputableInPolyTime (fun x => (pre x).2.2.2.getD (B x) []) encIn
      (encList (encPair encBool encDag)) := getD_bin [] (by fun_prop) hB
  have h2 := getD_bin (false, []) h1 hsi
  fun_prop
@[fun_prop]
theorem inI' {G : γ → List IArc} {u : γ → ℕ} (hG : ComputableInPolyTime G encIn encDag)
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime (fun x => inI (G x) (u x)) encIn encDag := by
  unfold inI
  have ht : ComputableInPolyTime (fun p : γ × IArc => p.2.2.1 == u p.1) (encPair encIn encIA) encBool := by
    fun_prop
  exact ComputableInPolyTime.filterWithInput hG ht
@[fun_prop]
theorem outI' {G : γ → List IArc} {u : γ → ℕ} (hG : ComputableInPolyTime G encIn encDag)
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime (fun x => outI (G x) (u x)) encIn encDag := by
  unfold outI
  have ht : ComputableInPolyTime (fun p : γ × IArc => p.2.1 == u p.1) (encPair encIn encIA) encBool := by
    fun_prop
  exact ComputableInPolyTime.filterWithInput hG ht
@[fun_prop]
theorem wsI' {l : γ → List IArc} (hl : ComputableInPolyTime l encIn encDag) :
    ComputableInPolyTime (fun x => wsI (l x)) encIn (encList encNat) := by
  unfold wsI
  have hf : ComputableInPolyTime (fun p : γ × IArc => p.2.2.2.2) (encPair encIn encIA) encNat := by fun_prop
  exact ComputableInPolyTime.mapWithInput (f := fun _ a => a.2.2.2) hl hf
@[fun_prop]
theorem nz' {w : γ → List ℕ} (hw : ComputableInPolyTime w encIn (encList encNat)) :
    ComputableInPolyTime (fun x => nz (w x)) encIn (encList encNat) := by
  unfold nz; fun_prop
end Gen
theorem candsI_poly : ComputableInPolyTime (fun x : Pre × ℕ => candsI x.1 x.2) encPJ (encList encCand) := by
  unfold candsI
  have hc : ComputableInPolyTime (fun x : Pre × ℕ => x.1.2.2.1.getD x.2 false) encPJ encBool := by
    fun_prop
  have hI : ComputableInPolyTime (fun x : Pre × ℕ => x.1.2.2.2) encPJ encIdags := by fun_prop
  have hr := rangeB' (lenU' hI)
  have hf : ComputableInPolyTime (fun p : (Pre × ℕ) × ℕ =>
      (List.range (p.1.1.2.2.2.getD p.2 []).length).flatMap fun si =>
        if ((p.1.1.2.2.2.getD p.2 []).getD si (false, [])).1 then
          (((p.1.1.2.2.2.getD p.2 []).getD si (false, [])).2.filter fun a => a.2.2.1 == some p.1.2).map
            fun a => (p.2, si, a.1, a.2.1, p.1.1.2.1 * a.2.2.2)
        else []) (encPair encPJ encNat) (encList encCand) := by
    have hbl : ComputableInPolyTime (fun p : (Pre × ℕ) × ℕ => p.1.1.2.2.2.getD p.2 [])
        (encPair encPJ encNat) (encList (encPair encBool encDag)) := getD_bin [] (by fun_prop) (by fun_prop)
    have hr2 := rangeB' (lenU' hbl)
    have hg : ComputableInPolyTime (fun q : ((Pre × ℕ) × ℕ) × ℕ =>
        if ((q.1.1.1.2.2.2.getD q.1.2 []).getD q.2 (false, [])).1 then
          (((q.1.1.1.2.2.2.getD q.1.2 []).getD q.2 (false, [])).2.filter fun a => a.2.2.1 == some q.1.1.2).map
            fun a => (q.1.2, q.2, a.1, a.2.1, q.1.1.1.2.1 * a.2.2.2)
        else []) (encPair (encPair encPJ encNat) encNat) (encList encCand) := by
      have hst : ComputableInPolyTime (fun q : ((Pre × ℕ) × ℕ) × ℕ =>
          (q.1.1.1.2.2.2.getD q.1.2 []).getD q.2 (false, [])) (encPair (encPair encPJ encNat) encNat)
          (encPair encBool encDag) :=
        getD_bin (false, []) (getD_bin [] (by fun_prop) (by fun_prop)) (by fun_prop)
      have hb : ComputableInPolyTime (fun q : ((Pre × ℕ) × ℕ) × ℕ =>
          ((q.1.1.1.2.2.2.getD q.1.2 []).getD q.2 (false, [])).1) (encPair (encPair encPJ encNat) encNat)
          encBool := by fun_prop
      have hG : ComputableInPolyTime (fun q : ((Pre × ℕ) × ℕ) × ℕ =>
          ((q.1.1.1.2.2.2.getD q.1.2 []).getD q.2 (false, [])).2) (encPair (encPair encPJ encNat) encNat)
          encDag := by fun_prop
      have ht : ComputableInPolyTime (fun r : (((Pre × ℕ) × ℕ) × ℕ) × IArc => r.2.2.2.1 == some r.1.1.1.2)
          (encPair (encPair (encPair encPJ encNat) encNat) encIA) encBool := by fun_prop
      have hfl := ComputableInPolyTime.filterWithInput (test := fun q (a : IArc) => a.2.2.1 == some q.1.1.2) hG ht
      have hm : ComputableInPolyTime (fun r : (((Pre × ℕ) × ℕ) × ℕ) × IArc =>
          (r.1.1.2, r.1.2, r.2.1, r.2.2.1, r.1.1.1.1.2.1 * r.2.2.2.2))
          (encPair (encPair (encPair encPJ encNat) encNat) encIA) encCand := by fun_prop
      have hmap := ComputableInPolyTime.mapWithInput
        (f := fun q (a : IArc) => (q.1.2, q.2, a.1, a.2.1, q.1.1.1.2.1 * a.2.2.2)) hfl hm
      exact ComputableInPolyTime.ite' hb hmap (by fun_prop)
    exact ComputableInPolyTime.flatMapWithInput (f := fun p si =>
        if ((p.1.1.2.2.2.getD p.2 []).getD si (false, [])).1 then
          (((p.1.1.2.2.2.getD p.2 []).getD si (false, [])).2.filter fun a => a.2.2.1 == some p.1.2).map
            fun a => (p.2, si, a.1, a.2.1, p.1.1.2.1 * a.2.2.2)
        else []) hr2 hg
  have hfm := ComputableInPolyTime.flatMapWithInput (f := fun (x : Pre × ℕ) B =>
      (List.range (x.1.2.2.2.getD B []).length).flatMap fun si =>
        if ((x.1.2.2.2.getD B []).getD si (false, [])).1 then
          (((x.1.2.2.2.getD B []).getD si (false, [])).2.filter fun a => a.2.2.1 == some x.2).map
            fun a => (B, si, a.1, a.2.1, x.1.2.1 * a.2.2.2)
        else []) hr hf
  exact ComputableInPolyTime.ite' hc hfm (by fun_prop)
@[fun_prop]
theorem candsI' {γ : Type} {encIn : γ ↪ List Bool} {pre : γ → Pre} {j : γ → ℕ}
    (hp : ComputableInPolyTime pre encIn encPre) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => candsI (pre x) (j x)) encIn (encList encCand) :=
  candsI_poly.comp (hp.prod hj)
@[fun_prop]
theorem w0' {γ : Type} {encIn : γ ↪ List Bool} {pre : γ → Pre} {j : γ → ℕ}
    (hp : ComputableInPolyTime pre encIn encPre) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => w0 (pre x) (j x)) encIn (encList encNat) := by
  unfold w0
  have hc := candsI' hp hj
  have hm : ComputableInPolyTime (fun x => (candsI (pre x) (j x)).map fun c => c.2.2.2.2) encIn
      (encList encNat) := by
    have hf : ComputableInPolyTime (fun p : γ × Cand => p.2.2.2.2.2) (encPair encIn encCand) encNat := by
      fun_prop
    exact ComputableInPolyTime.mapWithInput (f := fun _ c => c.2.2.2.2) hc hf
  fun_prop
@[fun_prop]
theorem wtsS' {γ : Type} {encIn : γ ↪ List Bool} {pre : γ → Pre} {j : γ → ℕ} {s : γ → St}
    (hp : ComputableInPolyTime pre encIn encPre) (hj : ComputableInPolyTime j encIn encNat)
    (hs : ComputableInPolyTime s encIn encSt7) :
    ComputableInPolyTime (fun x => wtsS (pre x) (j x) (s x)) encIn (encList encNat) := by
  unfold wtsS; fun_prop
section Gen2
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem stc {s : γ → St} (hs : ComputableInPolyTime s encIn encSt7) :
    ComputableInPolyTime (fun x => (s x).1) encIn encNat ∧
    ComputableInPolyTime (fun x => (s x).2.1) encIn encNat ∧
    ComputableInPolyTime (fun x => (s x).2.2.1) encIn encNat ∧
    ComputableInPolyTime (fun x => (s x).2.2.2.1) encIn encNat ∧
    ComputableInPolyTime (fun x => (s x).2.2.2.2.1) encIn encNat ∧
    ComputableInPolyTime (fun x => (s x).2.2.2.2.2.1) encIn (encList encNat) ∧
    ComputableInPolyTime (fun x => (s x).2.2.2.2.2.2) encIn encNat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop
theorem mkS' {ph B si nd ah ct : γ → ℕ} {lb : γ → List ℕ}
    (h1 : ComputableInPolyTime ph encIn encNat) (h2 : ComputableInPolyTime B encIn encNat)
    (h3 : ComputableInPolyTime si encIn encNat) (h4 : ComputableInPolyTime nd encIn encNat)
    (h5 : ComputableInPolyTime ah encIn encNat) (h6 : ComputableInPolyTime lb encIn (encList encNat))
    (h7 : ComputableInPolyTime ct encIn encNat) :
    ComputableInPolyTime (fun x => mkS (ph x) (B x) (si x) (nd x) (ah x) (lb x) (ct x)) encIn encSt7 :=
  h1.prod (h2.prod (h3.prod (h4.prod (h5.prod (h6.prod h7)))))
@[fun_prop]
theorem settleB' {pre : γ → Pre} {j : γ → ℕ} {s : γ → St}
    (hp : ComputableInPolyTime pre encIn encPre) (hj : ComputableInPolyTime j encIn encNat)
    (hs : ComputableInPolyTime s encIn encSt7) :
    ComputableInPolyTime (fun x => settleB (pre x) (j x) (s x)) encIn encSt7 := by
  obtain ⟨hph, hB, hsi, hnd, hah, hlb, hct⟩ := stc hs
  have hdag := dagI' hp hB hsi
  have hlen := lenB' hdag
  have hsum := sumN' (wsI' (inI' hdag hnd))
  have hl1 : ComputableInPolyTime (fun x => (dagI (pre x) (s x).2.1 (s x).2.2.1).length - 1) encIn encNat :=
    ComputableInPolyTime.binary_sub' hlen (ComputableInPolyTime.const 1)
  have a1 := ComputableInPolyTime.binary_le' hl1 hct
  have a2 := ComputableInPolyTime.binary_le' hsum (ComputableInPolyTime.const 0)
  have c1 := ComputableInPolyTime.binary_le' (ComputableInPolyTime.binary_le' hph (ComputableInPolyTime.const 1) |>
    fun _ => hph) (ComputableInPolyTime.const 1)
  have c1a := ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) hph
  have c2 := ComputableInPolyTime.binary_le' hnd (ComputableInPolyTime.const 0)
  have hj1 : ComputableInPolyTime (fun x => (s x).2.2.2.2.2.1 ++ [j x]) encIn (encList encNat) :=
    ComputableInPolyTime.listAppend' hlb (by fun_prop)
  have hT2 := mkS' (ph := fun _ => 2) (nd := fun x => (s x).2.2.2.2.1) (ah := fun _ => 0)
    (ComputableInPolyTime.const 2) hB hsi hah (ComputableInPolyTime.const 0) hj1 hct
  have hT4 := mkS' (ph := fun _ => 4) (ComputableInPolyTime.const 4) hB hsi hnd hah hlb hct
  have key := ComputableInPolyTime.ite' c1 (ComputableInPolyTime.ite' c1a
    (ComputableInPolyTime.ite' c2 hT2 (ComputableInPolyTime.ite' a1 hT4
      (ComputableInPolyTime.ite' a2 hT4 hs))) hs) hs
  refine (congrArg (fun f => ComputableInPolyTime f encIn encSt7) ?_).mpr key
  funext x
  unfold settleB
  simp only [decide_eq_true_eq]
  by_cases h1 : (s x).1 = 1
  · rw [if_pos h1, if_pos (le_of_eq h1), if_pos (ge_of_eq h1)]
    by_cases h2 : (s x).2.2.2.1 = 0
    · rw [if_pos h2, if_pos (le_of_eq h2)]
    · rw [if_neg h2, if_neg (show ¬ (s x).2.2.2.1 ≤ 0 by omega)]
      by_cases h3 : (dagI (pre x) (s x).2.1 (s x).2.2.1).length - 1 ≤ (s x).2.2.2.2.2.2
      · rw [if_pos (Or.inl h3), if_pos h3]
      · rw [if_neg h3]
        by_cases h4 : (wsI (inI (dagI (pre x) (s x).2.1 (s x).2.2.1) (s x).2.2.2.1)).sum = 0
        · rw [if_pos (Or.inr h4), if_pos (le_of_eq h4)]
        · rw [if_neg (show ¬ ((dagI (pre x) (s x).2.1 (s x).2.2.1).length - 1 ≤ (s x).2.2.2.2.2.2 ∨
            (wsI (inI (dagI (pre x) (s x).2.1 (s x).2.2.1) (s x).2.2.2.1)).sum = 0) by tauto),
            if_neg (show ¬ (wsI (inI (dagI (pre x) (s x).2.1 (s x).2.2.1) (s x).2.2.2.1)).sum ≤ 0 by omega)]
  · rw [if_neg h1]
    by_cases h5 : (s x).1 ≤ 1
    · rw [if_pos h5, if_neg (by omega)]
    · rw [if_neg h5]
@[fun_prop]
theorem settleF' {pre : γ → Pre} {s : γ → St}
    (hp : ComputableInPolyTime pre encIn encPre) (hs : ComputableInPolyTime s encIn encSt7) :
    ComputableInPolyTime (fun x => settleF (pre x) (s x)) encIn encSt7 := by
  obtain ⟨hph, hB, hsi, hnd, hah, hlb, hct⟩ := stc hs
  have hdag := dagI' hp hB hsi
  have hlen := lenB' hdag
  have hsum := sumN' (wsI' (outI' hdag hnd))
  have hl1 : ComputableInPolyTime (fun x => (dagI (pre x) (s x).2.1 (s x).2.2.1).length - 1) encIn encNat :=
    ComputableInPolyTime.binary_sub' hlen (ComputableInPolyTime.const 1)
  have a1 := ComputableInPolyTime.binary_le' hl1 hct
  have a2 := ComputableInPolyTime.binary_le' hsum (ComputableInPolyTime.const 0)
  have c1 := ComputableInPolyTime.binary_le' hph (ComputableInPolyTime.const 2)
  have c1a := ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 2) hph
  have hT3 := mkS' (ph := fun _ => 3) (ComputableInPolyTime.const 3) hB hsi hnd hah hlb hct
  have key := ComputableInPolyTime.ite' c1 (ComputableInPolyTime.ite' c1a
    (ComputableInPolyTime.ite' a1 hT3 (ComputableInPolyTime.ite' a2 hT3 hs)) hs) hs
  refine (congrArg (fun f => ComputableInPolyTime f encIn encSt7) ?_).mpr key
  funext x
  unfold settleF
  simp only [decide_eq_true_eq]
  by_cases h1 : (s x).1 = 2
  · rw [if_pos (le_of_eq h1), if_pos (ge_of_eq h1)]
    by_cases h3 : (dagI (pre x) (s x).2.1 (s x).2.2.1).length - 1 ≤ (s x).2.2.2.2.2.2
    · rw [if_pos ⟨h1, Or.inl h3⟩, if_pos h3]
    · rw [if_neg h3]
      by_cases h4 : (wsI (outI (dagI (pre x) (s x).2.1 (s x).2.2.1) (s x).2.2.2.1)).sum = 0
      · rw [if_pos ⟨h1, Or.inr h4⟩, if_pos (le_of_eq h4)]
      · rw [if_neg (show ¬ ((s x).1 = 2 ∧ ((dagI (pre x) (s x).2.1 (s x).2.2.1).length - 1 ≤ (s x).2.2.2.2.2.2 ∨
            (wsI (outI (dagI (pre x) (s x).2.1 (s x).2.2.1) (s x).2.2.2.1)).sum = 0)) by tauto),
            if_neg (show ¬ (wsI (outI (dagI (pre x) (s x).2.1 (s x).2.2.1) (s x).2.2.2.1)).sum ≤ 0 by omega)]
  · rw [if_neg (show ¬ ((s x).1 = 2 ∧ ((dagI (pre x) (s x).2.1 (s x).2.2.1).length - 1 ≤ (s x).2.2.2.2.2.2 ∨
        (wsI (outI (dagI (pre x) (s x).2.1 (s x).2.2.1) (s x).2.2.2.1)).sum = 0)) by tauto)]
    by_cases h5 : (s x).1 ≤ 2
    · rw [if_pos h5, if_neg (by omega)]
    · rw [if_neg h5]
@[fun_prop]
theorem settle' {pre : γ → Pre} {j : γ → ℕ} {s : γ → St}
    (hp : ComputableInPolyTime pre encIn encPre) (hj : ComputableInPolyTime j encIn encNat)
    (hs : ComputableInPolyTime s encIn encSt7) :
    ComputableInPolyTime (fun x => settle (pre x) (j x) (s x)) encIn encSt7 := by
  unfold settle; exact settleF' hp (settleB' hp hj hs)
@[fun_prop]
theorem toList' {o : γ → Option ℕ} (ho : ComputableInPolyTime o encIn (encOption encNat)) :
    ComputableInPolyTime (fun x => (o x).toList) encIn (encList encNat) := by
  have heq : (fun x => (o x).toList) = fun x => if (o x).isSome then [(o x).getD 0] else [] := by
    funext x; cases o x <;> rfl
  rw [heq]
  have h1 : ComputableInPolyTime (fun x => (o x).isSome) encIn encBool :=
    ComputableInPolyTime.optionIsSome ho
  have h3 : ComputableInPolyTime (fun x => [(o x).getD 0]) encIn (encList encNat) := by fun_prop
  exact ComputableInPolyTime.ite' h1 h3 (by fun_prop)
theorem stepS' {pre : γ → Pre} {j : γ → ℕ} {s : γ → St} {i : γ → ℕ}
    (hp : ComputableInPolyTime pre encIn encPre) (hj : ComputableInPolyTime j encIn encNat)
    (hs : ComputableInPolyTime s encIn encSt7) (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => stepS (pre x) (j x) (s x) (i x)) encIn encSt7 := by
  unfold stepS
  simp only []
  have hc : ComputableInPolyTime (fun x => (candsI (pre x) (j x)).getD (i x - 1) (0, 0, 0, 0, 0)) encIn
      encCand := getD_bin _ (candsI' hp hj) (by fun_prop)
  have he1 : ComputableInPolyTime (fun x => (inI (dagI (pre x) (s x).2.1 (s x).2.2.1) (s x).2.2.2.1).getD (i x) dArc)
      encIn encIA := getD_bin _ (by fun_prop) hi
  have he2 : ComputableInPolyTime (fun x => (outI (dagI (pre x) (s x).2.1 (s x).2.2.1) (s x).2.2.2.1).getD (i x) dArc)
      encIn encIA := getD_bin _ (by fun_prop) hi
  unfold mkS
  fun_prop
end Gen2
end CoordBoundaries.Throughput.GLOB
end


