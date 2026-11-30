-- Prove2me | Definitions.hex_f6.hex_49.Def_CB_123
-- name    : CB_123
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:50:35.762797+00:00
-- url     : https://prove2.me/theorems/f649970a-57b7-571f-a0b0-91a84167e35c
-- title:
--   Coordinating Boundaries library, part 123
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R3.PolyA`, `Solutions.R3.PolyB`, `Solutions.R3.PolyC`, `Solutions.R3.PolyD`, `Solutions.R3.PolyE`, `Solutions.R3.PolyF`, `Solutions.R3.PolyG` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_122`, `Definitions.Def_CB_28`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_2b.hex_50.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeOptionPrimitives
import Definitions.hex_b1.hex_4e.Def_CB_122
import Definitions.hex_2e.hex_e8.Def_CB_28

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le encT encP2 encPP)
abbrev encD : Dat ↪ List Bool := encPair encPL (encPair encCfg (encPair encXQ encPiL))
abbrev encE : CfgEntry ↪ List Bool := encPair (encList encNat) encS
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
@[fun_prop]
theorem hiP' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {k : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => hiP (pl x) (k x)) encIn encNat := by
  unfold hiP; fun_prop
@[fun_prop]
theorem blN' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst} {j : γ → ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => blN (D x) (L x) (j x)) encIn encNat := by
  unfold blN
  have h1 : ComputableInPolyTime (fun x => (D x).1.2) encIn (encList encNat) := by fun_prop
  have hr := rangeB' (lenU' h1)
  have ht : ComputableInPolyTime (fun p : γ × ℕ => decide (hiP (D p.1).1 p.2 ≤ (job (L p.1) (j p.1)).2.1))
      (encPair encIn encNat) encBool := by fun_prop
  exact lenB' (ComputableInPolyTime.filterWithInput hr ht)
@[fun_prop]
theorem brN' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst} {j : γ → ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => brN (D x) (L x) (j x)) encIn encNat := by
  unfold brN
  have h1 : ComputableInPolyTime (fun x => (D x).1.2) encIn (encList encNat) := by fun_prop
  have hr := rangeB' (lenU' h1)
  have ht : ComputableInPolyTime (fun p : γ × ℕ => decide (hiP (D p.1).1 p.2 < (job (L p.1) (j p.1)).2.2))
      (encPair encIn encNat) encBool := by fun_prop
  exact lenB' (ComputableInPolyTime.filterWithInput hr ht)
theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
theorem prodL_poly : ComputableInPolyTime prodL (encList encNat) encNat := by
  unfold prodL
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
theorem prodL' {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => prodL (l x)) encIn encNat :=
  prodL_poly.comp hl
@[fun_prop]
theorem cdw' {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List (ℕ × ℕ)}
    (hl : ComputableInPolyTime l encIn (encList encP2)) :
    ComputableInPolyTime (fun x => cdw (l x)) encIn (encList encNat) := by
  unfold cdw
  have hp : ComputableInPolyTime (fun x => prodL ((l x).map fun e => max e.2 1)) encIn encNat := by
    fun_prop
  have hf : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) =>
      if p.2.2 = 0 then 0 else p.2.1 * (prodL ((l p.1).map fun e => max e.2 1) / p.2.2))
      (encPair encIn encP2) encNat := by
    have hp' := hp.comp (ComputableInPolyTime.fst encIn encP2)
    fun_prop
  exact ComputableInPolyTime.mapWithInput hl hf
@[fun_prop]
theorem fixW' {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => fixW (l x)) encIn (encList encNat) := by
  unfold fixW; fun_prop
@[fun_prop]
theorem entry' {γ : Type} {encIn : γ ↪ List Bool} {cfg : γ → CfgL} {k i : γ → ℕ}
    (hc : ComputableInPolyTime cfg encIn encCfg) (hk : ComputableInPolyTime k encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => entry (cfg x) (k x) (i x)) encIn encE := by
  unfold entry
  exact getD_bin _ (getD_bin _ hc hk) hi
theorem clenU' {γ : Type} {encIn : γ ↪ List Bool} {cfg : γ → CfgL} {k : γ → ℕ}
    (hc : ComputableInPolyTime cfg encIn encCfg) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => clen (cfg x) (k x)) encIn encUnary := by
  unfold clen
  exact lenU' (getD_bin _ hc hk)
@[fun_prop]
theorem rowW' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => rowW (D x) (k x)) encIn (encList encNat) := by
  unfold rowW
  have hc : ComputableInPolyTime (fun x => (D x).2.1) encIn encCfg := by fun_prop
  have hr := rangeB' (clenU' hc hk)
  have hf : ComputableInPolyTime (fun p : γ × ℕ => ((D p.1).2.2.1.getD (k p.1) []).getD p.2 (0, 1))
      (encPair encIn encNat) encP2 := by
    have hx : ComputableInPolyTime (fun p : γ × ℕ => (D p.1).2.2.1) (encPair encIn encNat) encXQ := by
      fun_prop
    have hk' : ComputableInPolyTime (fun p : γ × ℕ => k p.1) (encPair encIn encNat) encNat := by
      fun_prop
    exact getD_bin _ (getD_bin _ hx hk') (ComputableInPolyTime.snd encIn encNat)
  exact cdw' (ComputableInPolyTime.mapWithInput hr hf)
@[fun_prop]
theorem totN' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => totN (D x) (k x)) encIn encNat := by
  unfold totN; fun_prop
@[fun_prop]
theorem massN' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {k j : γ → ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hk : ComputableInPolyTime k encIn encNat)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => massN (D x) (k x) (j x)) encIn encNat := by
  unfold massN
  have hc : ComputableInPolyTime (fun x => (D x).2.1) encIn encCfg := by fun_prop
  have hr := rangeB' (clenU' hc hk)
  have ht : ComputableInPolyTime (fun p : γ × ℕ => decide (j p.1 ∈ (entry (D p.1).2.1 (k p.1) p.2).1))
      (encPair encIn encNat) encBool := by
    have he : ComputableInPolyTime (fun p : γ × ℕ => entry (D p.1).2.1 (k p.1) p.2)
        (encPair encIn encNat) encE := by fun_prop
    have he1 : ComputableInPolyTime (fun p : γ × ℕ => (entry (D p.1).2.1 (k p.1) p.2).1)
        (encPair encIn encNat) (encList encNat) := by fun_prop
    have hj' : ComputableInPolyTime (fun p : γ × ℕ => j p.1) (encPair encIn encNat) encNat := by fun_prop
    exact ComputableInPolyTime.decide_mem he1 hj'
  have hfl := ComputableInPolyTime.filterWithInput
    (test := fun x i => decide (j x ∈ (entry (D x).2.1 (k x) i).1)) hr ht
  have hg : ComputableInPolyTime (fun p : γ × ℕ => (rowW (D p.1) (k p.1)).getD p.2 0)
      (encPair encIn encNat) encNat := by
    have hw : ComputableInPolyTime (fun p : γ × ℕ => rowW (D p.1) (k p.1)) (encPair encIn encNat)
        (encList encNat) := by fun_prop
    exact getD_bin _ hw (ComputableInPolyTime.snd encIn encNat)
  exact sumN' (ComputableInPolyTime.mapWithInput hfl hg)
@[fun_prop]
theorem goodB' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst} {j : γ → ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => goodB (D x) (L x) (j x)) encIn encBool := by
  unfold goodB; fun_prop
@[fun_prop]
theorem sideB' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst} {j : γ → ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => sideB (D x) (L x) (j x)) encIn encBool := by
  unfold sideB; fun_prop
@[fun_prop]
theorem crossB' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst} {j k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL)
    (hj : ComputableInPolyTime j encIn encNat) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => crossB (D x) (L x) (j x) (k x)) encIn encBool := by
  unfold crossB; fun_prop
end R3
end CoordBoundaries.Throughput
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP)
@[fun_prop]
theorem matchedB' {γ : Type} {encIn : γ ↪ List Bool} {X : γ → List (ℕ × ℕ)} {j : γ → ℕ}
    (hX : ComputableInPolyTime X encIn encPP) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => matchedB (X x) (j x)) encIn encBool := by
  unfold matchedB
  have ht : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => decide (p.2.1 = j p.1) || decide (p.2.2 = j p.1))
      (encPair encIn encP2) encBool := by fun_prop
  exact ComputableInPolyTime.anyWithInput hX ht
theorem pairsL' {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => pairsL (n x)) encIn encPP := by
  unfold pairsL
  have hr := rangeB' hn
  have hf : ComputableInPolyTime (fun p : γ × ℕ => (List.range (n p.1)).map fun k => (p.2, k))
      (encPair encIn encNat) encPP := by
    have hr' : ComputableInPolyTime (fun p : γ × ℕ => List.range (n p.1)) (encPair encIn encNat)
        (encList encNat) := rangeB' (hn.comp (ComputableInPolyTime.fst encIn encNat))
    have hg : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => (q.1.2, q.2))
        (encPair (encPair encIn encNat) encNat) encP2 := by fun_prop
    exact ComputableInPolyTime.mapWithInput hr' hg
  exact ComputableInPolyTime.flatMapWithInput hr hf
abbrev encDL : (Dat × LInst) ↪ List Bool := encPair encD encL
theorem mem_pairsL' {n : ℕ} {e : ℕ × ℕ} (h : e ∈ pairsL n) : e.1 < n ∧ e.2 < n := by
  unfold pairsL at h
  obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
  exact ⟨List.mem_range.1 hj, List.mem_range.1 hk⟩
theorem size_le_self (n : ℕ) : Nat.size n ≤ n := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self
theorem Xl_poly : ComputableInPolyTime (fun x : Dat × LInst => Xl x.1 x.2) encDL encPP := by
  unfold Xl
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encP2) (encL := encPP)
    (list := fun x : Dat × LInst => pairsL x.2.2.length) (init := fun _ => [])
    (step := fun x X e => stepX x.1 x.2 X e)
    (by fun_prop) ⟨pairsL' (lenU' (by fun_prop)), ?_, inferInstance, inferInstance⟩
    (growth := fun x => 10 * (encDL x).length + 10)
    ⟨PolyBounded.of_forall_le 20 1 (fun L => by nlinarith), ?_⟩
  · unfold stepX; fun_prop
  intro x X e he
  have hb := mem_pairsL' he
  have hn : x.2.2.length ≤ (encDL x).length := by
    have h1 := len_le_enc (encPair encNat (encPair encNat encNat)) x.2.2
    have h2 := enc_le_pair_right encNat (encList (encPair encNat (encPair encNat encNat))) x.2
    have h3 := enc_le_pair_right encD encL x
    exact h1.trans (h2.trans h3)
  have h6 : (encP2 e).length = 2 * Nat.size e.1 + 1 + Nat.size e.2 := by
    show (encPair encNat encNat e).length = _
    rw [length_encPair, len_encNat, len_encNat]
  have hs1 := (size_le_self e.1).trans hb.1.le
  have hs2 := (size_le_self e.2).trans hb.2.le
  unfold stepX
  split_ifs
  · rw [encList_append']
    have hs : (encList encP2 [e]).length = 2 * (encP2 e).length + 1 := by
      rw [encList_cons, List.length_append, length_frame,
        show (encList encP2 ([] : List (ℕ × ℕ))) = [] from rfl]
      simp
    change (encList encP2 X).length + (encList encP2 [e]).length ≤ (encList encP2 X).length + _
    rw [hs]; omega
  · omega
@[fun_prop]
theorem Xl' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL) :
    ComputableInPolyTime (fun x => Xl (D x) (L x)) encIn encPP := by
  have h := Xl_poly.comp (hD.prod hL)
  exact h
@[fun_prop]
theorem Jl' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL) :
    ComputableInPolyTime (fun x => Jl (D x) (L x)) encIn (encList encNat) := by
  unfold Jl
  have hr := rangeB' (lenU' (show ComputableInPolyTime (fun x => (L x).2) encIn
    (encList (encPair encNat (encPair encNat encNat))) by fun_prop))
  have ht : ComputableInPolyTime (fun p : γ × ℕ => goodB (D p.1) (L p.1) p.2 && !matchedB (Xl (D p.1) (L p.1)) p.2)
      (encPair encIn encNat) encBool := by fun_prop
  exact ComputableInPolyTime.filterWithInput hr ht
@[fun_prop]
theorem chordL' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL) :
    ComputableInPolyTime (fun x => chordL (D x) (L x)) encIn encPP := by
  unfold chordL
  have hf : ComputableInPolyTime (fun p : γ × ℕ => (blN (D p.1) (L p.1) p.2, brN (D p.1) (L p.1) p.2))
      (encPair encIn encNat) encP2 := by fun_prop
  exact ComputableInPolyTime.mapWithInput (Jl' hD hL) hf
end R3
end CoordBoundaries.Throughput
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP)
def fIdx (Vl : List ℕ) (El : List (ℕ × ℕ)) : ℕ :=
  ((Vl.zipIdx).find? (fun q => nbL Vl El q.1)).elim Vl.length Prod.snd
theorem findIdx_zip {α : Type} (f : α → Bool) : ∀ (l : List α) (k : ℕ),
    ((l.zipIdx k).find? (fun q => f q.1)).elim (l.length + k) Prod.snd = l.findIdx f + k
  | [], k => by simp
  | a :: l, k => by
    rw [List.zipIdx_cons, List.find?_cons, List.findIdx_cons]
    cases h : f a
    · simp only [h]
      have := findIdx_zip f l (k + 1)
      simp only [List.length_cons, cond_false] at this ⊢
      rw [show l.length + 1 + k = l.length + (k + 1) by omega, this]
      omega
    · simp [h]
theorem fIdx_eq (Vl : List ℕ) (El : List (ℕ × ℕ)) : fIdx Vl El = Vl.findIdx (nbL Vl El) := by
  have := findIdx_zip (nbL Vl El) Vl 0
  unfold fIdx
  simpa using this
def earN (Vl : List ℕ) (El : List (ℕ × ℕ)) (p v : ℕ) : Option (ℕ × List ℕ × List (ℕ × ℕ)) :=
  (if p = 0 then none else Vl[p - 1]?).elim
    ((Vl[p + 1]?).elim none
      (fun s => some (v, [s], El.filter (fun e => decide (e.1 ≠ v) && decide (e.2 ≠ v)))))
    (fun a => (Vl[p + 1]?).elim (some (v, [a], El.filter (fun e => decide (e.1 ≠ v) && decide (e.2 ≠ v))))
      (fun s => some (v, [a, s], El.filter (fun e => decide (e.1 ≠ v) && decide (e.2 ≠ v)) ++ [(a, s)])))
theorem earN_eq (Vl : List ℕ) (El : List (ℕ × ℕ)) (p v : ℕ) : earN Vl El p v = earL Vl El p v := by
  unfold earN earL
  cases (if p = 0 then none else Vl[p - 1]?) <;> cases Vl[p + 1]? <;> rfl
def ruleN (Vl : List ℕ) (El : List (ℕ × ℕ)) : Option (ℕ × List ℕ × List (ℕ × ℕ)) :=
  (Vl[fIdx Vl El]?).elim none (fun v => earN Vl El (fIdx Vl El) v)
theorem ruleN_eq (Vl : List ℕ) (El : List (ℕ × ℕ)) : ruleN Vl El = ruleL Vl El := by
  unfold ruleN ruleL
  rw [fIdx_eq]
  cases Vl[Vl.findIdx (nbL Vl El)]? with
  | none => rfl
  | some v => simp only [Option.elim]; exact earN_eq _ _ _ _
abbrev encVE : (List ℕ × List (ℕ × ℕ)) ↪ List Bool := encPair (encList encNat) encPP
abbrev encT3 : (ℕ × List ℕ × List (ℕ × ℕ)) ↪ List Bool := encPair encNat (encPair (encList encNat) encPP)
theorem nbL_poly : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => nbL p.1.1 p.1.2 p.2)
    (encPair encVE encNat) encBool := by
  unfold nbL
  have hE : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1.2) (encPair encVE encNat) encPP := by
    fun_prop
  have hV : ComputableInPolyTime (fun q : ((List ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => q.1.1.1)
      (encPair (encPair encVE encNat) encP2) (encList encNat) := by fun_prop
  have hA : ComputableInPolyTime (fun q : ((List ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
      q.1.1.1.all fun z => !(decide (q.1.2 < z) && decide (z < q.2.2)))
      (encPair (encPair encVE encNat) encP2) encBool := by
    have ht : ComputableInPolyTime (fun r : (((List ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) × ℕ =>
        !(decide (r.1.1.2 < r.2) && decide (r.2 < r.1.2.2)))
        (encPair (encPair (encPair encVE encNat) encP2) encNat) encBool := by fun_prop
    exact ComputableInPolyTime.allWithInput hV ht
  have hB : ComputableInPolyTime (fun q : ((List ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
      q.1.1.1.all fun z => !(decide (q.2.1 < z) && decide (z < q.1.2)))
      (encPair (encPair encVE encNat) encP2) encBool := by
    have ht : ComputableInPolyTime (fun r : (((List ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) × ℕ =>
        !(decide (r.1.2.1 < r.2) && decide (r.2 < r.1.1.2)))
        (encPair (encPair (encPair encVE encNat) encP2) encNat) encBool := by fun_prop
    exact ComputableInPolyTime.allWithInput hV ht
  have ht : ComputableInPolyTime (fun q : ((List ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
      (decide (q.2.1 ≠ q.1.2) || q.1.1.1.all fun z => !(decide (q.1.2 < z) && decide (z < q.2.2))) &&
      (decide (q.2.2 ≠ q.1.2) || q.1.1.1.all fun z => !(decide (q.2.1 < z) && decide (z < q.1.2))))
      (encPair (encPair encVE encNat) encP2) encBool := by fun_prop
  exact ComputableInPolyTime.allWithInput hE ht
@[fun_prop]
theorem nbL' {γ : Type} {encIn : γ ↪ List Bool} {Vl : γ → List ℕ} {El : γ → List (ℕ × ℕ)} {v : γ → ℕ}
    (hV : ComputableInPolyTime Vl encIn (encList encNat)) (hE : ComputableInPolyTime El encIn encPP)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => nbL (Vl x) (El x) (v x)) encIn encBool := by
  have h := nbL_poly.comp ((hV.prod hE).prod hv)
  exact h
theorem fIdx' {γ : Type} {encIn : γ ↪ List Bool} {Vl : γ → List ℕ} {El : γ → List (ℕ × ℕ)}
    (hV : ComputableInPolyTime Vl encIn (encList encNat)) (hE : ComputableInPolyTime El encIn encPP) :
    ComputableInPolyTime (fun x => fIdx (Vl x) (El x)) encIn encUnary := by
  unfold fIdx
  have hz : ComputableInPolyTime (fun x => (Vl x).zipIdx) encIn (encList (encPair encNat encUnary)) := by
    have h := (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.zipIdx encNat)).comp hV
    exact h
  have ht : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => nbL (Vl p.1) (El p.1) p.2.1)
      (encPair encIn (encPair encNat encUnary)) encBool := by fun_prop
  have hf := ComputableInPolyTime.findWithInput (test := fun x q => nbL (Vl x) (El x) q.1) hz ht
  have hb : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.2)
      (encPair encIn (encPair encNat encUnary)) encUnary := by fun_prop
  exact ComputableInPolyTime.optionElimWithInput hf (lenU' hV) hb
@[fun_prop]
theorem efilt' {γ : Type} {encIn : γ ↪ List Bool} {El : γ → List (ℕ × ℕ)} {v : γ → ℕ}
    (hE : ComputableInPolyTime El encIn encPP) (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => (El x).filter (fun e => decide (e.1 ≠ v x) && decide (e.2 ≠ v x)))
      encIn encPP := by
  have ht : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => decide (p.2.1 ≠ v p.1) && decide (p.2.2 ≠ v p.1))
      (encPair encIn encP2) encBool := by fun_prop
  exact ComputableInPolyTime.filterWithInput hE ht
theorem earN' {γ : Type} {encIn : γ ↪ List Bool} {Vl : γ → List ℕ} {El : γ → List (ℕ × ℕ)} {p v : γ → ℕ}
    (hV : ComputableInPolyTime Vl encIn (encList encNat)) (hE : ComputableInPolyTime El encIn encPP)
    (hp : ComputableInPolyTime p encIn encUnary) (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => earN (Vl x) (El x) (p x) (v x)) encIn (encOption encT3) := by
  unfold earN
  have hprev : ComputableInPolyTime (fun x => if p x = 0 then none else (Vl x)[p x - 1]?) encIn
      (encOption encNat) := by fun_prop
  have hnext : ComputableInPolyTime (fun x => (Vl x)[p x + 1]?) encIn (encOption encNat) := by fun_prop
  have hEf := efilt' hE hv
  have hfb : ComputableInPolyTime (fun x => (Vl x)[p x + 1]?.elim none
      (fun s => some (v x, [s], (El x).filter (fun e => decide (e.1 ≠ v x) && decide (e.2 ≠ v x)))))
      encIn (encOption encT3) := by
    refine ComputableInPolyTime.optionElimWithInput hnext (by fun_prop) ?_
    fun_prop
  have hbody : ComputableInPolyTime (fun q : γ × ℕ => (Vl q.1)[p q.1 + 1]?.elim
      (some (v q.1, [q.2], (El q.1).filter (fun e => decide (e.1 ≠ v q.1) && decide (e.2 ≠ v q.1))))
      (fun s => some (v q.1, [q.2, s],
        (El q.1).filter (fun e => decide (e.1 ≠ v q.1) && decide (e.2 ≠ v q.1)) ++ [(q.2, s)])))
      (encPair encIn encNat) (encOption encT3) := by
    have hn' : ComputableInPolyTime (fun q : γ × ℕ => (Vl q.1)[p q.1 + 1]?) (encPair encIn encNat)
        (encOption encNat) := hnext.comp (ComputableInPolyTime.fst encIn encNat)
    have hEf' : ComputableInPolyTime (fun q : γ × ℕ =>
        (El q.1).filter (fun e => decide (e.1 ≠ v q.1) && decide (e.2 ≠ v q.1))) (encPair encIn encNat)
        encPP := hEf.comp (ComputableInPolyTime.fst encIn encNat)
    refine ComputableInPolyTime.optionElimWithInput hn' (by fun_prop) ?_
    fun_prop
  exact ComputableInPolyTime.optionElimWithInput hprev hfb hbody
theorem ruleN' {γ : Type} {encIn : γ ↪ List Bool} {Vl : γ → List ℕ} {El : γ → List (ℕ × ℕ)}
    (hV : ComputableInPolyTime Vl encIn (encList encNat)) (hE : ComputableInPolyTime El encIn encPP) :
    ComputableInPolyTime (fun x => ruleN (Vl x) (El x)) encIn (encOption encT3) := by
  unfold ruleN
  have hi := fIdx' hV hE
  have hg : ComputableInPolyTime (fun x => (Vl x)[fIdx (Vl x) (El x)]?) encIn (encOption encNat) := by
    fun_prop
  have hb : ComputableInPolyTime (fun q : γ × ℕ => earN (Vl q.1) (El q.1) (fIdx (Vl q.1) (El q.1)) q.2)
      (encPair encIn encNat) (encOption encT3) :=
    earN' (hV.comp (ComputableInPolyTime.fst encIn encNat)) (hE.comp (ComputableInPolyTime.fst encIn encNat))
      (hi.comp (ComputableInPolyTime.fst encIn encNat)) (ComputableInPolyTime.snd encIn encNat)
  exact ComputableInPolyTime.optionElimWithInput hg (by fun_prop) hb
end R3
end CoordBoundaries.Throughput
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP)
abbrev St := List ℕ × List (ℕ × ℕ) × List (ℕ × List ℕ) × Bool
abbrev encSt : St ↪ List Bool :=
  encPair (encList encNat) (encPair encPP (encPair (encList (encPair encNat (encList encNat))) encBool))
def stepE (s : St) : St :=
  if s.2.2.2 then s
  else if s.1.length = 1 then ([], [], (s.1.headD 0, []) :: s.2.2.1, true)
  else (ruleN s.1 s.2.1).elim ([], [], s.2.2.1, true)
    (fun t => (s.1.filter (fun B => decide (B ≠ t.1)), t.2.2, (t.1, t.2.1) :: s.2.2.1, false))
theorem stepE_stop (s : St) (h : s.2.2.2 = true) : stepE s = s := by
  unfold stepE; rw [if_pos h]
theorem iter_stop (s : St) (h : s.2.2.2 = true) (k : ℕ) : stepE^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, stepE_stop s h, ih]
theorem iter_eq : ∀ (k : ℕ) (Vl : List ℕ) (El : List (ℕ × ℕ)) (acc : List (ℕ × List ℕ)),
    (stepE^[k] (Vl, El, acc, false)).2.2.1 = elimL k Vl El ++ acc
  | 0, Vl, El, acc => by simp [elimL]
  | k + 1, Vl, El, acc => by
    rw [Function.iterate_succ_apply]
    by_cases h1 : Vl.length = 1
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 h1
      have : stepE ([v], El, acc, false) = ([], [], (v, []) :: acc, true) := by
        unfold stepE; simp
      rw [this, iter_stop _ rfl]
      simp [elimL]
    · have hne : ¬ ∃ v, Vl = [v] := by
        rintro ⟨v, rfl⟩; exact h1 rfl
      rw [elimL_succ_ne k Vl El hne, ← ruleN_eq]
      have hs : stepE (Vl, El, acc, false) = (ruleN Vl El).elim ([], [], acc, true)
          (fun t => (Vl.filter (fun B => decide (B ≠ t.1)), t.2.2, (t.1, t.2.1) :: acc, false)) := by
        unfold stepE; simp only [Bool.false_eq_true, if_false, h1]
      rw [hs]
      cases ruleN Vl El with
      | none => simp only [Option.elim]; rw [iter_stop _ rfl]; simp
      | some t =>
        simp only [Option.elim]
        rw [iter_eq k]
        simp
theorem stepE_poly : ComputableInPolyTime stepE encSt encSt := by
  unfold stepE
  have hr : ComputableInPolyTime (fun s : St => ruleN s.1 s.2.1) encSt (encOption encT3) :=
    ruleN' (by fun_prop) (by fun_prop)
  have hb : ComputableInPolyTime (fun q : St × (ℕ × List ℕ × List (ℕ × ℕ)) =>
      ((q.1.1.filter (fun B => decide (B ≠ q.2.1)), q.2.2.2, (q.2.1, q.2.2.1) :: q.1.2.2.1, false) : St))
      (encPair encSt encT3) encSt := by
    have hf : ComputableInPolyTime (fun q : St × (ℕ × List ℕ × List (ℕ × ℕ)) =>
        q.1.1.filter (fun B => decide (B ≠ q.2.1))) (encPair encSt encT3) (encList encNat) := by
      have ht : ComputableInPolyTime (fun r : (St × (ℕ × List ℕ × List (ℕ × ℕ))) × ℕ =>
          decide (r.2 ≠ r.1.2.1)) (encPair (encPair encSt encT3) encNat) encBool := by fun_prop
      exact ComputableInPolyTime.filterWithInput (by fun_prop) ht
    fun_prop
  have hfb : ComputableInPolyTime (fun s : St => (([], [], s.2.2.1, true) : St)) encSt encSt := by
    fun_prop
  have he := ComputableInPolyTime.optionElimWithInput
    (body := fun (s : St) (t : ℕ × List ℕ × List (ℕ × ℕ)) =>
      ((s.1.filter (fun B => decide (B ≠ t.1)), t.2.2, (t.1, t.2.1) :: s.2.2.1, false) : St)) hr hfb hb
  have hc : ComputableInPolyTime (fun s : St => (([], [], (s.1.headD 0, []) :: s.2.2.1, true) : St))
      encSt encSt := by fun_prop
  fun_prop
theorem encList_le {α : Type} (enc : α ↪ List Bool) (B : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, (enc a).length ≤ B) → (encList enc l).length ≤ l.length * (2 * B + 1)
  | [], _ => by simp [show encList enc ([] : List α) = [] from rfl]
  | a :: l, h => by
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := encList_le enc B l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    nlinarith
theorem encNat_le (a n : ℕ) (h : a ≤ n) : (encNat a).length ≤ n := by
  rw [len_encNat]; exact (size_le_self a).trans h
def InvE (n m i : ℕ) (s : St) : Prop :=
  (∀ a ∈ s.1, a ≤ n) ∧ s.1.length ≤ n ∧ (∀ e ∈ s.2.1, e.1 ≤ n ∧ e.2 ≤ n) ∧ s.2.1.length ≤ m + i ∧
    (∀ t ∈ s.2.2.1, t.1 ≤ n ∧ t.2.length ≤ 2 ∧ ∀ b ∈ t.2, b ≤ n) ∧ s.2.2.1.length ≤ i
theorem encSt_le (n m i N : ℕ) (s : St) (h : InvE n m i s) (hn : n ≤ N) (hm : m ≤ N) (hi : i ≤ N) :
    (encSt s).length ≤ 100 * (N + 1) ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hV := encList_le encNat N s.1 (fun a ha => encNat_le a N ((h1 a ha).trans hn))
  have hE := encList_le encP2 (3 * N + 1) s.2.1 (fun e he => by
    show (encPair encNat encNat e).length ≤ _
    rw [length_encPair]
    have := encNat_le e.1 N ((h3 e he).1.trans hn)
    have := encNat_le e.2 N ((h3 e he).2.trans hn)
    omega)
  have hA := encList_le (encPair encNat (encList encNat)) (6 * N + 3) s.2.2.1 (fun t ht => by
    rw [length_encPair]
    have := encNat_le t.1 N ((h5 t ht).1.trans hn)
    have h7 := encList_le encNat N t.2 (fun b hb => encNat_le b N (((h5 t ht).2.2 b hb).trans hn))
    have h8 := (h5 t ht).2.1
    have : t.2.length * (2 * N + 1) ≤ 2 * (2 * N + 1) := Nat.mul_le_mul_right _ h8
    omega)
  have hb : (encBool s.2.2.2).length = 1 := by cases s.2.2.2 <;> rfl
  have e1 : s.1.length * (2 * N + 1) ≤ N * (2 * N + 1) := Nat.mul_le_mul_right _ (h2.trans hn)
  have e2 : s.2.1.length * (2 * (3 * N + 1) + 1) ≤ (2 * N) * (2 * (3 * N + 1) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have e3 : s.2.2.1.length * (2 * (6 * N + 3) + 1) ≤ N * (2 * (6 * N + 3) + 1) :=
    Nat.mul_le_mul_right _ (h6.trans hi)
  show (encPair (encList encNat) (encPair encPP (encPair (encList (encPair encNat (encList encNat))) encBool))
    s).length ≤ _
  rw [length_encPair, length_encPair, length_encPair, hb]
  nlinarith
end R3
end CoordBoundaries.Throughput
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP)
theorem ruleN_props {Vl : List ℕ} {El : List (ℕ × ℕ)} {t : ℕ × List ℕ × List (ℕ × ℕ)}
    (h : ruleN Vl El = some t) :
    t.1 ∈ Vl ∧ (∀ b ∈ t.2.1, b ∈ Vl) ∧ t.2.1.length ≤ 2 ∧
      (∀ e ∈ t.2.2, e ∈ El ∨ (e.1 ∈ Vl ∧ e.2 ∈ Vl)) ∧ t.2.2.length ≤ El.length + 1 := by
  unfold ruleN at h
  cases hv : Vl[fIdx Vl El]? with
  | none => rw [hv] at h; simp at h
  | some v =>
    rw [hv] at h
    simp only [Option.elim] at h
    have hvV : v ∈ Vl := List.mem_of_getElem? hv
    unfold earN at h
    have hP : ∀ a, (if fIdx Vl El = 0 then none else Vl[fIdx Vl El - 1]?) = some a → a ∈ Vl := by
      intro a ha
      split_ifs at ha
      exact List.mem_of_getElem? ha
    have hN : ∀ a, Vl[fIdx Vl El + 1]? = some a → a ∈ Vl := fun a ha => List.mem_of_getElem? ha
    generalize (if fIdx Vl El = 0 then none else Vl[fIdx Vl El - 1]?) = op at h hP
    generalize Vl[fIdx Vl El + 1]? = on at h hN
    have hf := List.length_filter_le (fun e : ℕ × ℕ => decide (e.1 ≠ v) && decide (e.2 ≠ v)) El
    cases op with
    | none =>
      cases on with
      | none => simp at h
      | some s =>
        simp only [Option.elim, Option.some.injEq] at h
        subst h
        refine ⟨hvV, ?_, by simp, ?_, by simp only; omega⟩
        · intro b hb; simp at hb; rw [hb]; exact hN s rfl
        · intro e he; left; exact List.mem_of_mem_filter he
    | some a =>
      cases on with
      | none =>
        simp only [Option.elim, Option.some.injEq] at h
        subst h
        refine ⟨hvV, ?_, by simp, ?_, by simp only; omega⟩
        · intro b hb; simp at hb; rw [hb]; exact hP a rfl
        · intro e he; left; exact List.mem_of_mem_filter he
      | some s =>
        simp only [Option.elim, Option.some.injEq] at h
        subst h
        refine ⟨hvV, ?_, by simp, ?_, ?_⟩
        · intro b hb; simp at hb; rcases hb with rfl | rfl
          · exact hP _ rfl
          · exact hN _ rfl
        · intro e he
          rcases List.mem_append.1 he with he | he
          · left; exact List.mem_of_mem_filter he
          · right; simp at he; subst he; exact ⟨hP a rfl, hN s rfl⟩
        · simp only [List.length_append, List.length_singleton]; omega
theorem InvE_mono {n m i : ℕ} {s : St} (h : InvE n m i s) : InvE n m (i + 1) s :=
  ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2.1; omega, h.2.2.2.2.1, by have := h.2.2.2.2.2; omega⟩
theorem InvE_step {n m i : ℕ} {s : St} (h : InvE n m i s) : InvE n m (i + 1) (stepE s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold stepE
  split_ifs with hs hl
  · exact InvE_mono ⟨h1, h2, h3, h4, h5, h6⟩
  · refine ⟨by simp, by simp, by simp, by simp, ?_, by simp only [List.length_cons]; omega⟩
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · refine ⟨?_, by simp, by simp⟩
      obtain ⟨v, hv⟩ := List.length_eq_one_iff.1 hl
      simp only [hv, List.headD_cons]
      exact h1 v (by rw [hv]; exact List.mem_singleton_self v)
    · exact h5 t ht
  · cases hr : ruleN s.1 s.2.1 with
    | none =>
      simp only [Option.elim]
      exact ⟨by simp, by simp, by simp, by simp, h5, by simp only; omega⟩
    | some t =>
      simp only [Option.elim]
      obtain ⟨p1, p2, p3, p4, p5⟩ := ruleN_props hr
      refine ⟨fun a ha => h1 a (List.mem_of_mem_filter ha),
        (List.length_filter_le _ _).trans h2, ?_, by simp only; omega, ?_, by simp only [List.length_cons]; omega⟩
      · intro e he
        rcases p4 e he with he | ⟨ha, hb⟩
        · exact h3 e he
        · exact ⟨h1 _ ha, h1 _ hb⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨h1 _ p1, p3, fun b hb => h1 b (p2 b hb)⟩
        · exact h5 u hu
theorem blN_le (D : Dat) (L : LInst) (j : ℕ) : blN D L j ≤ D.1.2.length := by
  unfold blN; exact (List.length_filter_le _ _).trans (by simp)
theorem brN_le (D : Dat) (L : LInst) (j : ℕ) : brN D L j ≤ D.1.2.length := by
  unfold brN; exact (List.length_filter_le _ _).trans (by simp)
theorem n_le (x : Dat × LInst) : x.1.1.2.length ≤ (encDL x).length := by
  have h1 := len_le_enc encNat x.1.1.2
  have h2 := enc_le_pair_right (encList encNat) (encList encNat) x.1.1
  have h3 := enc_le_pair_left encPL (encPair encCfg (encPair encXQ encPiL)) x.1
  have h4 := enc_le_pair_left encD encL x
  change (encList encNat x.1.1.2).length ≤ (encPL x.1.1).length at h2
  change (encPL x.1.1).length ≤ (encD x.1).length at h3
  show _ ≤ (encPair encD encL x).length
  omega
theorem m_le (x : Dat × LInst) : (chordL x.1 x.2).length ≤ (encDL x).length := by
  have h0 : (chordL x.1 x.2).length ≤ x.2.2.length := by
    unfold chordL Jl
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have h1 := len_le_enc (encPair encNat (encPair encNat encNat)) x.2.2
  have h2 := enc_le_pair_right encNat (encList (encPair encNat (encPair encNat encNat))) x.2
  have h3 := enc_le_pair_right encD encL x
  show _ ≤ (encPair encD encL x).length
  change _ ≤ (encL x.2).length at h2
  omega
theorem elimO_poly : ComputableInPolyTime
    (fun x : Dat × LInst => elimL x.1.1.2.length (List.range x.1.1.2.length) (chordL x.1 x.2))
    encDL (encList (encPair encNat (encList encNat))) := by
  have hcount : ComputableInPolyTime (fun x : Dat × LInst => x.1.1.2.length) encDL encUnary :=
    lenU' (by fun_prop)
  have hinit : ComputableInPolyTime (fun x : Dat × LInst =>
      ((List.range x.1.1.2.length, chordL x.1 x.2, [], false) : St)) encDL encSt := by
    have hr := rangeB' hcount
    have hc : ComputableInPolyTime (fun x : Dat × LInst => chordL x.1 x.2) encDL encPP := by fun_prop
    fun_prop
  have hit := (ComputableInPolyTime.iterate_spec hcount hinit stepE_poly
    (fun x i s => InvE x.1.1.2.length (chordL x.1 x.2).length i s)
    (fun x => by
      refine ⟨fun a ha => (List.mem_range.1 ha).le, by simp, ?_, by simp, by simp, by simp⟩
      intro e he
      unfold chordL at he
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
      exact ⟨blN_le _ _ _, brN_le _ _ _⟩)
    (fun x i s _ hs => InvE_step hs)
    (size := fun x => 100 * ((encDL x).length + 1) ^ 2) (PolyBounded.of_forall_le 100 2 (fun _ => le_rfl))
    (fun x i s hi hs => encSt_le _ _ _ _ s hs (n_le x) (m_le x) (hi.trans (n_le x)))).1
  have hp : ComputableInPolyTime (fun x : Dat × LInst =>
      (stepE^[x.1.1.2.length] ((List.range x.1.1.2.length, chordL x.1 x.2, [], false) : St)).2.2.1)
      encDL (encList (encPair encNat (encList encNat))) := by
    have h := (show ComputableInPolyTime (fun s : St => s.2.2.1) encSt
      (encList (encPair encNat (encList encNat))) by fun_prop).comp hit
    exact h
  have he : (fun x : Dat × LInst =>
      (stepE^[x.1.1.2.length] ((List.range x.1.1.2.length, chordL x.1 x.2, [], false) : St)).2.2.1) =
      fun x => elimL x.1.1.2.length (List.range x.1.1.2.length) (chordL x.1 x.2) := by
    funext x; rw [iter_eq]; simp
  rw [he] at hp
  exact hp
abbrev encOrd : List (ℕ × List ℕ) ↪ List Bool := encList (encPair encNat (encList encNat))
abbrev encPrm : Prm ↪ List Bool :=
  encPair encNat (encPair (encList (encList encNat)) (encPair encOrd (encPair (encList (encList encNat)) encPiL)))
theorem ordU_poly : ComputableInPolyTime (fun x : Dat × LInst => ordU x.1 x.2) encDL encOrd := by
  unfold ordU
  have hf : ComputableInPolyTime (fun p : (Dat × LInst) × (ℕ × List ℕ) =>
      (p.2.1, (List.range p.1.1.1.2.length).filter fun B => decide (B = p.2.1) || decide (B ∈ p.2.2)))
      (encPair encDL (encPair encNat (encList encNat))) (encPair encNat (encList encNat)) := by
    have hr : ComputableInPolyTime (fun p : (Dat × LInst) × (ℕ × List ℕ) => List.range p.1.1.1.2.length)
        (encPair encDL (encPair encNat (encList encNat))) (encList encNat) := rangeB' (lenU' (by fun_prop))
    have ht : ComputableInPolyTime (fun r : ((Dat × LInst) × (ℕ × List ℕ)) × ℕ =>
        decide (r.2 = r.1.2.1) || decide (r.2 ∈ r.1.2.2))
        (encPair (encPair encDL (encPair encNat (encList encNat))) encNat) encBool := by
      have hm : ComputableInPolyTime (fun r : ((Dat × LInst) × (ℕ × List ℕ)) × ℕ => decide (r.2 ∈ r.1.2.2))
          (encPair (encPair encDL (encPair encNat (encList encNat))) encNat) encBool :=
        ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
      fun_prop
    have hfl := ComputableInPolyTime.filterWithInput
      (test := fun (p : (Dat × LInst) × (ℕ × List ℕ)) B => decide (B = p.2.1) || decide (B ∈ p.2.2)) hr ht
    fun_prop
  exact ComputableInPolyTime.mapWithInput elimO_poly hf
@[fun_prop]
theorem ordU' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL) :
    ComputableInPolyTime (fun x => ordU (D x) (L x)) encIn encOrd := by
  have h := ordU_poly.comp (hD.prod hL)
  exact h
theorem prm_poly : ComputableInPolyTime (fun x : Dat × LInst => prm x.1 x.2) encDL encPrm := by
  have hlen : ComputableInPolyTime (fun x : Dat × LInst => x.1.1.2.length) encDL encUnary :=
    lenU' (by fun_prop)
  have hw : ComputableInPolyTime (fun p : (Dat × LInst) × ℕ => rowW p.1.1 p.2)
      (encPair encDL encNat) (encList encNat) := by fun_prop
  have h1 := ComputableInPolyTime.mapWithInput (f := fun (x : Dat × LInst) (k : ℕ) => rowW x.1 k)
    (encB := encList encNat) (rangeB' hlen) hw
  have hc : ComputableInPolyTime (fun x : Dat × LInst => x.1.2.1) encDL encCfg := by fun_prop
  have hw2 : ComputableInPolyTime (fun p : (Dat × LInst) × List CfgEntry => List.range p.2.length)
      (encPair encDL (encList encE)) (encList encNat) := rangeB' (lenU' (by fun_prop))
  have h2 := ComputableInPolyTime.mapWithInput
    (f := fun (_ : Dat × LInst) (row : List CfgEntry) => List.range row.length) (encB := encList encNat) hc hw2
  have h0 := lenB' (show ComputableInPolyTime (fun x : Dat × LInst => x.1.1.2) encDL (encList encNat) by
    fun_prop)
  have h3 : ComputableInPolyTime (fun x : Dat × LInst => ordU x.1 x.2) encDL encOrd := ordU_poly
  have h4 : ComputableInPolyTime (fun x : Dat × LInst => x.1.2.2.2) encDL encPiL := by fun_prop
  have h := h0.prod (h1.prod (h3.prod (h2.prod h4)))
  exact h
end R3
end CoordBoundaries.Throughput
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP)
abbrev encLL : (List ℕ × List ℕ) ↪ List Bool := encPair (encList encNat) (encList encNat)
theorem piLook_eq (πq : PiL) (U t : List ℕ) :
    piLook πq U t = (πq.find? fun e => decide (e.1 = (U, t))).elim (0, 1) Prod.snd := by
  unfold piLook
  cases πq.find? fun e => decide (e.1 = (U, t)) <;> rfl
@[fun_prop]
theorem piLook' {γ : Type} {encIn : γ ↪ List Bool} {πq : γ → PiL} {U t : γ → List ℕ}
    (hπ : ComputableInPolyTime πq encIn encPiL) (hU : ComputableInPolyTime U encIn (encList encNat))
    (ht : ComputableInPolyTime t encIn (encList encNat)) :
    ComputableInPolyTime (fun x => piLook (πq x) (U x) (t x)) encIn encP2 := by
  simp only [piLook_eq]
  have htest : ComputableInPolyTime (fun p : γ × ((List ℕ × List ℕ) × (ℕ × ℕ)) =>
      decide (p.2.1 = (U p.1, t p.1))) (encPair encIn (encPair encLL encP2)) encBool := by fun_prop
  have hf := ComputableInPolyTime.findWithInput (test := fun x e => decide (e.1 = (U x, t x))) hπ htest
  have hb : ComputableInPolyTime (fun p : γ × ((List ℕ × List ℕ) × (ℕ × ℕ)) => p.2.2)
      (encPair encIn (encPair encLL encP2)) encP2 := by fun_prop
  have h := ComputableInPolyTime.optionElimWithInput (fallback := fun _ => ((0, 1) : ℕ × ℕ))
    (body := fun _ e => e.2) hf (by fun_prop) hb
  exact h
@[fun_prop]
theorem tOf' {γ : Type} {encIn : γ ↪ List Bool} {p : γ → Prm} {hist U : γ → List ℕ} {v i : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encPrm) (hh : ComputableInPolyTime hist encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encNat) (hU : ComputableInPolyTime U encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => tOf (p x) (hist x) (v x) (U x) (i x)) encIn (encList encNat) := by
  unfold tOf
  have hidx : ComputableInPolyTime (fun q : γ × ℕ => ((p q.1).2.2.1.map Prod.fst).idxOf q.2)
      (encPair encIn encNat) encNat := by
    have hl : ComputableInPolyTime (fun q : γ × ℕ => (p q.1).2.2.1.map Prod.fst)
        (encPair encIn encNat) (encList encNat) := by
      have h0 : ComputableInPolyTime (fun q : γ × ℕ => (p q.1).2.2.1) (encPair encIn encNat) encOrd := by
        fun_prop
      have hf : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × List ℕ) => r.2.1)
          (encPair (encPair encIn encNat) (encPair encNat (encList encNat))) encNat := by fun_prop
      have h := ComputableInPolyTime.mapWithInput (f := fun (_ : γ × ℕ) (t : ℕ × List ℕ) => t.1)
        (encB := encNat) h0 hf
      exact h
    have h := ComputableInPolyTime.idxOfWithInput hl (ComputableInPolyTime.snd encIn encNat)
    exact ComputableInPolyTime.unary_to_binary.comp h
  have hf : ComputableInPolyTime (fun q : γ × ℕ =>
      if q.2 = v q.1 then i q.1 else (hist q.1).getD ((p q.1).1 + ((p q.1).2.2.1.map Prod.fst).idxOf q.2) 0)
      (encPair encIn encNat) encNat := by fun_prop
  have h := ComputableInPolyTime.mapWithInput (encB := encNat)
    (f := fun (x : γ) (B : ℕ) => if B = v x then i x else (hist x).getD ((p x).1 + ((p x).2.2.1.map Prod.fst).idxOf B) 0)
    hU hf
  exact h
theorem curDraw' {γ : Type} {encIn : γ ↪ List Bool} {p : γ → Prm} {hist : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encPrm) (hh : ComputableInPolyTime hist encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (p x).2.2.1.getD ((hist x).length - (p x).1) (0, []))
      encIn (encPair encNat (encList encNat)) := by
  have h0 : ComputableInPolyTime (fun x => (p x).2.2.1) encIn encOrd := by fun_prop
  have hl := lenB' hh
  have h1 : ComputableInPolyTime (fun x => (p x).1) encIn encNat := by fun_prop
  exact getD_bin _ h0 (by fun_prop)
@[fun_prop]
theorem coordRaw' {γ : Type} {encIn : γ ↪ List Bool} {p : γ → Prm} {hist : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encPrm) (hh : ComputableInPolyTime hist encIn (encList encNat)) :
    ComputableInPolyTime (fun x => coordRaw (p x) (hist x)) encIn (encList encNat) := by
  unfold coordRaw
  have hd := curDraw' hp hh
  have hv : ComputableInPolyTime (fun x => ((p x).2.2.1.getD ((hist x).length - (p x).1) (0, [])).1)
      encIn encNat := by fun_prop
  have hU : ComputableInPolyTime (fun x => ((p x).2.2.1.getD ((hist x).length - (p x).1) (0, [])).2)
      encIn (encList encNat) := by fun_prop
  have hl : ComputableInPolyTime (fun x => (p x).2.2.2.1.getD
      ((p x).2.2.1.getD ((hist x).length - (p x).1) (0, [])).1 []) encIn (encList encNat) := by
    have h0 : ComputableInPolyTime (fun x => (p x).2.2.2.1) encIn (encList (encList encNat)) := by fun_prop
    exact getD_bin _ h0 hv
  have hf : ComputableInPolyTime (fun q : γ × ℕ =>
      piLook (p q.1).2.2.2.2 ((p q.1).2.2.1.getD ((hist q.1).length - (p q.1).1) (0, [])).2
        (tOf (p q.1) (hist q.1) ((p q.1).2.2.1.getD ((hist q.1).length - (p q.1).1) (0, [])).1
          ((p q.1).2.2.1.getD ((hist q.1).length - (p q.1).1) (0, [])).2 q.2))
      (encPair encIn encNat) encP2 := by
    have hp' := hp.comp (ComputableInPolyTime.fst encIn encNat)
    have hh' := hh.comp (ComputableInPolyTime.fst encIn encNat)
    have hv' := hv.comp (ComputableInPolyTime.fst encIn encNat)
    have hU' := hU.comp (ComputableInPolyTime.fst encIn encNat)
    have hπ : ComputableInPolyTime (fun q : γ × ℕ => (p q.1).2.2.2.2) (encPair encIn encNat) encPiL := by
      fun_prop
    exact piLook' hπ hU' (tOf' hp' hh' hv' hU' (ComputableInPolyTime.snd encIn encNat))
  have h := ComputableInPolyTime.mapWithInput (encB := encP2)
    (f := fun (x : γ) (i : ℕ) => piLook (p x).2.2.2.2 ((p x).2.2.1.getD ((hist x).length - (p x).1) (0, [])).2
        (tOf (p x) (hist x) ((p x).2.2.1.getD ((hist x).length - (p x).1) (0, [])).1
          ((p x).2.2.1.getD ((hist x).length - (p x).1) (0, [])).2 i)) hl hf
  exact cdw' h
theorem wtR_poly : ComputableInPolyTime (fun x : Prm × List ℕ => wtR x.1 x.2)
    (encPair encPrm (encList encNat)) (encList encNat) := by
  unfold wtR
  have hc : ComputableInPolyTime (fun x : Prm × List ℕ => coordRaw x.1 x.2)
      (encPair encPrm (encList encNat)) (encList encNat) := coordRaw' (by fun_prop) (by fun_prop)
  have hl := lenB' (show ComputableInPolyTime (fun x : Prm × List ℕ => x.2)
    (encPair encPrm (encList encNat)) (encList encNat) by fun_prop)
  fun_prop
theorem getD_len_le {α : Type} (enc : α ↪ List Bool) (l : List (List α)) (k : ℕ) :
    (l.getD k []).length ≤ (encList (encList enc) l).length := by
  by_cases h : k < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact (len_le_enc enc _).trans (elem_le (encList enc) l _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]; simp
theorem wtR_len (p : Prm) (hist : List ℕ) : (wtR p hist).length ≤ (encPrm p).length + 1 := by
  have h1 : (encList (encList encNat) p.2.1).length ≤ (encPrm p).length := by
    have a := enc_le_pair_right encNat (encPair (encList (encList encNat))
      (encPair encOrd (encPair (encList (encList encNat)) encPiL))) p
    have b := enc_le_pair_left (encList (encList encNat))
      (encPair encOrd (encPair (encList (encList encNat)) encPiL)) p.2
    exact b.trans a
  have h2 : (encList (encList encNat) p.2.2.2.1).length ≤ (encPrm p).length := by
    have a := enc_le_pair_right encNat (encPair (encList (encList encNat))
      (encPair encOrd (encPair (encList (encList encNat)) encPiL))) p
    have b := enc_le_pair_right (encList (encList encNat))
      (encPair encOrd (encPair (encList (encList encNat)) encPiL)) p.2
    have c := enc_le_pair_right encOrd (encPair (encList (encList encNat)) encPiL) p.2.2
    have d := enc_le_pair_left (encList (encList encNat)) encPiL p.2.2.2
    exact d.trans (c.trans (b.trans a))
  unfold wtR fixW
  split_ifs with h3 h4
  · simp
  · exact (getD_len_le encNat _ _).trans (h1.trans (Nat.le_succ _))
  · simp
  · unfold coordRaw cdw
    simp only [List.length_map]
    exact (getD_len_le encNat _ _).trans (h2.trans (Nat.le_succ _))
end R3
end CoordBoundaries.Throughput
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP)
theorem execOf_eq (c : CfgEntry) (j : ℕ) :
    execOf c j = (c.2.find? fun t => decide (t.1 = j)).elim none (fun t => some (t.2.1, t.2.2)) := by
  unfold execOf; cases c.2.find? fun t => decide (t.1 = j) <;> rfl
@[fun_prop]
theorem execOf' {γ : Type} {encIn : γ ↪ List Bool} {c : γ → CfgEntry} {j : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encE) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => execOf (c x) (j x)) encIn (encOption encP2) := by
  simp only [execOf_eq]
  have hl : ComputableInPolyTime (fun x => (c x).2) encIn encS := by fun_prop
  have ht : ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℕ) => decide (p.2.1 = j p.1))
      (encPair encIn encT) encBool := by fun_prop
  have hf := ComputableInPolyTime.findWithInput (test := fun x t => decide (t.1 = j x)) hl ht
  have hb : ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℕ) => some (p.2.2.1, p.2.2.2))
      (encPair encIn encT) (encOption encP2) := by fun_prop
  have h := ComputableInPolyTime.optionElimWithInput (fallback := fun _ => (none : Option (ℕ × ℕ)))
    (body := fun _ t => some (t.2.1, t.2.2)) hf (by fun_prop) hb
  exact h
@[fun_prop]
theorem slots' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {hist : γ → List ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hh : ComputableInPolyTime hist encIn (encList encNat)) :
    ComputableInPolyTime (fun x => slots (D x) (hist x)) encIn encPP := by
  unfold slots
  have hr := rangeB' (lenU' (show ComputableInPolyTime (fun x => (D x).1.2) encIn (encList encNat) by
    fun_prop))
  have hf : ComputableInPolyTime (fun q : γ × ℕ =>
      (entry (D q.1).2.1 q.2 ((hist q.1).getD q.2 0)).1.map fun j' => (q.2, j'))
      (encPair encIn encNat) encPP := by
    have he : ComputableInPolyTime (fun q : γ × ℕ => (entry (D q.1).2.1 q.2 ((hist q.1).getD q.2 0)).1)
        (encPair encIn encNat) (encList encNat) := by fun_prop
    have hg : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => (r.1.2, r.2))
        (encPair (encPair encIn encNat) encNat) encP2 := by fun_prop
    have h := ComputableInPolyTime.mapWithInput (encB := encP2)
      (f := fun (q : γ × ℕ) (j' : ℕ) => (q.2, j')) he hg
    exact h
  have h := ComputableInPolyTime.flatMapWithInput (encB := encP2)
    (f := fun (x : γ) (k : ℕ) => (entry (D x).2.1 k ((hist x).getD k 0)).1.map fun j' => (k, j')) hr hf
  exact h
@[fun_prop]
theorem slotEx' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {hist : γ → List ℕ} {σ : γ → ℕ × ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hh : ComputableInPolyTime hist encIn (encList encNat))
    (hσ : ComputableInPolyTime σ encIn encP2) :
    ComputableInPolyTime (fun x => slotEx (D x) (hist x) (σ x)) encIn (encOption encP2) := by
  unfold slotEx
  have hc : ComputableInPolyTime (fun x => (D x).2.1) encIn encCfg := by fun_prop
  have h1 : ComputableInPolyTime (fun x => (σ x).1) encIn encNat := by fun_prop
  have h2 : ComputableInPolyTime (fun x => (σ x).2) encIn encNat := by fun_prop
  have hi : ComputableInPolyTime (fun x => (hist x).getD (σ x).1 0) encIn encNat := getD_bin _ hh h1
  exact execOf' (entry' hc h1 hi) h2
theorem compatB_eq (D : Dat) (L : LInst) (hist : List ℕ) (j : ℕ) (σ : ℕ × ℕ) :
    compatB D L hist j σ = (slotEx D hist σ).elim false (fun iu => decide (iu.1 < L.1) &&
      decide (max (job L j).2.1 iu.2 + (job L j).1 ≤ min (job L j).2.2 (iu.2 + (job L σ.2).1))) := by
  unfold compatB
  rcases h : slotEx D hist σ with _ | iu <;> simp only [Option.elim]
@[fun_prop]
theorem compatB' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst} {hist : γ → List ℕ}
    {j : γ → ℕ} {σ : γ → ℕ × ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL)
    (hh : ComputableInPolyTime hist encIn (encList encNat)) (hj : ComputableInPolyTime j encIn encNat)
    (hσ : ComputableInPolyTime σ encIn encP2) :
    ComputableInPolyTime (fun x => compatB (D x) (L x) (hist x) (j x) (σ x)) encIn encBool := by
  simp only [compatB_eq]
  have hs := slotEx' hD hh hσ
  have hJ1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => job (L p.1) (j p.1)) (encPair encIn encP2) encT :=
    job_poly' (hL.comp (ComputableInPolyTime.fst encIn encP2)) (hj.comp (ComputableInPolyTime.fst encIn encP2))
  have hJ2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => job (L p.1) (σ p.1).2) (encPair encIn encP2) encT :=
    job_poly' (hL.comp (ComputableInPolyTime.fst encIn encP2))
      ((ComputableInPolyTime.snd encNat encNat).comp (hσ.comp (ComputableInPolyTime.fst encIn encP2)))
  have hm : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (L p.1).1) (encPair encIn encP2) encNat :=
    (ComputableInPolyTime.fst encNat (encList encT)).comp (hL.comp (ComputableInPolyTime.fst encIn encP2))
  have a1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (job (L p.1) (j p.1)).2.1) (encPair encIn encP2) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp ((ComputableInPolyTime.snd encNat encP2).comp hJ1)
  have a2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (job (L p.1) (j p.1)).2.2) (encPair encIn encP2) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp ((ComputableInPolyTime.snd encNat encP2).comp hJ1)
  have a3 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (job (L p.1) (j p.1)).1) (encPair encIn encP2) encNat :=
    (ComputableInPolyTime.fst encNat encP2).comp hJ1
  have a4 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (job (L p.1) (σ p.1).2).1) (encPair encIn encP2) encNat :=
    (ComputableInPolyTime.fst encNat encP2).comp hJ2
  have u1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.1) (encPair encIn encP2) encNat := by fun_prop
  have u2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.2) (encPair encIn encP2) encNat := by fun_prop
  have hmax := max_bin a1 u2
  have hadd : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.2 + (job (L p.1) (σ p.1).2).1)
      (encPair encIn encP2) encNat := by
    have h := ComputableInPolyTime.binary_add.comp (u2.prod a4); exact h
  have hmin := min_bin a2 hadd
  have hb : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => decide (p.2.1 < (L p.1).1) &&
      decide (max (job (L p.1) (j p.1)).2.1 p.2.2 + (job (L p.1) (j p.1)).1 ≤
        min (job (L p.1) (j p.1)).2.2 (p.2.2 + (job (L p.1) (σ p.1).2).1)))
      (encPair encIn encP2) encBool := by
    have hadd2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) =>
        max (job (L p.1) (j p.1)).2.1 p.2.2 + (job (L p.1) (j p.1)).1) (encPair encIn encP2) encNat := by
      have h := ComputableInPolyTime.binary_add.comp (hmax.prod a3); exact h
    have c1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => decide (p.2.1 < (L p.1).1))
        (encPair encIn encP2) encBool := by
      have h := ComputableInPolyTime.binary_lt.comp (u1.prod hm); exact h
    have c2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => decide (max (job (L p.1) (j p.1)).2.1 p.2.2 +
        (job (L p.1) (j p.1)).1 ≤ min (job (L p.1) (j p.1)).2.2 (p.2.2 + (job (L p.1) (σ p.1).2).1)))
        (encPair encIn encP2) encBool := by
      have h := ComputableInPolyTime.binary_le.comp (hadd2.prod hmin); exact h
    exact ComputableInPolyTime.bool_and' c1 c2
  have h := ComputableInPolyTime.optionElimWithInput (fallback := fun _ => false)
    (body := fun x iu => decide (iu.1 < (L x).1) &&
      decide (max (job (L x) (j x)).2.1 iu.2 + (job (L x) (j x)).1 ≤
        min (job (L x) (j x)).2.2 (iu.2 + (job (L x) (σ x).2).1))) hs (by fun_prop) hb
  exact h
@[fun_prop]
theorem edges' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst} {hist : γ → List ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL)
    (hh : ComputableInPolyTime hist encIn (encList encNat)) :
    ComputableInPolyTime (fun x => edges (D x) (L x) (hist x)) encIn encPP := by
  unfold edges
  have hr := rangeB' (lenU' (show ComputableInPolyTime (fun x => (L x).2) encIn (encList encT) by fun_prop))
  have hf : ComputableInPolyTime (fun q : γ × ℕ =>
      ((List.range (slots (D q.1) (hist q.1)).length).filter fun s =>
        compatB (D q.1) (L q.1) (hist q.1) q.2 ((slots (D q.1) (hist q.1)).getD s (0, 0))).map
          fun s => (q.2, s)) (encPair encIn encNat) encPP := by
    have hD' := hD.comp (ComputableInPolyTime.fst encIn encNat)
    have hL' := hL.comp (ComputableInPolyTime.fst encIn encNat)
    have hh' := hh.comp (ComputableInPolyTime.fst encIn encNat)
    have hsl := slots' hD' hh'
    have hr2 := rangeB' (lenU' hsl)
    have ht : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ =>
        compatB (D r.1.1) (L r.1.1) (hist r.1.1) r.1.2 ((slots (D r.1.1) (hist r.1.1)).getD r.2 (0, 0)))
        (encPair (encPair encIn encNat) encNat) encBool := by
      have f1 := ComputableInPolyTime.fst (encPair encIn encNat) encNat
      have hs2 := hsl.comp f1
      have hg : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => (slots (D r.1.1) (hist r.1.1)).getD r.2 (0, 0))
          (encPair (encPair encIn encNat) encNat) encP2 :=
        getD_bin _ hs2 (ComputableInPolyTime.snd _ _)
      have hj : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => r.1.2)
          (encPair (encPair encIn encNat) encNat) encNat := by fun_prop
      exact compatB' (hD'.comp f1) (hL'.comp f1) (hh'.comp f1) hj hg
    have hfl := ComputableInPolyTime.filterWithInput
      (test := fun (q : γ × ℕ) s => compatB (D q.1) (L q.1) (hist q.1) q.2 ((slots (D q.1) (hist q.1)).getD s (0, 0)))
      hr2 ht
    have hg : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => (r.1.2, r.2))
        (encPair (encPair encIn encNat) encNat) encP2 := by fun_prop
    have h := ComputableInPolyTime.mapWithInput (encB := encP2) (f := fun (q : γ × ℕ) (s : ℕ) => (q.2, s)) hfl hg
    exact h
  have h := ComputableInPolyTime.flatMapWithInput (encB := encP2)
    (f := fun (x : γ) (j : ℕ) => ((List.range (slots (D x) (hist x)).length).filter fun s =>
        compatB (D x) (L x) (hist x) j ((slots (D x) (hist x)).getD s (0, 0))).map fun s => (j, s)) hr hf
  exact h
theorem mmF_poly : ComputableInPolyTime mmF encPP encPP :=
  (Classical.choose_spec BM.exists_maxMatch).1
@[fun_prop]
theorem mmF' {γ : Type} {encIn : γ ↪ List Bool} {E : γ → List (ℕ × ℕ)}
    (hE : ComputableInPolyTime E encIn encPP) :
    ComputableInPolyTime (fun x => mmF (E x)) encIn encPP := by
  have h := mmF_poly.comp hE; exact h
@[fun_prop]
theorem matchS' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst} {hist : γ → List ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL)
    (hh : ComputableInPolyTime hist encIn (encList encNat)) :
    ComputableInPolyTime (fun x => matchS (D x) (L x) (hist x)) encIn encS := by
  unfold matchS
  have hm := mmF' (edges' hD hL hh)
  have hD' := hD.comp (ComputableInPolyTime.fst encIn encP2)
  have hL' := hL.comp (ComputableInPolyTime.fst encIn encP2)
  have hh' := hh.comp (ComputableInPolyTime.fst encIn encP2)
  have hsl := slots' hD' hh'
  have hg : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => (slots (D q.1) (hist q.1)).getD q.2.2 (0, 0))
      (encPair encIn encP2) encP2 := getD_bin _ hsl (by fun_prop)
  have hx : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) =>
      (slotEx (D q.1) (hist q.1) ((slots (D q.1) (hist q.1)).getD q.2.2 (0, 0))).getD (0, 0))
      (encPair encIn encP2) encP2 := by
    have h1 := slotEx' hD' hh' hg
    have h := ComputableInPolyTime.optionGetDWithInput h1
      (ComputableInPolyTime.const (encIn := encPair encIn encP2) (encOut := encP2) (0, 0))
    exact h
  have he1 : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => q.2.1) (encPair encIn encP2) encNat := by fun_prop
  have hj := job_poly' hL' he1
  have hr : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => (job (L q.1) q.2.1).2.1) (encPair encIn encP2) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp ((ComputableInPolyTime.snd encNat encP2).comp hj)
  have hx1 : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) =>
      ((slotEx (D q.1) (hist q.1) ((slots (D q.1) (hist q.1)).getD q.2.2 (0, 0))).getD (0, 0)).1)
      (encPair encIn encP2) encNat := (ComputableInPolyTime.fst encNat encNat).comp hx
  have hx2 : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) =>
      ((slotEx (D q.1) (hist q.1) ((slots (D q.1) (hist q.1)).getD q.2.2 (0, 0))).getD (0, 0)).2)
      (encPair encIn encP2) encNat := (ComputableInPolyTime.snd encNat encNat).comp hx
  have hmx := max_bin hr hx2
  have hf : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => (q.2.1,
      ((slotEx (D q.1) (hist q.1) ((slots (D q.1) (hist q.1)).getD q.2.2 (0, 0))).getD (0, 0)).1,
      max (job (L q.1) q.2.1).2.1
        ((slotEx (D q.1) (hist q.1) ((slots (D q.1) (hist q.1)).getD q.2.2 (0, 0))).getD (0, 0)).2))
      (encPair encIn encP2) encT := by
    have h := he1.prod (hx1.prod hmx); exact h
  have h := ComputableInPolyTime.mapWithInput (encB := encT)
    (f := fun (x : γ) (e : ℕ × ℕ) => (e.1,
      ((slotEx (D x) (hist x) ((slots (D x) (hist x)).getD e.2 (0, 0))).getD (0, 0)).1,
      max (job (L x) e.1).2.1 ((slotEx (D x) (hist x) ((slots (D x) (hist x)).getD e.2 (0, 0))).getD (0, 0)).2))
    hm hf
  exact h
end R3
end CoordBoundaries.Throughput
end


