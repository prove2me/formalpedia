-- Prove2me | Definitions.hex_d8.hex_de.Def_CB_173
-- name    : CB_173
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:00:14.179399+00:00
-- url     : https://prove2.me/theorems/d8de6890-eae2-57c7-a989-f6139e157e1c
-- title:
--   Coordinating Boundaries library, part 173
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.ALG2.PolyS` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_172`, `Definitions.Def_CB_123`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_d5.hex_92.Def_CB_172
import Definitions.hex_f6.hex_49.Def_CB_123

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono size_add encT encP2 encPP)
theorem encList_drop_le {α : Type} (enc : α ↪ List Bool) (l : List α) (n : ℕ) :
    (encList enc (l.drop n)).length ≤ (encList enc l).length := by
  have h := encList_append' enc (l.take n) (l.drop n)
  rw [List.take_append_drop] at h
  omega
theorem drop' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {l : γ → List α} {c : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA)) (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => (l x).drop (c x)) encIn (encList encA) := by
  have hm : ComputableInPolyTime (fun x => min (l x).length (c x)) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary.comp ((lenU' hl).prod hc)
  have h := ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.listDropWithInput hl.tidy hm.tidy)
  have he : (fun x => (l x).drop (min (l x).length (c x))) = fun x => (l x).drop (c x) := by
    funext x
    rcases le_total (l x).length (c x) with h1 | h1
    · rw [min_eq_left h1, List.drop_eq_nil_of_le h1, List.drop_length]
    · rw [min_eq_right h1]
  rw [he] at h; exact h
theorem take' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {l : γ → List α} {c : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA)) (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => (l x).take (c x)) encIn (encList encA) := by
  have hm : ComputableInPolyTime (fun x => min (l x).length (c x)) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary.comp ((lenU' hl).prod hc)
  have h := ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.listTakeWithInput hl.tidy hm.tidy)
  have he : (fun x => (l x).take (min (l x).length (c x))) = fun x => (l x).take (c x) := by
    funext x
    rcases le_total (l x).length (c x) with h1 | h1
    · rw [min_eq_left h1, List.take_of_length_le h1, List.take_of_length_le le_rfl]
    · rw [min_eq_right h1]
  rw [he] at h; exact h
theorem blN_le' (pl : PartL) (L : LInst) (j : ℕ) : blN pl L j ≤ pl.2.length := by
  unfold blN; exact (List.length_filter_le _ _).trans (by simp)
theorem brN_le' (pl : PartL) (L : LInst) (j : ℕ) : brN pl L j ≤ pl.2.length := by
  unfold brN; exact (List.length_filter_le _ _).trans (by simp)
theorem n_le2 (x : PartL × OutL × LInst) : x.1.2.length ≤ (encPDL x).length := by
  have h1 := len_le_enc encNat x.1.2
  have h2 := enc_le_pair_right (encList encNat) (encList encNat) x.1
  have h3 := enc_le_pair_left encPL (encPair encOut encL) x
  change (encList encNat x.1.2).length ≤ (encPL x.1).length at h2
  show _ ≤ (encPair encPL (encPair encOut encL) x).length
  omega
theorem m_le2 (x : PartL × OutL × LInst) : (chl x.1 x.2.1 x.2.2).length ≤ (encPDL x).length := by
  have h0 : (chl x.1 x.2.1 x.2.2).length ≤ x.2.2.2.length := by
    unfold chl Jl; rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  have h1 := len_le_enc (encPair encNat (encPair encNat encNat)) x.2.2.2
  have h2 := enc_le_pair_right encNat (encList (encPair encNat (encPair encNat encNat))) x.2.2
  have h3 := enc_le_pair_right encOut encL x.2
  have h4 := enc_le_pair_right encPL (encPair encOut encL) x
  change _ ≤ (encL x.2.2).length at h2
  show _ ≤ (encPair encPL (encPair encOut encL) x).length
  omega
theorem elimO2_poly : ComputableInPolyTime
    (fun x : PartL × OutL × LInst => R3.elimL x.1.2.length (List.range x.1.2.length) (chl x.1 x.2.1 x.2.2))
    encPDL R3.encOrd := by
  have hcount : ComputableInPolyTime (fun x : PartL × OutL × LInst => x.1.2.length) encPDL encUnary :=
    lenU' (by fun_prop)
  have hinit : ComputableInPolyTime (fun x : PartL × OutL × LInst =>
      ((List.range x.1.2.length, chl x.1 x.2.1 x.2.2, [], false) : R3.St)) encPDL R3.encSt := by
    have hr := rangeB' hcount
    have hc : ComputableInPolyTime (fun x : PartL × OutL × LInst => chl x.1 x.2.1 x.2.2) encPDL encPP :=
      chl' (by fun_prop) (by fun_prop) (by fun_prop)
    fun_prop
  have hit := (ComputableInPolyTime.iterate_spec hcount hinit R3.stepE_poly
    (fun x i s => R3.InvE x.1.2.length (chl x.1 x.2.1 x.2.2).length i s)
    (fun x => by
      refine ⟨fun a ha => (List.mem_range.1 ha).le, by simp, ?_, by simp, by simp, by simp⟩
      intro e he
      unfold chl at he
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
      exact ⟨blN_le' _ _ _, brN_le' _ _ _⟩)
    (fun x i s _ hs => R3.InvE_step hs)
    (size := fun x => 100 * ((encPDL x).length + 1) ^ 2) (PolyBounded.of_forall_le 100 2 (fun _ => le_rfl))
    (fun x i s hi hs => R3.encSt_le _ _ _ _ s hs (n_le2 x) (m_le2 x) (hi.trans (n_le2 x)))).1
  have hp : ComputableInPolyTime (fun x : PartL × OutL × LInst =>
      (R3.stepE^[x.1.2.length] ((List.range x.1.2.length, chl x.1 x.2.1 x.2.2, [], false) : R3.St)).2.2.1)
      encPDL R3.encOrd := by
    have h := (show ComputableInPolyTime (fun s : R3.St => s.2.2.1) R3.encSt R3.encOrd by fun_prop).comp hit
    exact h
  have he : (fun x : PartL × OutL × LInst =>
      (R3.stepE^[x.1.2.length] ((List.range x.1.2.length, chl x.1 x.2.1 x.2.2, [], false) : R3.St)).2.2.1) =
      fun x => R3.elimL x.1.2.length (List.range x.1.2.length) (chl x.1 x.2.1 x.2.2) := by
    funext x; rw [R3.iter_eq]; simp
  rw [he] at hp
  exact hp
theorem ordL_poly : ComputableInPolyTime (fun x : PartL × OutL × LInst => ordL x.1 x.2.1 x.2.2)
    encPDL R3.encOrd := by
  unfold ordL
  have hf : ComputableInPolyTime (fun p : (PartL × OutL × LInst) × (ℕ × List ℕ) =>
      (p.2.1, (List.range p.1.1.2.length).filter fun B => decide (B = p.2.1) || decide (B ∈ p.2.2)))
      (encPair encPDL (encPair encNat (encList encNat))) (encPair encNat (encList encNat)) := by
    have hr : ComputableInPolyTime (fun p : (PartL × OutL × LInst) × (ℕ × List ℕ) =>
        List.range p.1.1.2.length)
        (encPair encPDL (encPair encNat (encList encNat))) (encList encNat) := rangeB' (lenU' (by fun_prop))
    have ht : ComputableInPolyTime (fun r : ((PartL × OutL × LInst) × (ℕ × List ℕ)) × ℕ =>
        decide (r.2 = r.1.2.1) || decide (r.2 ∈ r.1.2.2))
        (encPair (encPair encPDL (encPair encNat (encList encNat))) encNat) encBool := by
      have hm : ComputableInPolyTime (fun r : ((PartL × OutL × LInst) × (ℕ × List ℕ)) × ℕ =>
          decide (r.2 ∈ r.1.2.2))
          (encPair (encPair encPDL (encPair encNat (encList encNat))) encNat) encBool :=
        ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
      fun_prop
    have hfl := ComputableInPolyTime.filterWithInput
      (test := fun (p : (PartL × OutL × LInst) × (ℕ × List ℕ)) B => decide (B = p.2.1) || decide (B ∈ p.2.2))
      hr ht
    fun_prop
  exact ComputableInPolyTime.mapWithInput elimO2_poly hf
@[fun_prop]
theorem ordL' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {d : γ → OutL} {L : γ → LInst}
    (hp : ComputableInPolyTime pl encIn encPL) (hd : ComputableInPolyTime d encIn encOut)
    (hL : ComputableInPolyTime L encIn encL) :
    ComputableInPolyTime (fun x => ordL (pl x) (d x) (L x)) encIn R3.encOrd := by
  have h := ordL_poly.comp (hp.prod (hd.prod hL))
  exact h
@[fun_prop]
theorem sts' {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL} {k : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encOut) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => sts (d x) (k x)) encIn (encList encSt) := by
  unfold sts
  have h1 : ComputableInPolyTime (fun x => (d x).2.2.1) encIn (encList (encList encSt)) := by fun_prop
  exact getD_bin _ h1 hk
@[fun_prop]
theorem stOf' {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL} {k i : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encOut) (hk : ComputableInPolyTime k encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => stOf (d x) (k x) (i x)) encIn encSt := by
  unfold stOf
  exact getD_bin _ (sts' hd hk) hi
@[fun_prop]
theorem dagOf' {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL} {k i : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encOut) (hk : ComputableInPolyTime k encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => dagOf (d x) (k x) (i x)) encIn encG := by
  unfold dagOf
  have h := stOf' hd hk hi
  fun_prop
@[fun_prop]
theorem Wk' {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL} {k : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encOut) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => Wk (d x) (k x)) encIn encNat := by
  unfold Wk
  have hs := sts' hd hk
  have hf : ComputableInPolyTime (fun p : γ × StL => p.2.2.2.length + 1) (encPair encIn encSt) encNat := by
    have := lenB' (show ComputableInPolyTime (fun p : γ × StL => p.2.2.2) (encPair encIn encSt) encG by
      fun_prop)
    fun_prop
  exact sumN' (ComputableInPolyTime.mapWithInput hs hf)
theorem nbkR' {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL}
    (hd : ComputableInPolyTime d encIn encOut) :
    ComputableInPolyTime (fun x => List.range (nbk (d x))) encIn (encList encNat) := by
  unfold nbk
  exact rangeB' (lenU' (show ComputableInPolyTime (fun x => (d x).2.2.1) encIn (encList (encList encSt)) by
    fun_prop))
@[fun_prop]
theorem ns1' {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL}
    (hd : ComputableInPolyTime d encIn encOut) :
    ComputableInPolyTime (fun x => ns1 (d x)) encIn (encList encNat) := by
  unfold ns1
  have hf : ComputableInPolyTime (fun p : γ × ℕ => Wk (d p.1) p.2 + 1) (encPair encIn encNat) encNat := by
    have := Wk' (hd.comp (ComputableInPolyTime.fst encIn encNat)) (ComputableInPolyTime.snd encIn encNat)
    fun_prop
  exact ComputableInPolyTime.mapWithInput (nbkR' hd) hf
@[fun_prop]
theorem ns2' {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL}
    (hd : ComputableInPolyTime d encIn encOut) :
    ComputableInPolyTime (fun x => ns2 (d x)) encIn (encList encNat) := by
  unfold ns2
  have hf : ComputableInPolyTime (fun p : γ × ℕ => Wk (d p.1) p.2) (encPair encIn encNat) encNat :=
    Wk' (hd.comp (ComputableInPolyTime.fst encIn encNat)) (ComputableInPolyTime.snd encIn encNat)
  exact ComputableInPolyTime.mapWithInput (nbkR' hd) hf
@[fun_prop]
theorem posO' {γ : Type} {encIn : γ ↪ List Bool} {ord : γ → List (ℕ × List ℕ)} {B : γ → ℕ}
    (ho : ComputableInPolyTime ord encIn R3.encOrd) (hB : ComputableInPolyTime B encIn encNat) :
    ComputableInPolyTime (fun x => posO (ord x) (B x)) encIn encNat := by
  unfold posO
  have hl : ComputableInPolyTime (fun x => (ord x).map Prod.fst) encIn (encList encNat) := by
    have hf : ComputableInPolyTime (fun r : γ × (ℕ × List ℕ) => r.2.1)
        (encPair encIn (encPair encNat (encList encNat))) encNat := by fun_prop
    have h := ComputableInPolyTime.mapWithInput (f := fun (_ : γ) (t : ℕ × List ℕ) => t.1)
      (encB := encNat) ho hf
    exact h
  exact ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.idxOfWithInput hl hB)
abbrev encKey : (List ℕ × List (List ℕ)) ↪ List Bool := encPair (encList encNat) (encList (encList encNat))
theorem piLookA_eq (pa : PiA) (key : List ℕ × List (List ℕ)) :
    piLookA pa key = (pa.find? fun e => decide (e.1 = key)).elim (0, 1) Prod.snd := by
  unfold piLookA
  cases pa.find? fun e => decide (e.1 = key) <;> rfl
@[fun_prop]
theorem piLookA' {γ : Type} {encIn : γ ↪ List Bool} {pa : γ → PiA} {key : γ → List ℕ × List (List ℕ)}
    (hp : ComputableInPolyTime pa encIn encPiA) (hk : ComputableInPolyTime key encIn encKey) :
    ComputableInPolyTime (fun x => piLookA (pa x) (key x)) encIn encP2 := by
  simp only [piLookA_eq]
  have htest : ComputableInPolyTime (fun p : γ × ((List ℕ × List (List ℕ)) × (ℕ × ℕ)) =>
      decide (p.2.1 = key p.1)) (encPair encIn (encPair encKey encP2)) encBool := by fun_prop
  have hf := ComputableInPolyTime.findWithInput (test := fun x e => decide (e.1 = key x)) hp htest
  have hb : ComputableInPolyTime (fun p : γ × ((List ℕ × List (List ℕ)) × (ℕ × ℕ)) => p.2.2)
      (encPair encIn (encPair encKey encP2)) encP2 := by fun_prop
  have h := ComputableInPolyTime.optionElimWithInput (fallback := fun _ => ((0, 1) : ℕ × ℕ))
    (body := fun _ e => e.2) hf (by fun_prop) hb
  exact h
@[fun_prop]
theorem keyS' {γ : Type} {encIn : γ ↪ List Bool} {ord : γ → List (ℕ × List ℕ)} {d : γ → OutL}
    {m : γ → List ℕ} {v : γ → ℕ} {U : γ → List ℕ} {i : γ → ℕ}
    (ho : ComputableInPolyTime ord encIn R3.encOrd) (hd : ComputableInPolyTime d encIn encOut)
    (hm : ComputableInPolyTime m encIn (encList encNat)) (hv : ComputableInPolyTime v encIn encNat)
    (hU : ComputableInPolyTime U encIn (encList encNat)) (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => keyS (ord x) (d x) (m x) (v x) (U x) (i x)) encIn encKey := by
  unfold keyS
  have f1 := ComputableInPolyTime.fst encIn encNat
  have s2 := ComputableInPolyTime.snd encIn encNat
  have hf : ComputableInPolyTime (fun q : γ × ℕ =>
      if decide (q.2 = v q.1) then (stOf (d q.1) (v q.1) (i q.1)).1
      else (stOf (d q.1) q.2 ((m q.1).getD (posO (ord q.1) q.2) 0)).1)
      (encPair encIn encNat) (encList encNat) := by
    have a := stOf' (hd.comp f1) (hv.comp f1) (hi.comp f1)
    have b := stOf' (hd.comp f1) s2 (getD_bin 0 (hm.comp f1) (posO' (ho.comp f1) s2))
    have c : ComputableInPolyTime (fun q : γ × ℕ => decide (q.2 = v q.1)) (encPair encIn encNat) encBool := by
      have := hv.comp f1
      fun_prop
    have a' : ComputableInPolyTime (fun q : γ × ℕ => (stOf (d q.1) (v q.1) (i q.1)).1)
        (encPair encIn encNat) (encList encNat) := (ComputableInPolyTime.fst _ _).comp a
    have b' : ComputableInPolyTime (fun q : γ × ℕ => (stOf (d q.1) q.2 ((m q.1).getD (posO (ord q.1) q.2) 0)).1)
        (encPair encIn encNat) (encList encNat) := (ComputableInPolyTime.fst _ _).comp b
    exact ComputableInPolyTime.ite' c a' b'
  have hmap := ComputableInPolyTime.mapWithInput (f := fun x B => if decide (B = v x) then
    (stOf (d x) (v x) (i x)).1 else (stOf (d x) B ((m x).getD (posO (ord x) B) 0)).1) hU hf
  have he : (fun x => (U x).map fun B => if decide (B = v x) then (stOf (d x) (v x) (i x)).1
      else (stOf (d x) B ((m x).getD (posO (ord x) B) 0)).1) =
      fun x => (U x).map fun B => if B = v x then (stOf (d x) (v x) (i x)).1
      else (stOf (d x) B ((m x).getD (posO (ord x) B) 0)).1 := by
    funext x; simp only [decide_eq_true_eq]
  rw [he] at hmap
  exact hU.prod hmap
@[fun_prop]
theorem gS' {γ : Type} {encIn : γ ↪ List Bool} {ord : γ → List (ℕ × List ℕ)} {d : γ → OutL}
    {m : γ → List ℕ}
    (ho : ComputableInPolyTime ord encIn R3.encOrd) (hd : ComputableInPolyTime d encIn encOut)
    (hm : ComputableInPolyTime m encIn (encList encNat)) :
    ComputableInPolyTime (fun x => gS (ord x) (d x) (m x)) encIn (encList encNat) := by
  unfold gS
  have hc : ComputableInPolyTime (fun x => (ord x).getD (m x).length (0, [])) encIn
      (encPair encNat (encList encNat)) := getD_bin _ ho (lenB' hm)
  have hv : ComputableInPolyTime (fun x => ((ord x).getD (m x).length (0, [])).1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp hc
  have hU : ComputableInPolyTime (fun x => ((ord x).getD (m x).length (0, [])).2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp hc
  have hs := sts' hd hv
  have hr := rangeB' (lenU' hs)
  have f1 := ComputableInPolyTime.fst encIn encNat
  have hf : ComputableInPolyTime (fun q : γ × ℕ => piLookA (d q.1).2.2.2
      (keyS (ord q.1) (d q.1) (m q.1) ((ord q.1).getD (m q.1).length (0, [])).1
        ((ord q.1).getD (m q.1).length (0, [])).2 q.2)) (encPair encIn encNat) encP2 := by
    have hπ : ComputableInPolyTime (fun q : γ × ℕ => (d q.1).2.2.2) (encPair encIn encNat) encPiA := by
      have := hd.comp f1
      fun_prop
    exact piLookA' hπ (keyS' (ho.comp f1) (hd.comp f1) (hm.comp f1) (hv.comp f1) (hU.comp f1)
      (ComputableInPolyTime.snd encIn encNat))
  exact fixW' (cdw' (ComputableInPolyTime.mapWithInput hr hf))
def bStep (st : List ℕ × ℕ × Bool) (n0 : ℕ) : List ℕ × ℕ × Bool :=
  if st.2.2 then st else if decide (st.1.length < n0) then (st.1, st.2.1, true)
  else (st.1.drop n0, st.2.1 + 1, false)
def bFin (gs : ℕ → List ℕ → List ℕ) (st : List ℕ × ℕ × Bool) : List ℕ :=
  if st.2.2 then gs st.2.1 st.1 else [1]
theorem bfold_true : ∀ (ns : List ℕ) (st : List ℕ × ℕ × Bool), st.2.2 = true → ns.foldl bStep st = st
  | [], _, _ => rfl
  | n0 :: ns, st, h => by
    rw [List.foldl_cons]
    have : bStep st n0 = st := by unfold bStep; rw [if_pos h]
    rw [this]; exact bfold_true ns st h
theorem blockW_eq' : ∀ (ns : List ℕ) (gs : ℕ → List ℕ → List ℕ) (k : ℕ) (m : List ℕ),
    blockW ns (fun j => gs (k + j)) m = bFin gs (ns.foldl bStep (m, k, false))
  | [], gs, k, m => by simp [blockW, bFin]
  | n0 :: ns, gs, k, m => by
    rw [List.foldl_cons, blockW]
    by_cases h : m.length < n0
    · have : bStep (m, k, false) n0 = (m, k, true) := by simp [bStep, h]
      rw [if_pos h, this, bfold_true _ _ rfl]; simp [bFin]
    · have : bStep (m, k, false) n0 = (m.drop n0, k + 1, false) := by simp [bStep, h]
      rw [if_neg h, this, ← blockW_eq' ns gs (k + 1) (m.drop n0)]
      congr 1; funext j; congr 1; omega
theorem blockW_eq (ns : List ℕ) (gs : ℕ → List ℕ → List ℕ) (m : List ℕ) :
    blockW ns gs m = bFin gs (ns.foldl bStep (m, 0, false)) := by
  have h := blockW_eq' ns gs 0 m
  simp only [zero_add] at h
  exact h
abbrev encBSt : (List ℕ × ℕ × Bool) ↪ List Bool := encPair (encList encNat) (encPair encNat encBool)
theorem bStep_poly : ComputableInPolyTime (fun p : (List ℕ × ℕ × Bool) × ℕ => bStep p.1 p.2)
    (encPair encBSt encNat) encBSt := by
  unfold bStep
  have hb : ComputableInPolyTime (fun p : (List ℕ × ℕ × Bool) × ℕ => p.1.2.2) (encPair encBSt encNat)
      encBool := by fun_prop
  have hl0 := lenB' (show ComputableInPolyTime (fun p : (List ℕ × ℕ × Bool) × ℕ => p.1.1)
    (encPair encBSt encNat) (encList encNat) by fun_prop)
  have hl : ComputableInPolyTime (fun p : (List ℕ × ℕ × Bool) × ℕ => decide (p.1.1.length < p.2))
      (encPair encBSt encNat) encBool := by
    have h := ComputableInPolyTime.binary_lt.comp (hl0.prod
      (show ComputableInPolyTime (fun p : (List ℕ × ℕ × Bool) × ℕ => p.2) (encPair encBSt encNat) encNat by
        fun_prop))
    exact h
  have h1 : ComputableInPolyTime (fun p : (List ℕ × ℕ × Bool) × ℕ => p.1) (encPair encBSt encNat) encBSt := by
    fun_prop
  have h2 : ComputableInPolyTime (fun p : (List ℕ × ℕ × Bool) × ℕ => (p.1.1, p.1.2.1, true))
      (encPair encBSt encNat) encBSt := by fun_prop
  have hd := drop' (show ComputableInPolyTime (fun p : (List ℕ × ℕ × Bool) × ℕ => p.1.1)
    (encPair encBSt encNat) (encList encNat) by fun_prop)
    (show ComputableInPolyTime (fun p : (List ℕ × ℕ × Bool) × ℕ => p.2) (encPair encBSt encNat) encNat by
      fun_prop)
  have h3 : ComputableInPolyTime (fun p : (List ℕ × ℕ × Bool) × ℕ => (p.1.1.drop p.2, p.1.2.1 + 1, false))
      (encPair encBSt encNat) encBSt := by fun_prop
  exact ComputableInPolyTime.ite' hb h1 (ComputableInPolyTime.ite' hl h2 h3)
theorem blockW' {γ : Type} {encIn : γ ↪ List Bool} {ns : γ → List ℕ} {gs : γ → ℕ → List ℕ → List ℕ}
    {m : γ → List ℕ}
    (hns : ComputableInPolyTime ns encIn (encList encNat)) (hm : ComputableInPolyTime m encIn (encList encNat))
    (hg : ComputableInPolyTime (fun p : γ × (ℕ × List ℕ) => gs p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encNat (encList encNat))) (encList encNat)) :
    ComputableInPolyTime (fun x => blockW (ns x) (gs x) (m x)) encIn (encList encNat) := by
  simp only [blockW_eq]
  have hf : ComputableInPolyTime (fun x => (ns x).foldl bStep (m x, 0, false)) encIn encBSt := by
    refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encNat) (encL := encList encNat)
      (list := ns) (init := fun x => (m x, 0, false)) (step := fun _ st n0 => bStep st n0)
      (by fun_prop) ⟨hns, ?_, inferInstance, inferInstance⟩ (growth := fun _ => 5)
      ⟨PolyBounded.of_forall_le 5 0 (fun _ => by simp), ?_⟩
    · have h := bStep_poly.comp (((ComputableInPolyTime.snd encIn encBSt).comp
        (ComputableInPolyTime.fst (encPair encIn encBSt) encNat)).prod
        (ComputableInPolyTime.snd (encPair encIn encBSt) encNat))
      exact h
    intro x st n0 _
    obtain ⟨l, k, b⟩ := st
    have hd := encList_drop_le encNat l n0
    have hs := size_add k 1
    have h1 : Nat.size 1 = 1 := Nat.size_one
    unfold bStep
    dsimp only
    split_ifs <;> simp only [length_encPair, len_encNat, encBool_apply, List.length_singleton] <;> omega
  unfold bFin
  have hb : ComputableInPolyTime (fun x => ((ns x).foldl bStep (m x, 0, false)).2.2) encIn encBool := by
    fun_prop
  have hp : ComputableInPolyTime (fun x => (x, ((ns x).foldl bStep (m x, 0, false)).2.1,
      ((ns x).foldl bStep (m x, 0, false)).1)) encIn (encPair encIn (encPair encNat (encList encNat))) := by
    fun_prop
  have h1 := hg.comp hp
  exact ComputableInPolyTime.ite' hb h1 (by fun_prop)
theorem decB_eq {β : Type*} : ∀ (ns : List ℕ) (decs : ℕ → List ℕ → β) (l : List ℕ),
    decB ns decs l = (List.range ns.length).map fun k => decs k ((l.drop (ns.take k).sum).take (ns.getD k 0))
  | [], _, _ => by simp [decB]
  | n0 :: ns, decs, l => by
    rw [decB, decB_eq ns, List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.take_zero, List.sum_nil, List.drop_zero,
      List.getD_cons_zero]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, List.take_succ_cons, List.sum_cons, List.getD_cons_succ, List.drop_drop]
theorem decB' {γ : Type} {encIn : γ ↪ List Bool} {ns : γ → List ℕ} {decs : γ → ℕ → List ℕ → List ℕ}
    {l : γ → List ℕ}
    (hns : ComputableInPolyTime ns encIn (encList encNat)) (hl : ComputableInPolyTime l encIn (encList encNat))
    (hd : ComputableInPolyTime (fun p : γ × (ℕ × List ℕ) => decs p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encNat (encList encNat))) (encList encNat)) :
    ComputableInPolyTime (fun x => decB (ns x) (decs x) (l x)) encIn (encList (encList encNat)) := by
  simp only [decB_eq]
  have hr := rangeB' (lenU' hns)
  have f1 := ComputableInPolyTime.fst encIn encNat
  have s2 := ComputableInPolyTime.snd encIn encNat
  have hf : ComputableInPolyTime (fun q : γ × ℕ =>
      decs q.1 q.2 (((l q.1).drop ((ns q.1).take q.2).sum).take ((ns q.1).getD q.2 0)))
      (encPair encIn encNat) (encList encNat) := by
    have ht := take' (hns.comp f1) s2
    have hs := sumN' ht
    have hdr := drop' (hl.comp f1) hs
    have hg := getD_bin 0 (hns.comp f1) s2
    have htk := take' hdr hg
    have h := hd.comp (f1.prod (s2.prod htk))
    exact h
  exact ComputableInPolyTime.mapWithInput hr hf
theorem g1B_eq (d : OutL) (k : ℕ) (l : List ℕ) : g1B d k l = if l.isEmpty then
    R3.fixW (R3.cdw ((sts d k).map fun st => st.2.1))
    else wW (dagOf d k (l.headD 0)) (dagOf d k (l.headD 0)).length 0 l.tail := by
  cases l <;> rfl
theorem lab1B_eq (d : OutL) (k : ℕ) (l : List ℕ) : lab1B d k l = if l.isEmpty then []
    else follow (dagOf d k (l.headD 0)) (dagOf d k (l.headD 0)).length 0 l.tail := by
  cases l <;> rfl
theorem g1B_poly : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => g1B p.1 p.2.1 p.2.2)
    (encPair encOut (encPair encNat (encList encNat))) (encList encNat) := by
  simp only [g1B_eq]
  have hd : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => p.1)
      (encPair encOut (encPair encNat (encList encNat))) encOut := by fun_prop
  have hk : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => p.2.1)
      (encPair encOut (encPair encNat (encList encNat))) encNat := by fun_prop
  have hl : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => p.2.2)
      (encPair encOut (encPair encNat (encList encNat))) (encList encNat) := by fun_prop
  have hs := sts' hd hk
  have hmass : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => (sts p.1 p.2.1).map fun st => st.2.1)
      (encPair encOut (encPair encNat (encList encNat))) (encList encP2) := by
    have hf : ComputableInPolyTime (fun q : (OutL × (ℕ × List ℕ)) × StL => q.2.2.1)
        (encPair (encPair encOut (encPair encNat (encList encNat))) encSt) encP2 := by fun_prop
    exact ComputableInPolyTime.mapWithInput hs hf
  have h1 := fixW' (cdw' hmass)
  have hh : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => p.2.2.headD 0)
      (encPair encOut (encPair encNat (encList encNat))) encNat := by fun_prop
  have hG := dagOf' hd hk hh
  have htl : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => p.2.2.tail)
      (encPair encOut (encPair encNat (encList encNat))) (encList encNat) := by fun_prop
  have h2 := wW' hG (lenB' hG) (show ComputableInPolyTime (fun _ : OutL × (ℕ × List ℕ) => 0)
    (encPair encOut (encPair encNat (encList encNat))) encNat by fun_prop) htl
  have hb : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => p.2.2.isEmpty)
      (encPair encOut (encPair encNat (encList encNat))) encBool := by fun_prop
  exact ComputableInPolyTime.ite' hb h1 h2
theorem lab1B_poly : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => lab1B p.1 p.2.1 p.2.2)
    (encPair encOut (encPair encNat (encList encNat))) (encList encNat) := by
  simp only [lab1B_eq]
  have hd : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => p.1)
      (encPair encOut (encPair encNat (encList encNat))) encOut := by fun_prop
  have hk : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => p.2.1)
      (encPair encOut (encPair encNat (encList encNat))) encNat := by fun_prop
  have hh : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => p.2.2.headD 0)
      (encPair encOut (encPair encNat (encList encNat))) encNat := by fun_prop
  have hG := dagOf' hd hk hh
  have htl : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => p.2.2.tail)
      (encPair encOut (encPair encNat (encList encNat))) (encList encNat) := by fun_prop
  have h2 := follow' hG (lenB' hG) (show ComputableInPolyTime (fun _ : OutL × (ℕ × List ℕ) => 0)
    (encPair encOut (encPair encNat (encList encNat))) encNat by fun_prop) htl
  have hb : ComputableInPolyTime (fun p : OutL × (ℕ × List ℕ) => p.2.2.isEmpty)
      (encPair encOut (encPair encNat (encList encNat))) encBool := by fun_prop
  exact ComputableInPolyTime.ite' hb (by fun_prop) h2
theorem gs2' {γ : Type} {encIn : γ ↪ List Bool} {ord : γ → List (ℕ × List ℕ)} {d : γ → OutL}
    {ms : γ → List ℕ}
    (ho : ComputableInPolyTime ord encIn R3.encOrd) (hd : ComputableInPolyTime d encIn encOut)
    (hms : ComputableInPolyTime ms encIn (encList encNat)) :
    ComputableInPolyTime (fun p : γ × (ℕ × List ℕ) => gs2 (ord p.1) (d p.1) (ms p.1) p.2.1 p.2.2)
      (encPair encIn (encPair encNat (encList encNat))) (encList encNat) := by
  unfold gs2
  have f1 := ComputableInPolyTime.fst encIn (encPair encNat (encList encNat))
  have hk : ComputableInPolyTime (fun p : γ × (ℕ × List ℕ) => p.2.1)
      (encPair encIn (encPair encNat (encList encNat))) encNat := by fun_prop
  have hi := getD_bin 0 (hms.comp f1) (posO' (ho.comp f1) hk)
  have hG := dagOf' (hd.comp f1) hk hi
  exact wW' hG (lenB' hG) (by fun_prop) (by fun_prop)
theorem lab2B' {γ : Type} {encIn : γ ↪ List Bool} {ord : γ → List (ℕ × List ℕ)} {d : γ → OutL}
    {ms : γ → List ℕ}
    (ho : ComputableInPolyTime ord encIn R3.encOrd) (hd : ComputableInPolyTime d encIn encOut)
    (hms : ComputableInPolyTime ms encIn (encList encNat)) :
    ComputableInPolyTime (fun p : γ × (ℕ × List ℕ) => lab2B (ord p.1) (d p.1) (ms p.1) p.2.1 p.2.2)
      (encPair encIn (encPair encNat (encList encNat))) (encList encNat) := by
  unfold lab2B
  have f1 := ComputableInPolyTime.fst encIn (encPair encNat (encList encNat))
  have hk : ComputableInPolyTime (fun p : γ × (ℕ × List ℕ) => p.2.1)
      (encPair encIn (encPair encNat (encList encNat))) encNat := by fun_prop
  have hi := getD_bin 0 (hms.comp f1) (posO' (ho.comp f1) hk)
  have hG := dagOf' (hd.comp f1) hk hi
  exact follow' hG (lenB' hG) (by fun_prop) (by fun_prop)
abbrev encWX : ((PartL × OutL × LInst) × List ℕ) ↪ List Bool := encPair encPDL (encList encNat)
theorem g2_eq (pl : PartL) (d : OutL) (L : LInst) (m : List ℕ) : g2 pl d L m =
    if decide (m.length < pl.2.length) then gS (ordL pl d L) d m
    else blockW (ns2 d) (gs2 (ordL pl d L) d (m.take pl.2.length)) (m.drop pl.2.length) := by
  unfold g2; simp only [decide_eq_true_eq]
theorem wtA_eq (pl : PartL) (d : OutL) (L : LInst) (hist : List ℕ) : wtA pl d L hist =
    if decide (hist.length < (ns1 d).sum) then blockW (ns1 d) (g1B d) hist
    else g2 pl d L (hist.drop (ns1 d).sum) := by
  unfold wtA; simp only [decide_eq_true_eq]
theorem g2_poly : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ => g2 x.1.1 x.1.2.1 x.1.2.2 x.2)
    encWX (encList encNat) := by
  simp only [g2_eq]
  have hp : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ => x.1.1) encWX encPL := by fun_prop
  have hd : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ => x.1.2.1) encWX encOut := by
    fun_prop
  have hL : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ => x.1.2.2) encWX encL := by
    fun_prop
  have hm : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ => x.2) encWX (encList encNat) := by
    fun_prop
  have ho := ordL' hp hd hL
  have hn := lenB' (show ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ => x.1.1.2) encWX
    (encList encNat) by fun_prop)
  have hb : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ => decide (x.2.length < x.1.1.2.length))
      encWX encBool := by
    have h := ComputableInPolyTime.binary_lt.comp ((lenB' hm).prod hn); exact h
  have h1 := gS' ho hd hm
  have hA := ns2' hd
  have hB := drop' hm hn
  have hC := gs2' ho hd (take' hm hn)
  have h2 : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ => blockW (ns2 x.1.2.1)
      (gs2 (ordL x.1.1 x.1.2.1 x.1.2.2) x.1.2.1 (x.2.take x.1.1.2.length)) (x.2.drop x.1.1.2.length))
      encWX (encList encNat) := blockW' hA hB hC
  exact ComputableInPolyTime.ite' hb h1 h2
theorem wtA_poly : ComputableInPolyTime
    (fun x : (PartL × OutL × LInst) × List ℕ => wtA x.1.1 x.1.2.1 x.1.2.2 x.2) encWX (encList encNat) := by
  simp only [wtA_eq]
  have hd : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ => x.1.2.1) encWX encOut := by
    fun_prop
  have hm : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ => x.2) encWX (encList encNat) := by
    fun_prop
  have hS := sumN' (ns1' hd)
  have hb : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ =>
      decide (x.2.length < (ns1 x.1.2.1).sum)) encWX encBool := by
    have h := ComputableInPolyTime.binary_lt.comp ((lenB' hm).prod hS); exact h
  have hg : ComputableInPolyTime (fun p : ((PartL × OutL × LInst) × List ℕ) × (ℕ × List ℕ) =>
      g1B p.1.1.2.1 p.2.1 p.2.2) (encPair encWX (encPair encNat (encList encNat))) (encList encNat) := by
    have h := g1B_poly.comp ((hd.comp (ComputableInPolyTime.fst encWX (encPair encNat (encList encNat)))).prod
      (ComputableInPolyTime.snd encWX (encPair encNat (encList encNat))))
    exact h
  have hA := ns1' hd
  have h1 : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ => blockW (ns1 x.1.2.1)
      (g1B x.1.2.1) x.2) encWX (encList encNat) := blockW' hA hm hg
  have hB := drop' hm hS
  have hX : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ => x.1) encWX encPDL := by fun_prop
  have h2 : ComputableInPolyTime (fun x : (PartL × OutL × LInst) × List ℕ =>
      g2 x.1.1 x.1.2.1 x.1.2.2 (x.2.drop (ns1 x.1.2.1).sum)) encWX (encList encNat) := by
    have h := g2_poly.comp (hX.prod hB); exact h
  exact ComputableInPolyTime.ite' hb h1 h2
theorem szOut_le (d : OutL) : szOut d ≤ (encOut d).length := by
  have h1 : (encList (encList encSt) d.2.2.1).length ≤ (encOut d).length := by
    have a := enc_le_pair_right (encList (encList (encPair encNat encNat)))
      (encPair (encList (encList encNat)) (encPair (encList (encList encSt)) encPiA)) d
    have b := enc_le_pair_right (encList (encList encNat)) (encPair (encList (encList encSt)) encPiA) d.2
    have c := enc_le_pair_left (encList (encList encSt)) encPiA d.2.2
    exact c.trans (b.trans a)
  have h2 : ∀ bl : List StL, (bl.map fun st => st.2.2.length + 1).sum ≤ (encList encSt bl).length := by
    intro bl
    rw [length_encList]
    apply List.sum_le_sum
    intro st _
    have a := len_le_enc encWArc st.2.2
    have b := enc_le_pair_right (encList encNat) (encPair (encPair encNat encNat) (encList encWArc)) st
    have c := enc_le_pair_right (encPair encNat encNat) (encList encWArc) st.2
    change (encPair (encPair encNat encNat) (encList encWArc) st.2).length ≤ (encSt st).length at b
    omega
  unfold szOut
  rw [length_encList] at h1
  have h3 : d.2.2.1.length + (d.2.2.1.map fun bl => (bl.map fun st => st.2.2.length + 1).sum).sum =
      (d.2.2.1.map fun bl => (bl.map fun st => st.2.2.length + 1).sum + 1).sum := by
    rw [List.sum_map_add]; simp; omega
  have h4 : (d.2.2.1.map fun bl => (bl.map fun st => st.2.2.length + 1).sum + 1).sum ≤
      (d.2.2.1.map fun bl => 2 * (encList encSt bl).length + 1).sum :=
    List.sum_le_sum (fun bl _ => by have := h2 bl; omega)
  omega
def XL (d : OutL) (k : ℕ) : List ℕ := (sts d k).flatMap fun st => 0 :: st.2.2.map fun _ => 0
def TL (pl : PartL) (d : OutL) : List ℕ :=
  ((List.range (nbk d)).flatMap fun k => 0 :: XL d k) ++
    (pl.2.map (fun _ => 0) ++ (List.range (nbk d)).flatMap (XL d))
theorem XL_len (d : OutL) (k : ℕ) : (XL d k).length = Wk d k := by
  unfold XL Wk; simp [List.length_flatMap]
theorem Tn_eq (pl : PartL) (d : OutL) : Tn pl d = (TL pl d).length := by
  unfold Tn ns1 ns2 TL
  simp [List.length_flatMap, XL_len]
theorem XL' {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL} {k : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encOut) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => XL (d x) (k x)) encIn (encList encNat) := by
  unfold XL
  have hs := sts' hd hk
  have hf : ComputableInPolyTime (fun p : γ × StL => 0 :: p.2.2.2.map fun _ => 0)
      (encPair encIn encSt) (encList encNat) := by
    have hm : ComputableInPolyTime (fun p : γ × StL => p.2.2.2.map fun _ => 0)
        (encPair encIn encSt) (encList encNat) := by
      have hg : ComputableInPolyTime (fun p : γ × StL => p.2.2.2) (encPair encIn encSt) encG := by fun_prop
      have hc : ComputableInPolyTime (fun _ : (γ × StL) × WArc => (0 : ℕ))
          (encPair (encPair encIn encSt) encWArc) encNat := by fun_prop
      exact ComputableInPolyTime.mapWithInput hg hc
    fun_prop
  exact ComputableInPolyTime.flatMapWithInput hs hf
theorem Tn_unary : ComputableInPolyTime (fun x : PartL × OutL × LInst => Tn x.1 x.2.1) encPDL encUnary := by
  simp only [Tn_eq]
  apply lenU'
  unfold TL
  have hd : ComputableInPolyTime (fun x : PartL × OutL × LInst => x.2.1) encPDL encOut := by fun_prop
  have hr := nbkR' hd
  have hf1 : ComputableInPolyTime (fun p : (PartL × OutL × LInst) × ℕ => 0 :: XL p.1.2.1 p.2)
      (encPair encPDL encNat) (encList encNat) := by
    have := XL' (hd.comp (ComputableInPolyTime.fst encPDL encNat)) (ComputableInPolyTime.snd encPDL encNat)
    fun_prop
  have hf2 : ComputableInPolyTime (fun p : (PartL × OutL × LInst) × ℕ => XL p.1.2.1 p.2)
      (encPair encPDL encNat) (encList encNat) :=
    XL' (hd.comp (ComputableInPolyTime.fst encPDL encNat)) (ComputableInPolyTime.snd encPDL encNat)
  have a := ComputableInPolyTime.flatMapWithInput (f := fun x k => 0 :: XL x.2.1 k) hr hf1
  have b := ComputableInPolyTime.flatMapWithInput (f := fun x k => XL x.2.1 k) hr hf2
  have hz : ComputableInPolyTime (fun x : PartL × OutL × LInst => x.1.2.map fun _ => 0) encPDL
      (encList encNat) := by
    have hg : ComputableInPolyTime (fun x : PartL × OutL × LInst => x.1.2) encPDL (encList encNat) := by
      fun_prop
    have hc : ComputableInPolyTime (fun _ : (PartL × OutL × LInst) × ℕ => (0 : ℕ))
        (encPair encPDL encNat) encNat := by fun_prop
    exact ComputableInPolyTime.mapWithInput hg hc
  fun_prop
end ALG2
end CoordBoundaries.Throughput
end


