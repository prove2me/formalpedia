-- Prove2me | Definitions.hex_06.hex_1a.Def_CB_185
-- name    : CB_185
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:00:15.140873+00:00
-- url     : https://prove2.me/theorems/061a12de-ee3f-5574-ac0f-b9ad46a8de7d
-- title:
--   Coordinating Boundaries library, part 185
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R3.PolyH` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_123`, `Definitions.Def_CB_22`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_f6.hex_49.Def_CB_123
import Definitions.hex_96.hex_96.Def_CB_22

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encP2 encPP)
theorem iteP' {γ β : Type} {encIn : γ ↪ List Bool} {encOut : β ↪ List Bool} (p : γ → Prop)
    [DecidablePred p] {f g : γ → β}
    (hc : ComputableInPolyTime (fun x => decide (p x)) encIn encBool)
    (hf : ComputableInPolyTime f encIn encOut) (hg : ComputableInPolyTime g encIn encOut) :
    ComputableInPolyTime (fun x => if p x then f x else g x) encIn encOut := by
  have h := ComputableInPolyTime.ite' hc hf hg
  simpa using h
@[fun_prop]
theorem i2' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst} {hist : γ → List ℕ}
    {B : γ → ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL)
    (hh : ComputableInPolyTime hist encIn (encList encNat)) (hB : ComputableInPolyTime B encIn encNat) :
    ComputableInPolyTime (fun x => i2 (D x) (L x) (hist x) (B x)) encIn encNat := by
  unfold i2
  have ho := ordU' hD hL
  have hl : ComputableInPolyTime (fun x => (ordU (D x) (L x)).map Prod.fst) encIn (encList encNat) := by
    have hf : ComputableInPolyTime (fun r : γ × (ℕ × List ℕ) => r.2.1)
        (encPair encIn (encPair encNat (encList encNat))) encNat := by fun_prop
    have h := ComputableInPolyTime.mapWithInput (f := fun (_ : γ) (t : ℕ × List ℕ) => t.1)
      (encB := encNat) ho hf
    exact h
  have hi := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.idxOfWithInput hl hB)
  have hn := lenB' (show ComputableInPolyTime (fun x => (D x).1.2) encIn (encList encNat) by fun_prop)
  have hs : ComputableInPolyTime (fun x => (D x).1.2.length + ((ordU (D x) (L x)).map Prod.fst).idxOf (B x))
      encIn encNat := by
    have h := ComputableInPolyTime.binary_add.comp (hn.prod hi); exact h
  exact getD_bin _ hh hs
@[fun_prop]
theorem keepBlk' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst} {hist : γ → List ℕ}
    {j : γ → ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL)
    (hh : ComputableInPolyTime hist encIn (encList encNat)) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => keepBlk (D x) (L x) (hist x) (j x)) encIn encNat := by
  unfold keepBlk
  have hl := blN' hD hL hj
  have hr := brN' hD hL hj
  have c1 : ComputableInPolyTime (fun x => decide (blN (D x) (L x) (j x) = brN (D x) (L x) (j x)))
      encIn encBool := by fun_prop
  have c2 : ComputableInPolyTime (fun x => decide (j x ∈ Jl (D x) (L x))) encIn encBool :=
    ComputableInPolyTime.decide_mem (Jl' hD hL) hj
  have hc : ComputableInPolyTime (fun x => (D x).2.1) encIn encCfg := by fun_prop
  have he := entry' hc hl (i2' hD hL hh hl)
  have c3 : ComputableInPolyTime (fun x => decide (j x ∈ (entry (D x).2.1 (blN (D x) (L x) (j x))
      (i2 (D x) (L x) (hist x) (blN (D x) (L x) (j x)))).1)) encIn encBool :=
    ComputableInPolyTime.decide_mem ((ComputableInPolyTime.fst _ _).comp he) hj
  have c4 := sideB' hD hL hj
  refine iteP' _ c1 hl (iteP' _ c2 (iteP' _ c3 hl hr) ?_)
  have h := ComputableInPolyTime.ite' c4 hl hr
  exact h
def keepF (D : Dat) (L : LInst) (hist : List ℕ) (j : ℕ) : LSched :=
  if j ∈ (entry D.2.1 (keepBlk D L hist j) (i2 D L hist (keepBlk D L hist j))).1 then
    (execOf (entry D.2.1 (keepBlk D L hist j) (i2 D L hist (keepBlk D L hist j))) j).elim []
      (fun iu => if iu.1 < L.1 then [(j, iu.1, iu.2)] else [])
  else []
theorem keepS_eq' (D : Dat) (L : LInst) (hist : List ℕ) :
    keepS D L hist = (List.range L.2.length).flatMap (keepF D L hist) := by
  unfold keepS keepF
  congr 1
  funext j
  split_ifs with h
  · rcases execOf (entry D.2.1 (keepBlk D L hist j) (i2 D L hist (keepBlk D L hist j))) j with _ | iu <;> rfl
  · rfl
@[fun_prop]
theorem keepS' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst} {hist : γ → List ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL)
    (hh : ComputableInPolyTime hist encIn (encList encNat)) :
    ComputableInPolyTime (fun x => keepS (D x) (L x) (hist x)) encIn encS := by
  simp only [keepS_eq']
  have hr := rangeB' (lenU' (show ComputableInPolyTime (fun x => (L x).2) encIn (encList (encPair encNat (encPair encNat encNat))) by fun_prop))
  have hD' := hD.comp (ComputableInPolyTime.fst encIn encNat)
  have hL' := hL.comp (ComputableInPolyTime.fst encIn encNat)
  have hh' := hh.comp (ComputableInPolyTime.fst encIn encNat)
  have hj := ComputableInPolyTime.snd encIn encNat
  have hk := keepBlk' hD' hL' hh' hj
  have hc : ComputableInPolyTime (fun q : γ × ℕ => (D q.1).2.1) (encPair encIn encNat) encCfg := by fun_prop
  have he := entry' hc hk (i2' hD' hL' hh' hk)
  have c1 : ComputableInPolyTime (fun q : γ × ℕ => decide (q.2 ∈ (entry (D q.1).2.1 (keepBlk (D q.1) (L q.1)
      (hist q.1) q.2) (i2 (D q.1) (L q.1) (hist q.1) (keepBlk (D q.1) (L q.1) (hist q.1) q.2))).1))
      (encPair encIn encNat) encBool :=
    ComputableInPolyTime.decide_mem ((ComputableInPolyTime.fst _ _).comp he) hj
  have hx := execOf' he hj
  have hb : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) =>
      if r.2.1 < (L r.1.1).1 then [(r.1.2, r.2.1, r.2.2)] else [])
      (encPair (encPair encIn encNat) encP2) encS := by
    have hm : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => (L r.1.1).1)
        (encPair (encPair encIn encNat) encP2) encNat := by fun_prop
    have u : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => r.2.1)
        (encPair (encPair encIn encNat) encP2) encNat := by fun_prop
    have c : ComputableInPolyTime (fun r : (γ × ℕ) × (ℕ × ℕ) => decide (r.2.1 < (L r.1.1).1))
        (encPair (encPair encIn encNat) encP2) encBool := by
      have h := ComputableInPolyTime.binary_lt.comp (u.prod hm); exact h
    exact iteP' _ c (by fun_prop) (by fun_prop)
  have hel := ComputableInPolyTime.optionElimWithInput (fallback := fun _ => ([] : LSched))
    (body := fun (q : γ × ℕ) (iu : ℕ × ℕ) => if iu.1 < (L q.1).1 then [(q.2, iu.1, iu.2)] else []) hx
    (by fun_prop) hb
  have hf := iteP' _ c1 hel (show ComputableInPolyTime (fun _ : γ × ℕ => ([] : LSched))
    (encPair encIn encNat) encS by fun_prop)
  have h := ComputableInPolyTime.flatMapWithInput (encB := (encPair encNat (encPair encNat encNat)))
    (f := fun (x : γ) (j : ℕ) => keepF (D x) (L x) (hist x) j) hr hf
  exact h
@[fun_prop]
theorem outG' {γ : Type} {encIn : γ ↪ List Bool} {D : γ → Dat} {L : γ → LInst} {hist : γ → List ℕ}
    (hD : ComputableInPolyTime D encIn encD) (hL : ComputableInPolyTime L encIn encL)
    (hh : ComputableInPolyTime hist encIn (encList encNat)) :
    ComputableInPolyTime (fun x => outG (D x) (L x) (hist x)) encIn encS := by
  unfold outG
  have h := better_polytime.comp (hL.prod ((matchS' hD hL hh).prod (keepS' hD hL hh)))
  exact h
end R3
end CoordBoundaries.Throughput
end


