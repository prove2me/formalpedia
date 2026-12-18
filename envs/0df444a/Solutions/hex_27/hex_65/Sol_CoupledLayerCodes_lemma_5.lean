-- Prove2me | solution 1 for CoupledLayerCodes.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:08:31.532141+00:00
-- url     : https://prove2.me/submissions/c17a5bf8-c25a-4007-800c-47cdb5e05e79

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

open Classical
open CoupledLayerCodes

private lemma act1_inv_cancel {G Q1 : Type*} [Group G] (act1 : Q1 → G → Q1)
    (hact1 : IsRightAction act1) (hfree1 : IsFreeRight act1)
    {q : Q1} {g h : G} (heq : act1 q g = act1 q h) : g = h := by
  have h1 : act1 q (g * h⁻¹) = q := by
    rw [← hact1.2, heq, hact1.2, mul_inv_cancel, hact1.1]
  exact eq_of_mul_inv_eq_one (hfree1 q (g * h⁻¹) h1)

private lemma act2_inj {G Q2 : Type*} [Group G] (act2 : G → Q2 → Q2)
    (hact2 : IsLeftAction act2) (g : G) : Function.Injective (act2 g) := by
  intro x y hxy
  calc x = act2 1 x := (hact2.1 x).symm
    _ = act2 (g⁻¹ * g) x := by rw [inv_mul_cancel]
    _ = act2 g⁻¹ (act2 g x) := (hact2.2 g⁻¹ g x).symm
    _ = act2 g⁻¹ (act2 g y) := by rw [hxy]
    _ = act2 (g⁻¹ * g) y := hact2.2 g⁻¹ g y
    _ = act2 1 y := by rw [inv_mul_cancel]
    _ = y := hact2.1 y

private lemma act2_inv_cancel {G Q2 : Type*} [Group G] (act2 : G → Q2 → Q2)
    (hact2 : IsLeftAction act2) (hfree2 : IsFreeLeft act2)
    {q : Q2} {g h : G} (heq : act2 g q = act2 h q) : g = h := by
  have h1 : act2 (h⁻¹ * g) q = q := by
    rw [← hact2.2, heq, hact2.2, inv_mul_cancel, hact2.1]
  exact (eq_of_inv_mul_eq_one (hfree2 (h⁻¹ * g) q h1)).symm

private lemma pauliType_vec_ne_zero (P : PauliType) : P.vec ≠ 0 := by
  cases P <;> decide

private lemma mem_support_actL_iff {G Q2 : Type*} [Group G] (act2 : G → Q2 → Q2)
    (c : G → Cliff1) (hact2 : IsLeftAction act2) (g : G) (F : Pauli Q2) (y : Q2) :
    y ∈ (actL act2 c g F).support ↔ ∃ q2 ∈ F.support, act2 g q2 = y := by
  simp only [actL, permute]
  set M := Finsupp.mapRange (c g).symm (c g).symm.map_zero F
  have hM : ∀ x, x ∈ M.support ↔ x ∈ F.support := by
    intro x
    simp only [M, Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq]
    exact not_congr (LinearEquiv.map_eq_zero_iff (c g).symm)
  constructor
  · intro hy
    have hy' := Finsupp.mapDomain_support hy
    rw [Finset.mem_image] at hy'
    rcases hy' with ⟨x, hx, rfl⟩
    exact ⟨x, (hM x).mp hx, rfl⟩
  · rintro ⟨q2, hq2, rfl⟩
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply (act2_inj act2 hact2 g)]
    exact Finsupp.mem_support_iff.mp ((hM q2).mpr hq2)

private lemma mem_support_layerA_pauliAt_iff {G Q1 Q2 : Type} [Group G]
    (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (hact1 : IsRightAction act1)
    (hfree1 : IsFreeRight act1) (hsec : IsLeftSection act2 rep2 elt2)
    (P : PauliType) (F : Pauli Q2) (q1 : Q1) (y : Q1 × Q2) :
    y ∈ (layerA act1 c rep2 elt2 (pauliAt P q1) F).support ↔
      ∃ q2 ∈ F.support, y = (act1 q1 (elt2 q2), rep2 q2) := by
  let f : Q2 → Q1 × Q2 := fun q2 => (act1 q1 (elt2 q2), rep2 q2)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 : act1 q1 (elt2 a) = act1 q1 (elt2 b) := congrArg Prod.fst hab
    have h2 : rep2 a = rep2 b := congrArg Prod.snd hab
    have helt : elt2 a = elt2 b := act1_inv_cancel act1 hact1 hfree1 h1
    calc a = act2 (elt2 a) (rep2 a) := (hsec.1 a).symm
      _ = act2 (elt2 b) (rep2 b) := by rw [helt, h2]
      _ = b := hsec.1 b
  have hlayer : layerA act1 c rep2 elt2 (pauliAt P q1) F =
      ∑ q2 ∈ F.support, Finsupp.single (f q2) (c (elt2 q2) P.vec) := by
    simp only [layerA, termE, actR, permute, relabel, pauliAt, single]
    refine Finset.sum_congr rfl fun q2 _ => ?_
    rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rw [hlayer, Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
  constructor
  · intro hy
    by_contra hno
    apply hy
    refine Finset.sum_eq_zero fun q2 hq2 => ?_
    rw [Finsupp.single_apply, if_neg]
    intro heq
    exact hno ⟨q2, hq2, heq.symm⟩
  · rintro ⟨q2, hq2, rfl⟩
    rw [Finset.sum_eq_single q2]
    · rw [Finsupp.single_apply, if_pos rfl]
      exact (LinearEquiv.map_ne_zero_iff (c (elt2 q2))).mpr (pauliType_vec_ne_zero P)
    · intro b _ hne
      rw [Finsupp.single_apply, if_neg]
      intro heq
      exact hne (hf_inj heq)
    · intro hnq2
      exact absurd hq2 hnq2

theorem solution {G Q1 Q2 : Type} [Group G] (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (hact1 : IsRightAction act1) (hfree1 : IsFreeRight act1)
    (hact2 : IsLeftAction act2) (hfree2 : IsFreeLeft act2) (hc : IsCliffRep c)
    (hsec : IsLeftSection act2 rep2 elt2)
    (P P' : PauliType) (F F' : Pauli Q2) (q1 q1' : Q1) :
    ((layerA act1 c rep2 elt2 (pauliAt P q1) F).support ∩
        (layerA act1 c rep2 elt2 (pauliAt P' q1') F').support).Nonempty ↔
      ∃! g : G, q1' = act1 q1 g ∧ (F.support ∩ (actL act2 c g F').support).Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    rw [Finset.mem_inter, mem_support_layerA_pauliAt_iff act1 act2 c rep2 elt2 hact1 hfree1 hsec,
      mem_support_layerA_pauliAt_iff act1 act2 c rep2 elt2 hact1 hfree1 hsec] at hy
    rcases hy with ⟨⟨q2, hq2, rfl⟩, ⟨q2', hq2', heq⟩⟩
    have hfst : act1 q1 (elt2 q2) = act1 q1' (elt2 q2') := congrArg Prod.fst heq
    have hsnd : rep2 q2 = rep2 q2' := congrArg Prod.snd heq
    let g := elt2 q2 * (elt2 q2')⁻¹
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · calc q1' = act1 q1' 1 := (hact1.1 q1').symm
        _ = act1 q1' (elt2 q2' * (elt2 q2')⁻¹) := by rw [mul_inv_cancel]
        _ = act1 (act1 q1' (elt2 q2')) (elt2 q2')⁻¹ := (hact1.2 q1' _ _).symm
        _ = act1 (act1 q1 (elt2 q2)) (elt2 q2')⁻¹ := by rw [hfst]
        _ = act1 q1 g := hact1.2 q1 _ _
    · refine ⟨q2, Finset.mem_inter_of_mem hq2 ?_⟩
      rw [mem_support_actL_iff act2 c hact2]
      refine ⟨q2', hq2', ?_⟩
      calc act2 g q2' = act2 (elt2 q2 * (elt2 q2')⁻¹) (act2 (elt2 q2') (rep2 q2')) := by
              rw [hsec.1 q2']
        _ = act2 (elt2 q2 * (elt2 q2')⁻¹ * elt2 q2') (rep2 q2') := hact2.2 _ _ _
        _ = act2 (elt2 q2) (rep2 q2') := by rw [inv_mul_cancel_right]
        _ = act2 (elt2 q2) (rep2 q2) := by rw [hsnd]
        _ = q2 := hsec.1 q2
    · intro g' ⟨hq1', _⟩
      have h1 : act1 q1 g' = act1 q1 g := by
        rw [← hq1']
        calc q1' = act1 q1' 1 := (hact1.1 q1').symm
          _ = act1 q1' (elt2 q2' * (elt2 q2')⁻¹) := by rw [mul_inv_cancel]
          _ = act1 (act1 q1' (elt2 q2')) (elt2 q2')⁻¹ := (hact1.2 q1' _ _).symm
          _ = act1 (act1 q1 (elt2 q2)) (elt2 q2')⁻¹ := by rw [hfst]
          _ = act1 q1 g := hact1.2 q1 _ _
      exact act1_inv_cancel act1 hact1 hfree1 h1
  · rintro ⟨g, ⟨hq1', ⟨q2, hq2⟩⟩, _⟩
    rw [Finset.mem_inter, mem_support_actL_iff act2 c hact2] at hq2
    rcases hq2 with ⟨hq2, ⟨q2', hq2', hact_eq⟩⟩
    have hrep : rep2 q2 = rep2 q2' := by
      rw [← hact_eq, hsec.2 g q2']
    have helt : elt2 q2 = g * elt2 q2' := by
      apply act2_inv_cancel act2 hact2 hfree2 (q := rep2 q2)
      calc act2 (elt2 q2) (rep2 q2) = q2 := hsec.1 q2
        _ = act2 g q2' := hact_eq.symm
        _ = act2 g (act2 (elt2 q2') (rep2 q2')) := by rw [hsec.1 q2']
        _ = act2 (g * elt2 q2') (rep2 q2') := hact2.2 _ _ _
        _ = act2 (g * elt2 q2') (rep2 q2) := by rw [hrep]
    have hfst : act1 q1 (elt2 q2) = act1 q1' (elt2 q2') := by
      rw [helt, ← hact1.2, ← hq1']
    refine ⟨(act1 q1 (elt2 q2), rep2 q2), Finset.mem_inter_of_mem ?_ ?_⟩
    · rw [mem_support_layerA_pauliAt_iff act1 act2 c rep2 elt2 hact1 hfree1 hsec]
      exact ⟨q2, hq2, rfl⟩
    · rw [mem_support_layerA_pauliAt_iff act1 act2 c rep2 elt2 hact1 hfree1 hsec]
      exact ⟨q2', hq2', Prod.ext hfst hrep⟩
