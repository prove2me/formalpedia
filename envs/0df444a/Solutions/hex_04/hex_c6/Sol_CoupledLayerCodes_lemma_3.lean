-- Prove2me | solution 1 for CoupledLayerCodes.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:31:59.500099+00:00
-- url     : https://prove2.me/submissions/a3885608-8c36-44fd-bc84-4eeb97362304

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

open Classical

open CoupledLayerCodes

namespace P2M_04c6a84d

open CoupledLayerCodes

/-- The term of `layerA` for a single-qubit excitation is a single-site Pauli. -/
lemma termE_single {G Q1 Q2 : Type} [Group G] (act1 : Q1 → G → Q1) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (q1 : Q1) (v : Pauli1) (q2 : Q2) :
    termE act1 c rep2 elt2 (single q1 v) q2 =
      Finsupp.single (act1 q1 (elt2 q2), rep2 q2) (c (elt2 q2) v) := by
  unfold termE actR permute relabel single
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]

lemma free_right_cancel {G X : Type} [Group G] (act : X → G → X) (hact : IsRightAction act)
    (hfree : IsFreeRight act) (x : X) (g h : G) (e : act x g = act x h) : g = h := by
  have h1 : act (act x g) h⁻¹ = act (act x h) h⁻¹ := by rw [e]
  rw [hact.2, hact.2, mul_inv_cancel, hact.1] at h1
  have := hfree x _ h1
  exact mul_inv_eq_one.mp this

lemma free_left_cancel {G X : Type} [Group G] (act : G → X → X) (hact : IsLeftAction act)
    (hfree : IsFreeLeft act) (x : X) (g h : G) (e : act g x = act h x) : g = h := by
  have h1 : act h⁻¹ (act g x) = act h⁻¹ (act h x) := by rw [e]
  rw [hact.2, hact.2, inv_mul_cancel, hact.1] at h1
  have := hfree _ x h1
  exact (inv_mul_eq_one.mp this).symm

/-- Membership in the support of `layerA` for a single-qubit excitation. -/
lemma mem_support_layerA {G Q1 Q2 : Type} [Group G] (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2)
    (c : G → Cliff1) (rep2 : Q2 → Q2) (elt2 : Q2 → G) (hact1 : IsRightAction act1)
    (hfree1 : IsFreeRight act1) (hsec : IsLeftSection act2 rep2 elt2)
    (P : PauliType) (F : Pauli Q2) (q1 : Q1) (x : Q1 × Q2) :
    x ∈ (layerA act1 c rep2 elt2 (pauliAt P q1) F).support ↔
      ∃ q2 ∈ F.support, x = (act1 q1 (elt2 q2), rep2 q2) := by
  have hv : P.vec ≠ 0 := by
    cases P <;> simp [PauliType.vec]
  have hinj : ∀ a b : Q2, (act1 q1 (elt2 a), rep2 a) = (act1 q1 (elt2 b), rep2 b) → a = b := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    have he : elt2 a = elt2 b := free_right_cancel act1 hact1 hfree1 q1 _ _ hab.1
    rw [← hsec.1 a, ← hsec.1 b, he, hab.2]
  unfold layerA pauliAt
  rw [Finsupp.mem_support_iff]
  simp only [termE_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
  constructor
  · intro hne
    obtain ⟨q2, hq2, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨q2, hq2, ?_⟩
    by_contra hx
    exact hne2 (if_neg (fun h => hx h.symm))
  · rintro ⟨q2, hq2, rfl⟩
    rw [Finset.sum_eq_single q2]
    · rw [if_pos rfl]
      intro h0
      exact hv ((c (elt2 q2)).map_eq_zero_iff.mp h0)
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (hinj b q2 h)
    · intro h
      exact absurd hq2 h

end P2M_04c6a84d

theorem solution {G Q1 Q2 : Type} [Group G] (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (hact1 : IsRightAction act1) (hfree1 : IsFreeRight act1)
    (hact2 : IsLeftAction act2) (hfree2 : IsFreeLeft act2) (hc : IsCliffRep c)
    (hsec : IsLeftSection act2 rep2 elt2)
    (P : PauliType) (F : Pauli Q2) (q1 q1' : Q1) :
    ((layerA act1 c rep2 elt2 (pauliAt P q1) F).support ∩
        (layerA act1 c rep2 elt2 (pauliAt P q1') F).support).Nonempty ↔
      ∃! g : G, q1' = act1 q1 g ∧ (F.support ∩ (actL act2 c g F).support).Nonempty := by
  -- the support of `actL g F` is the image of the support of `F` under `g`
  have hL : ∀ g : G, ∀ y : Q2,
      y ∈ (actL act2 c g F).support ↔ ∃ q2 ∈ F.support, act2 g q2 = y := by
    intro g y
    have hinj : Function.Injective (act2 g) := by
      intro a b hab
      have h1 : act2 g⁻¹ (act2 g a) = act2 g⁻¹ (act2 g b) := by rw [hab]
      rwa [hact2.2, hact2.2, inv_mul_cancel, hact2.1, hact2.1] at h1
    unfold actL permute
    rw [Finsupp.mapDomain_support_of_injective hinj,
      Finsupp.support_mapRange_of_injective _ _ (c g).symm.injective, Finset.mem_image]
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [P2M_04c6a84d.mem_support_layerA act1 act2 c rep2 elt2 hact1 hfree1 hsec] at hx1 hx2
    obtain ⟨q2, hq2, rfl⟩ := hx1
    obtain ⟨q2', hq2', he⟩ := hx2
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    have hq1' : q1' = act1 q1 (elt2 q2 * (elt2 q2')⁻¹) := by
      rw [← hact1.2, he1, hact1.2, mul_inv_cancel, hact1.1]
    refine ⟨elt2 q2 * (elt2 q2')⁻¹, ⟨hq1', ?_⟩, ?_⟩
    · refine ⟨q2, Finset.mem_inter.mpr ⟨hq2, (hL _ q2).mpr ⟨q2', hq2', ?_⟩⟩⟩
      calc act2 (elt2 q2 * (elt2 q2')⁻¹) q2'
          = act2 (elt2 q2 * (elt2 q2')⁻¹) (act2 (elt2 q2') (rep2 q2')) := by rw [hsec.1]
        _ = act2 (elt2 q2) (rep2 q2) := by rw [hact2.2, inv_mul_cancel_right, he2]
        _ = q2 := hsec.1 q2
    · rintro g' ⟨hg', _⟩
      rw [hq1'] at hg'
      exact P2M_04c6a84d.free_right_cancel act1 hact1 hfree1 q1 _ _ hg'.symm
  · rintro ⟨g, ⟨hg, ⟨y, hy⟩⟩, _⟩
    rw [Finset.mem_inter] at hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [hL] at hy2
    obtain ⟨q2', hq2', rfl⟩ := hy2
    refine ⟨(act1 q1 (elt2 (act2 g q2')), rep2 (act2 g q2')), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact (P2M_04c6a84d.mem_support_layerA act1 act2 c rep2 elt2 hact1 hfree1 hsec
        P F q1 _).mpr ⟨_, hy1, rfl⟩
    · rw [P2M_04c6a84d.mem_support_layerA act1 act2 c rep2 elt2 hact1 hfree1 hsec]
      refine ⟨q2', hq2', ?_⟩
      have hr : rep2 (act2 g q2') = rep2 q2' := hsec.2 g q2'
      -- `elt2 (g · q2') = g * elt2 q2'` by freeness of the left action
      have helt : elt2 (act2 g q2') = g * elt2 q2' := by
        apply P2M_04c6a84d.free_left_cancel act2 hact2 hfree2 (rep2 q2')
        rw [← hr, hsec.1, hr, ← hact2.2, hsec.1]
      rw [hr, helt, hg, hact1.2]
