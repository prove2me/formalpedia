-- Prove2me | solution 1 for CoupledLayerCodes.quotient_commute
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:47:30.484138+00:00
-- url     : https://prove2.me/submissions/ac0c080c-d7c5-4744-b070-9d6923d9dabc

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient

open CoupledLayerCodes

namespace P2M_3cf154ab

lemma sym1_add_left (a b c : Pauli1) : sym1 (a + b) c = sym1 a c + sym1 b c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

lemma sym1_add_right (a b c : Pauli1) : sym1 a (b + c) = sym1 a b + sym1 a c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]; ring

lemma sym1_zero_left (c : Pauli1) : sym1 0 c = 0 := by simp [sym1]

lemma sym1_zero_right (c : Pauli1) : sym1 c 0 = 0 := by simp [sym1]

lemma sym1_sum_right {ι : Type*} (s : Finset ι) (a : Pauli1) (f : ι → Pauli1) :
    sym1 a (∑ i ∈ s, f i) = ∑ i ∈ s, sym1 a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sym1_zero_right]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, sym1_add_right, ih]

lemma symp_zero_left {Ω : Type*} (R : Pauli Ω) : symp 0 R = 0 := by
  simp [symp]

lemma symp_add_left {Ω : Type*} (P P' R : Pauli Ω) :
    symp (P + P') R = symp P R + symp P' R := by
  unfold symp
  rw [Finsupp.sum_add_index']
  · intro q; exact sym1_zero_left _
  · intro q a b; exact sym1_add_left _ _ _

lemma symp_sum_left {Ω ι : Type*} (s : Finset ι) (P : ι → Pauli Ω) (R : Pauli Ω) :
    symp (∑ i ∈ s, P i) R = ∑ i ∈ s, symp (P i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symp_add_left, ih]

lemma symp_single_left {Ω : Type*} (r : Ω) (a : Pauli1) (R : Pauli Ω) :
    symp (single r a) R = sym1 a (R r) := by
  unfold symp single
  rw [Finsupp.sum_single_index]
  exact sym1_zero_left _

lemma det_aux : ∀ p q r t : ZMod 2, ((p, q) : Pauli1) ≠ 0 → ((r, t) : Pauli1) ≠ 0 →
    ((p, q) : Pauli1) ≠ (r, t) → p * t + q * r = 1 := by decide

/-- Every single-qubit Clifford (an invertible linear map of `𝔽₂²`) preserves `sym1`. -/
lemma sym1_map (u : Cliff1) (a b : Pauli1) : sym1 (u a) (u b) = sym1 a b := by
  have e1 : ((1, 0) : Pauli1) ≠ 0 := by decide
  have e2 : ((0, 1) : Pauli1) ≠ 0 := by decide
  have e12 : ((1, 0) : Pauli1) ≠ (0, 1) := by decide
  have h1 : u (1, 0) ≠ 0 := fun h => e1 (u.map_eq_zero_iff.mp h)
  have h2 : u (0, 1) ≠ 0 := fun h => e2 (u.map_eq_zero_iff.mp h)
  have h12 : u (1, 0) ≠ u (0, 1) := fun h => e12 (u.injective h)
  have hdec : ∀ x : Pauli1, x = x.1 • ((1, 0) : Pauli1) + x.2 • ((0, 1) : Pauli1) := by
    intro x; ext <;> simp
  have hdet := det_aux (u (1, 0)).1 (u (1, 0)).2 (u (0, 1)).1 (u (0, 1)).2 h1 h2 h12
  have h2' : (2 : ZMod 2) = 0 := rfl
  conv_lhs => rw [hdec a, hdec b, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [sym1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (a.1 * b.1 * (u (1, 0)).1 * (u (1, 0)).2 +
    a.2 * b.2 * (u (0, 1)).1 * (u (0, 1)).2) * h2' + (a.1 * b.2 + a.2 * b.1) * hdet

lemma free_right_cancel {G X : Type*} [Group G] (act : X → G → X) (hact : IsRightAction act)
    (hfree : IsFreeRight act) (x : X) (g h : G) (e : act x g = act x h) : g = h := by
  have h1 : act (act x g) h⁻¹ = act (act x h) h⁻¹ := by rw [e]
  rw [hact.2, hact.2, mul_inv_cancel, hact.1] at h1
  have := hfree x _ h1
  exact mul_inv_eq_one.mp this

lemma elt_act {G X : Type*} [Group G] (act : X → G → X) (rep : X → X) (elt : X → G)
    (hact : IsRightAction act) (hfree : IsFreeRight act) (hsec : IsRightSection act rep elt)
    (x : X) (g : G) : elt (act x g) = elt x * g := by
  apply free_right_cancel act hact hfree (rep x)
  have h1 := hsec.1 (act x g)
  rw [hsec.2 x g] at h1
  rw [h1, ← hact.2, hsec.1 x]

lemma actR_apply {G X : Type*} [Group G] (act : X → G → X) (hact : IsRightAction act)
    (c : G → Cliff1) (h : G) (P : Pauli X) (x : X) :
    actR act c h P x = c h (P (act x h⁻¹)) := by
  have hinj : Function.Injective (fun y => act y h) := by
    intro a b hab
    have h1 : act (act a h) h⁻¹ = act (act b h) h⁻¹ := by
      simp only at hab
      rw [hab]
    rwa [hact.2, hact.2, mul_inv_cancel, hact.1, hact.1] at h1
  have hx : act (act x h⁻¹) h = x := by rw [hact.2, inv_mul_cancel, hact.1]
  unfold actR permute
  have := Finsupp.mapDomain_apply hinj (Finsupp.mapRange (c h) (c h).map_zero P) (act x h⁻¹)
  simp only [hx] at this
  rw [this, Finsupp.mapRange_apply]

end P2M_3cf154ab

open P2M_3cf154ab

theorem solution {G Q J : Type*} [Group G] (act : Q → G → Q) (c : G → Cliff1)
    (s : J → Pauli Q) (rep : Q → Q) (elt : Q → G) (hact : IsRightAction act)
    (hfree : IsFreeRight act) (hc : IsCliffRep c) (hcomm : PairwiseCommute s)
    (hsym : ∀ j g, ∃ j', s j' = actR act c g (s j)) (hsec : IsRightSection act rep elt) :
    ∀ j j', symp (quotOp c rep elt (s j)) (quotOp c rep elt (s j')) = 0 := by
  classical
  intro j j'
  -- every translate of `s j'` commutes with `s j`
  have htr : ∀ h : G, symp (s j) (actR act c h (s j')) = 0 := by
    intro h
    obtain ⟨j'', hj''⟩ := hsym j' h
    rw [← hj'']
    exact hcomm j j''
  set P := s j with hP
  set P' := s j' with hP'
  set Hs : Finset G := (P'.support ×ˢ P.support).image (fun p => (elt p.1)⁻¹ * elt p.2)
    with hHs
  -- key identity: the quotient operator at `rep q`, transported back to `q`
  have key : ∀ q ∈ P.support, c (elt q) (quotOp c rep elt P' (rep q)) =
      ∑ h ∈ Hs, actR act c h P' q := by
    intro q hq
    have hQ : quotOp c rep elt P' (rep q) =
        ∑ q' ∈ P'.support.filter (fun q' => rep q' = rep q), (c (elt q')).symm (P' q') := by
      unfold quotOp
      rw [Finsupp.finsetSum_apply, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q' _
      unfold single
      rw [Finsupp.single_apply]
    rw [hQ, map_sum]
    rw [Finset.sum_congr rfl (fun h _ => actR_apply act hact c h P' q)]
    apply Finset.sum_of_injOn (fun q' => (elt q')⁻¹ * elt q)
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      simp only at hab
      have he : elt a = elt b := by
        have := mul_right_cancel hab
        exact inv_injective this
      rw [← hsec.1 a, ← hsec.1 b, ha.2, hb.2, he]
    · intro a ha
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha
      simp only [hHs, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
      exact ⟨(a, q), ⟨ha.1, hq⟩, rfl⟩
    · intro h _ hnot
      by_contra hne
      apply hnot
      have hP'ne : P' (act q h⁻¹) ≠ 0 := by
        intro h0; apply hne; rw [h0, map_zero]
      refine ⟨act q h⁻¹, ?_, ?_⟩
      · simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        exact ⟨Finsupp.mem_support_iff.mpr hP'ne, hsec.2 q h⁻¹⟩
      · simp only
        rw [elt_act act rep elt hact hfree hsec]
        group
    · intro q' hq'
      rw [Finset.mem_filter] at hq'
      have hq'q : act q ((elt q')⁻¹ * elt q)⁻¹ = q' := by
        rw [mul_inv_rev, inv_inv]
        have e : act q ((elt q)⁻¹ * elt q') =
            act (act (rep q) (elt q)) ((elt q)⁻¹ * elt q') := by rw [hsec.1 q]
        rw [e, hact.2, mul_inv_cancel_left, ← hq'.2, hsec.1]
      rw [hq'q]
      have hce : elt q = elt q' * ((elt q')⁻¹ * elt q) := by group
      conv_lhs => rw [hce, hc]
      rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have step1 : symp (quotOp c rep elt P) (quotOp c rep elt P') =
      ∑ q ∈ P.support, sym1 ((c (elt q)).symm (P q)) (quotOp c rep elt P' (rep q)) := by
    have : quotOp c rep elt P = ∑ q ∈ P.support, single (rep q) ((c (elt q)).symm (P q)) := rfl
    rw [this, symp_sum_left]
    simp only [symp_single_left]
  rw [step1]
  have step2 : ∀ q ∈ P.support,
      sym1 ((c (elt q)).symm (P q)) (quotOp c rep elt P' (rep q)) =
        ∑ h ∈ Hs, sym1 (P q) (actR act c h P' q) := by
    intro q hq
    rw [← sym1_map (c (elt q)), LinearEquiv.apply_symm_apply, key q hq, sym1_sum_right]
  rw [Finset.sum_congr rfl step2, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro h _
  have := htr h
  unfold symp at this
  exact this
