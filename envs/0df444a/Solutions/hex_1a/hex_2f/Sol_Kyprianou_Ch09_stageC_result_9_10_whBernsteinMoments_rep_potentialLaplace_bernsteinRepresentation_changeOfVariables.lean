-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T08:10:35.677493+00:00
-- url     : https://prove2.me/submissions/846fbd0d-1f3e-41e9-b5aa-fdadc6a6d04b

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
import Theorems.hex_95.hex_9d.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_cov
import Theorems.hex_c9.hex_cd.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key
import Theorems.hex_8b.hex_b5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_lim
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

theorem solution :
  ∀ f : ℝ → ℝ, ∀ γ : Measure ℝ,
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    γ (Set.Icc 0 1)ᶜ = 0 →
    (∀ k : ℕ, f (k + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
    ∃ σ : Measure ℝ, σ (Set.Iio 0) = 0 ∧
      ∀ x : ℝ, 0 < x → f x = ∫ t in Set.Ici (0 : ℝ), Real.exp (-x * t) ∂σ := by
  intro f γ hf hsupp hmom
  by_cases hcase : γ (Set.Icc 0 1) = ⊤
  · -- Junk corner: γ has infinite mass on [0,1]. Then every Bochner moment of γ is
    -- either junk or forced to zero by complete monotonicity; in fact f ≡ 0 on
    -- (0, ∞), and σ = 0 is a witness.
    have hnotint : ¬ IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) γ := by
      intro hint
      have hint' : Integrable (fun _ : ℝ => (1 : ℝ)) (γ.restrict (Set.Icc 0 1)) := hint
      have h := hint'.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_enorm] at h
      simp only [enorm_one, lintegral_one, Measure.restrict_apply_univ, hcase] at h
      exact lt_irrefl ⊤ h
    have hf1 : f 1 = 0 := by
      have h0 := hmom 0
      have hInt0 : (∫ u in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂γ) = 0 :=
        integral_undef hnotint
      simp only [Nat.cast_zero, zero_add, pow_zero, hInt0] at h0
      exact h0
    have hfpos : ∀ y : ℝ, 0 < y → 0 ≤ f y := by
      intro y hy
      have h := hf.2 0 y hy
      simpa using h
    have hderiv : ∀ y : ℝ, 0 < y → deriv f y ≤ 0 := by
      intro y hy
      have h := hf.2 1 y hy
      rw [iteratedDeriv_one] at h
      have h' : 0 ≤ - deriv f y := by simpa using h
      linarith
    have hanti : AntitoneOn f (Set.Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ)) hf.1.continuousOn ?_ ?_
      · rw [interior_Ioi]
        exact hf.1.differentiableOn (by simp)
      · intro y hy
        rw [interior_Ioi] at hy
        exact hderiv y hy
    have hfgt : ∀ y : ℝ, 1 < y → f y = 0 := by
      intro y hy
      have hle : f y ≤ f 1 :=
        hanti (show (1 : ℝ) ∈ Set.Ioi 0 by simp)
          (Set.mem_Ioi.mpr (zero_lt_one.trans hy)) (le_of_lt hy)
      rw [hf1] at hle
      exact le_antisymm hle (hfpos y (by linarith))
    have hfzero : ∀ x : ℝ, 0 < x → f x = 0 := by
      intro x hx
      have hx2 : (0 : ℝ) < x / 2 := by linarith
      have hlim :=
        Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_laplace_lim
          f hf (x / 2) (x / 2) hx2 hx2
      have hsum0 : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i *
            ((m - k).choose i : ℝ) * f (x / 2 + (k : ℝ) + (i : ℝ)))) *
            ((k : ℝ) / m) ^ (x / 2)) = 0 := by
        intro m
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk0 : k = 0
        · subst hk0
          simp [Real.zero_rpow (ne_of_gt hx2)]
        · have hd : (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i *
              ((m - k).choose i : ℝ) * f (x / 2 + (k : ℝ) + (i : ℝ))) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
              have h1k : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
              exact_mod_cast h1k
            have hi0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
            have harg : 1 < x / 2 + (k : ℝ) + (i : ℝ) := by linarith
            rw [hfgt _ harg]
            simp
          rw [hd]
          simp
      have hfun : (fun m : ℕ => ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i *
            ((m - k).choose i : ℝ) * f (x / 2 + (k : ℝ) + (i : ℝ)))) *
            ((k : ℝ) / m) ^ (x / 2)) = fun _ => (0 : ℝ) :=
        funext hsum0
      rw [hfun] at hlim
      have hxx : x / 2 + x / 2 = x := by ring
      rw [hxx] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    refine ⟨0, by simp, fun x hx => ?_⟩
    rw [hfzero x hx]
    simp
  · -- Finite case: γ is a finite measure; KEY extends the moment identity to all
    -- real x > 0, and B3-COV pushes it through u = e^{-t}.
    have hfin : IsFiniteMeasure γ := by
      refine ⟨?_⟩
      have hle : γ Set.univ ≤ γ (Set.Icc 0 1) := by
        have hunion : (Set.univ : Set ℝ) = Set.Icc 0 1 ∪ (Set.Icc 0 1)ᶜ :=
          (Set.union_compl_self _).symm
        calc γ Set.univ = γ (Set.Icc 0 1 ∪ (Set.Icc 0 1)ᶜ) := by rw [hunion]
          _ ≤ γ (Set.Icc 0 1) + γ (Set.Icc 0 1)ᶜ := measure_union_le _ _
          _ = γ (Set.Icc 0 1) := by rw [hsupp, add_zero]
      exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hcase)
    refine ⟨Measure.map (fun u => -Real.log u)
        ((γ.restrict (Set.Ioi 0)).withDensity (fun u => ENNReal.ofReal (u⁻¹))), ?_,
      fun x hx => ?_⟩
    · obtain ⟨hint2, -⟩ :=
        Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key
          f γ hf hsupp hfin hmom 2 (by norm_num)
      exact (Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_cov
        γ 2 hsupp (by norm_num) hint2).1
    · obtain ⟨hint, hval⟩ :=
        Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key
          f γ hf hsupp hfin hmom x hx
      exact hval.trans
        (Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_cov
          γ x hsupp hx hint).2.symm
