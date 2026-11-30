-- Prove2me | solution 1 for LeastSquares.Z_le_sigma_mul_localComplexity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:34:29.473189+00:00
-- url     : https://prove2.me/submissions/21dbbf08-c15d-480b-b05e-438fd7a1440e

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (hn : 0 < n) (σ : ℝ) (H : Set (X → ℝ)) (u : ℝ)
    (x : Fin n → X) (w : Fin n → ℝ) (hσ : 0 < σ) :
    Z_supremum n σ H u x w ≤ σ * (⨆ g ∈ localizedBall H u x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|) := by
  unfold Z_supremum
  -- The sphere is a subset of the ball
  have h_subset : empiricalSphere n H u x ⊆ localizedBall H u x := by
    intro g hg
    constructor
    · exact hg.1
    · rw [hg.2]
  -- sup over subset ≤ sup over superset
  have h1 : ⨆ g ∈ empiricalSphere n H u x, |σ / n * ∑ i, w i * g (x i)| ≤
      ⨆ g ∈ localizedBall H u x, |σ / n * ∑ i, w i * g (x i)| := by
    -- Sphere ⊆ Ball, so sup over sphere ≤ sup over ball
    -- Since sphere ⊆ ball, {f g | g ∈ sphere} ⊆ {f g | g ∈ ball}
    -- So sSup of former ≤ sSup of latter
    let f := fun g : X → ℝ => |σ / n * ∑ i, w i * g (x i)|
    -- biSup S f = sSup (Set.range (fun g : S => f g))
    -- Use the subtype approach
    have h_sphere_le : ∀ g : X → ℝ, g ∈ empiricalSphere n H u x →
        f g ≤ ⨆ h ∈ localizedBall H u x, f h := by
      intro g hg
      have hg_ball := h_subset hg
      -- u ≥ 0 since empiricalNorm = √(...) ≥ 0 and empiricalNorm n (g ∘ x) = u
      have hu_nonneg : 0 ≤ u := by
        have h_eq := hg.2  -- empiricalNorm n (fun i => g (x i)) = u
        rw [← h_eq]
        exact empiricalNorm_nonneg n (fun i => g (x i))
      -- f g ≤ sup over ball
      apply le_csSup
      · -- BddAbove for ball - use Cauchy-Schwarz bound
        -- |σ/n * ∑ w_i g(x_i)| ≤ |σ|/n * ‖w‖ * ‖g∘x‖ ≤ σ * u * ‖w‖ / √n
        let bound := |σ| * u * Real.sqrt (∑ i, (w i)^2) / Real.sqrt n + 1
        use bound
        intro y hy
        simp only [Set.mem_range] at hy
        obtain ⟨h, rfl⟩ := hy
        by_cases hh : h ∈ localizedBall H u x
        · simp only [ciSup_pos hh]
          -- |σ/n * ∑ w_i h(x_i)| ≤ bound
          have h_cs : |∑ i, w i * h (x i)| ≤ Real.sqrt (∑ i, (w i)^2) * Real.sqrt (∑ i, (h (x i))^2) := by
            rw [abs_le]
            constructor
            · have h' := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -w i) (fun i => h (x i))
              simp_rw [neg_mul, Finset.sum_neg_distrib, neg_sq] at h'
              linarith
            · exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ w (fun i => h (x i))
          have h_norm : Real.sqrt (∑ i, (h (x i))^2) ≤ Real.sqrt n * u := by
            have hh_norm := hh.2
            rw [empiricalNorm] at hh_norm
            -- From √((n⁻¹) * ∑ h(x)²) ≤ u, we get ∑ h(x)² ≤ n * u²
            have h_sum_nonneg : 0 ≤ ∑ i, (h (x i))^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
            have h_sqrt_nonneg : 0 ≤ Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (h (x i))^2) := Real.sqrt_nonneg _
            have h_u_nonneg : 0 ≤ u := le_trans h_sqrt_nonneg hh_norm
            have h_sum : ∑ i, (h (x i))^2 ≤ n * u^2 := by
              have h_sq := sq_le_sq' (by linarith) hh_norm
              rw [sq_sqrt (by positivity : 0 ≤ (n : ℝ)⁻¹ * ∑ i, (h (x i))^2)] at h_sq
              have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
              calc ∑ i, (h (x i))^2 = n * ((n : ℝ)⁻¹ * ∑ i, (h (x i))^2) := by field_simp
                _ ≤ n * u^2 := by nlinarith [sq_nonneg u]
            calc Real.sqrt (∑ i, (h (x i))^2) ≤ Real.sqrt (n * u^2) := Real.sqrt_le_sqrt h_sum
              _ = Real.sqrt n * |u| := Real.sqrt_mul (Nat.cast_nonneg n) (u^2) ▸ Real.sqrt_sq_eq_abs u ▸ rfl
              _ = Real.sqrt n * u := by rw [abs_of_nonneg h_u_nonneg]
          calc |σ / n * ∑ i, w i * h (x i)| = |σ| / n * |∑ i, w i * h (x i)| := by
                rw [abs_mul, abs_div]
                congr 2
                exact abs_of_nonneg (Nat.cast_nonneg n)
            _ ≤ |σ| / n * (Real.sqrt (∑ i, (w i)^2) * Real.sqrt (∑ i, (h (x i))^2)) := by
                apply mul_le_mul_of_nonneg_left h_cs; positivity
            _ ≤ |σ| / n * (Real.sqrt (∑ i, (w i)^2) * (Real.sqrt n * u)) := by
                apply mul_le_mul_of_nonneg_left; apply mul_le_mul_of_nonneg_left h_norm; positivity; positivity
            _ = |σ| * u * Real.sqrt (∑ i, (w i)^2) / Real.sqrt n := by
                field_simp
                rw [Real.sq_sqrt (Nat.cast_nonneg n)]
                ring
            _ ≤ bound := le_add_of_nonneg_right (by linarith)
        · -- When h ∉ ball, the inner iSup is sSup ∅ = 0 in ℝ
          have h_iSup_eq : (⨆ _ : h ∈ localizedBall H u x, |σ / n * ∑ i, w i * h (x i)|) = 0 := by
            have h_range_empty : Set.range (fun _ : h ∈ localizedBall H u x => |σ / n * ∑ i, w i * h (x i)|) = ∅ := by
              ext y
              simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
              intro ⟨hmem, _⟩
              exact hh hmem
            simp only [iSup, h_range_empty, Real.sSup_empty]
          rw [h_iSup_eq]
          calc (0 : ℝ) ≤ |σ| * u * Real.sqrt (∑ i, (w i)^2) / Real.sqrt n := by positivity
            _ ≤ bound := le_add_of_nonneg_right (by linarith)
      · simp only [Set.mem_range]
        refine ⟨g, ?_⟩
        simp only [ciSup_pos hg_ball]
    -- Now use csSup_le
    apply csSup_le
    · -- Range nonempty: the range of (fun g => ⨆ _ : g ∈ sphere, f g) is always nonempty
      -- since for any g, we get some value (either f g or sSup ∅ = 0)
      use 0
      simp only [Set.mem_range]
      -- Need: ∃ g, ⨆ _ : g ∈ sphere, f g = 0
      -- This is true when g ∉ sphere (then inner iSup = sSup ∅ = 0)
      by_cases hne : (empiricalSphere n H u x).Nonempty
      · obtain ⟨g₀, hg₀⟩ := hne
        use fun _ => 0  -- the zero function
        have h0_not_in_sphere : (fun _ => (0 : ℝ)) ∉ empiricalSphere n H u x ∨
                                 (fun _ => (0 : ℝ)) ∈ empiricalSphere n H u x := by tauto
        rcases h0_not_in_sphere with h0_out | h0_in
        · -- 0 ∉ sphere, so inner iSup = sSup ∅ = 0
          have h_range_empty : Set.range (fun _ : (fun _ => (0 : ℝ)) ∈ empiricalSphere n H u x =>
              |σ / n * ∑ i, w i * (fun _ => (0 : ℝ)) (x i)|) = ∅ := by
            ext y
            simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
            intro ⟨hmem, _⟩
            exact h0_out hmem
          simp only [iSup, h_range_empty, Real.sSup_empty]
        · -- 0 ∈ sphere, so inner iSup = f 0 = |σ/n * 0| = 0
          have h0_val : (⨆ _ : (fun _ => (0 : ℝ)) ∈ empiricalSphere n H u x,
              |σ / n * ∑ i, w i * (fun _ => (0 : ℝ)) (x i)|) = 0 := by
            rw [ciSup_pos h0_in]
            simp
          exact h0_val
      · -- Sphere is empty, use any function
        simp only [Set.not_nonempty_iff_eq_empty] at hne
        use fun _ => 0
        have h_range_empty : Set.range (fun _ : (fun _ => (0 : ℝ)) ∈ empiricalSphere n H u x =>
            |σ / n * ∑ i, w i * (fun _ => (0 : ℝ)) (x i)|) = ∅ := by
          ext y
          simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
          intro ⟨hmem, _⟩
          rw [hne] at hmem
          exact hmem
        simp only [iSup, h_range_empty, Real.sSup_empty]
    · intro y hy
      simp only [Set.mem_range] at hy
      obtain ⟨g, rfl⟩ := hy
      -- Need: ⨆ _ : g ∈ sphere, f g ≤ ⨆ h ∈ ball, f h
      by_cases hg : g ∈ empiricalSphere n H u x
      · -- g ∈ sphere: ⨆ _ : g ∈ sphere, f g = f g ≤ sup over ball
        rw [ciSup_pos hg]
        exact h_sphere_le g hg
      · -- g ∉ sphere: ⨆ _ : g ∈ sphere, f g = sSup ∅ = 0 ≤ anything nonneg
        have h_inner_zero : (⨆ _ : g ∈ empiricalSphere n H u x, f g) = 0 := by
          have h_range_empty : Set.range (fun _ : g ∈ empiricalSphere n H u x => f g) = ∅ := by
            ext y
            simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
            intro ⟨hmem, _⟩
            exact hg hmem
          simp only [iSup, h_range_empty, Real.sSup_empty]
        rw [h_inner_zero]
        -- 0 ≤ ⨆ h ∈ ball, f h
        apply Real.sSup_nonneg
        intro y hy
        simp only [Set.mem_range] at hy
        obtain ⟨h, rfl⟩ := hy
        by_cases hh_ball : h ∈ localizedBall H u x
        · simp only [ciSup_pos hh_ball]
          exact abs_nonneg _
        · have h_inner_zero' : (⨆ _ : h ∈ localizedBall H u x, f h) = 0 := by
            have h_range_empty' : Set.range (fun _ : h ∈ localizedBall H u x => f h) = ∅ := by
              ext y
              simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
              intro ⟨hmem, _⟩
              exact hh_ball hmem
            simp only [iSup, h_range_empty', Real.sSup_empty]
          rw [h_inner_zero']
  -- Now factor out σ
  have h2 : ⨆ g ∈ localizedBall H u x, |σ / n * ∑ i, w i * g (x i)| =
      σ * ⨆ g ∈ localizedBall H u x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := by
    have h_factor : ∀ g : X → ℝ, |σ / n * ∑ i, w i * g (x i)| = σ * |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := by
      intro g
      rw [div_eq_mul_inv, mul_assoc, abs_mul, abs_of_pos hσ]
    conv_lhs =>
      arg 1
      ext g
      arg 1
      ext _
      rw [h_factor g]
    simp only [Real.mul_iSup_of_nonneg (le_of_lt hσ)]
  linarith [h1, le_of_eq h2.symm]
end LeastSquares
