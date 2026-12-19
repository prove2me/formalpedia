-- Prove2me | solution 1 for FiniteEnergyPlane.exists_norm_comp_le_of_comp_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T20:36:08.992778+00:00
-- url     : https://prove2.me/submissions/26f55c42-664c-4099-b909-ab9045934b93

import Mathlib



namespace FiniteEnergyPlane

open Set Metric Filter Topology
open scoped ContDiff

theorem exists_norm_comp_le_of_comp_eq_zero_aux {X E G : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Ψ : E → G) (O : Set E) (hO : IsOpen O) (hΨ : ContDiffOn ℝ 2 Ψ O)
    (K : Set E) (hK : IsCompact K) (hKO : K ⊆ O)
    (U : Set X) (hU : IsOpen U) (f f₀ : X → E)
    (hf : DifferentiableOn ℝ f U) (hf₀ : DifferentiableOn ℝ f₀ U)
    (hf₀K : ∀ p ∈ U, f₀ p ∈ K) (hzero : ∀ p ∈ U, Ψ (f₀ p) = 0)
    (M : ℝ) (hM : ∀ p ∈ U, ‖fderiv ℝ f₀ p‖ ≤ M)
    (ε : X → ℝ) (h0 : ∀ p ∈ U, ‖f p - f₀ p‖ ≤ ε p)
    (h1 : ∀ p ∈ U, ‖fderiv ℝ f p - fderiv ℝ f₀ p‖ ≤ ε p) :
    ∃ η > 0, ∃ C : ℝ, ∀ p ∈ U, ε p < η →
      ‖Ψ (f p)‖ ≤ C * ε p ∧ ‖fderiv ℝ (fun q => Ψ (f q)) p‖ ≤ C * ε p := by
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKO
  have hK' : IsCompact (cthickening δ K) := hK.cthickening
  have hDΨ : ContDiffOn ℝ 1 (fderiv ℝ Ψ) O := hΨ.fderiv_of_isOpen hO (by norm_num)
  have hΨd : ∀ x ∈ O, DifferentiableAt ℝ Ψ x := fun x hx =>
    (hΨ.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hx)
  have hDΨd : ∀ x ∈ O, DifferentiableAt ℝ (fderiv ℝ Ψ) x := fun x hx =>
    (hDΨ.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hx)
  obtain ⟨B₁, hB₁⟩ := hK'.exists_bound_of_continuousOn
    ((hΨ.continuousOn_fderiv_of_isOpen hO (by norm_num)).mono hδO)
  obtain ⟨B₂, hB₂⟩ := hK'.exists_bound_of_continuousOn
    ((hDΨ.continuousOn_fderiv_of_isOpen hO (by norm_num)).mono hδO)
  set C₁ := max B₁ 0
  set C₂ := max B₂ 0
  refine ⟨δ, hδ, C₁ + C₂ * (max M 0 + δ), fun p hp hεp => ?_⟩
  have hball : ball (f₀ p) δ ⊆ cthickening δ K :=
    (ball_subset_thickening (hf₀K p hp) δ).trans (thickening_subset_cthickening _ _)
  have hεnn : 0 ≤ ε p := (norm_nonneg _).trans (h0 p hp)
  have hfmem : f p ∈ ball (f₀ p) δ := by
    rw [mem_ball, dist_eq_norm]; exact lt_of_le_of_lt (h0 p hp) hεp
  have hc : f₀ p ∈ ball (f₀ p) δ := mem_ball_self hδ
  -- value
  have hval : ‖Ψ (f p) - Ψ (f₀ p)‖ ≤ C₁ * ‖f p - f₀ p‖ :=
    (convex_ball (f₀ p) δ).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => hΨd x (hδO (hball hx)))
      (fun x hx => (hB₁ x (hball hx)).trans (le_max_left _ _)) hc hfmem
  have hDval : ‖fderiv ℝ Ψ (f p) - fderiv ℝ Ψ (f₀ p)‖ ≤ C₂ * ‖f p - f₀ p‖ :=
    (convex_ball (f₀ p) δ).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => hDΨd x (hδO (hball hx)))
      (fun x hx => (hB₂ x (hball hx)).trans (le_max_left _ _)) hc hfmem
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have hfO : f p ∈ O := hδO (hball hfmem)
  have hf₀O : f₀ p ∈ O := hKO (hf₀K p hp)
  have hfp : DifferentiableAt ℝ f p := (hf p hp).differentiableAt (hU.mem_nhds hp)
  have hf₀p : DifferentiableAt ℝ f₀ p := (hf₀ p hp).differentiableAt (hU.mem_nhds hp)
  constructor
  · rw [hzero p hp, sub_zero] at hval
    calc ‖Ψ (f p)‖ ≤ C₁ * ‖f p - f₀ p‖ := hval
      _ ≤ C₁ * ε p := mul_le_mul_of_nonneg_left (h0 p hp) hC₁
      _ ≤ (C₁ + C₂ * (max M 0 + δ)) * ε p := by
          apply mul_le_mul_of_nonneg_right _ hεnn
          have : 0 ≤ C₂ * (max M 0 + δ) :=
            mul_nonneg hC₂ (add_nonneg (le_max_right _ _) hδ.le)
          linarith
  · have hcomp : fderiv ℝ (fun q => Ψ (f q)) p = (fderiv ℝ Ψ (f p)).comp (fderiv ℝ f p) :=
      ((hΨd _ hfO).hasFDerivAt.comp p hfp.hasFDerivAt).fderiv
    have hcomp₀ : (fderiv ℝ Ψ (f₀ p)).comp (fderiv ℝ f₀ p) = 0 := by
      have h := ((hΨd _ hf₀O).hasFDerivAt.comp p hf₀p.hasFDerivAt).fderiv
      have hev : (fun q => Ψ (f₀ q)) =ᶠ[𝓝 p] fun _ => (0 : G) :=
        Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => hzero q hq
      have : fderiv ℝ (fun q => Ψ (f₀ q)) p = 0 := by
        rw [hev.fderiv_eq]; exact fderiv_const_apply _
      rw [← h]; exact this
    have hsplit : (fderiv ℝ Ψ (f p)).comp (fderiv ℝ f p) =
        (fderiv ℝ Ψ (f p) - fderiv ℝ Ψ (f₀ p)).comp (fderiv ℝ f p) +
          (fderiv ℝ Ψ (f₀ p)).comp (fderiv ℝ f p - fderiv ℝ f₀ p) := by
      rw [ContinuousLinearMap.comp_sub, hcomp₀, sub_zero, ContinuousLinearMap.sub_comp]
      abel
    have hDf : ‖fderiv ℝ f p‖ ≤ max M 0 + δ := by
      have := norm_le_insert' (fderiv ℝ f p) (fderiv ℝ f₀ p)
      have h2 : ‖fderiv ℝ f p‖ ≤ ‖fderiv ℝ f₀ p‖ + ‖fderiv ℝ f p - fderiv ℝ f₀ p‖ := by
        have := norm_sub_norm_le (fderiv ℝ f p) (fderiv ℝ f₀ p); linarith
      linarith [hM p hp, le_max_left M 0, h1 p hp]
    have hB₁f₀ : ‖fderiv ℝ Ψ (f₀ p)‖ ≤ C₁ :=
      (hB₁ _ (hball hc)).trans (le_max_left _ _)
    rw [hcomp, hsplit]
    calc ‖(fderiv ℝ Ψ (f p) - fderiv ℝ Ψ (f₀ p)).comp (fderiv ℝ f p) +
          (fderiv ℝ Ψ (f₀ p)).comp (fderiv ℝ f p - fderiv ℝ f₀ p)‖
        ≤ ‖fderiv ℝ Ψ (f p) - fderiv ℝ Ψ (f₀ p)‖ * ‖fderiv ℝ f p‖ +
          ‖fderiv ℝ Ψ (f₀ p)‖ * ‖fderiv ℝ f p - fderiv ℝ f₀ p‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ (C₂ * ε p) * (max M 0 + δ) + C₁ * ε p := by
          apply add_le_add
          · exact mul_le_mul (hDval.trans (mul_le_mul_of_nonneg_left (h0 p hp) hC₂)) hDf
              (norm_nonneg _) (mul_nonneg hC₂ hεnn)
          · exact mul_le_mul hB₁f₀ (h1 p hp) (norm_nonneg _) hC₁
      _ = (C₁ + C₂ * (max M 0 + δ)) * ε p := by ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Set Metric Filter Topology
open scoped ContDiff

theorem solution {X E G : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Ψ : E → G) (O : Set E) (hO : IsOpen O) (hΨ : ContDiffOn ℝ 2 Ψ O)
    (K : Set E) (hK : IsCompact K) (hKO : K ⊆ O)
    (U : Set X) (hU : IsOpen U) (f f₀ : X → E)
    (hf : DifferentiableOn ℝ f U) (hf₀ : DifferentiableOn ℝ f₀ U)
    (hf₀K : ∀ p ∈ U, f₀ p ∈ K) (hzero : ∀ p ∈ U, Ψ (f₀ p) = 0)
    (M : ℝ) (hM : ∀ p ∈ U, ‖fderiv ℝ f₀ p‖ ≤ M)
    (ε : X → ℝ) (h0 : ∀ p ∈ U, ‖f p - f₀ p‖ ≤ ε p)
    (h1 : ∀ p ∈ U, ‖fderiv ℝ f p - fderiv ℝ f₀ p‖ ≤ ε p) :
    ∃ η > 0, ∃ C : ℝ, ∀ p ∈ U, ε p < η →
      ‖Ψ (f p)‖ ≤ C * ε p ∧ ‖fderiv ℝ (fun q => Ψ (f q)) p‖ ≤ C * ε p :=
  exists_norm_comp_le_of_comp_eq_zero_aux Ψ O hO hΨ K hK hKO U hU f f₀ hf hf₀ hf₀K hzero M hM ε h0 h1
