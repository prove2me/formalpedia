-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.berg_le_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:51:02.313364+00:00
-- url     : https://prove2.me/submissions/4f5857d7-e44d-4afc-bf6e-7ee217e777a4

import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_01.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AParamSt
import Definitions.hex_fc.hex_44.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_MorseGenSt
import Definitions.hex_b2.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionBasisLocalUniformBound
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SupLeL2NormSections
import Theorems.hex_8d.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_cone_metric_weight_nonneg
import Theorems.hex_40.hex_29.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_exists_finite_param_cover
import Theorems.hex_83.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_integrable_secFun
import Theorems.hex_9e.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isDegreeZero_weightedCombination
import Theorems.hex_56.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isGood_interp
import Theorems.hex_60.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_posDef_bGram_secFun
import Theorems.hex_0c.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_sectionNormSq_nonneg
import Theorems.hex_a7.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_section_basis_local_uniform_bound
import Theorems.hex_35.hex_e7.Thm_ReciprocityTheory_GeometryOfNumbersTheory_berg_le_of_forall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Asymptotics
open scoped ComplexOrder
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {x : Ix κ → Ω} {m₀ m₁ : ConeMetric ℂ (Ix κ)} {μ : Measure (Ix κ → ℂ)}
    (hg₀ : IsGood D x m₀ μ) (hg₁ : IsGood D x m₁ μ) :
    ∃ C : ℝ, ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), 1 ≤ n → IsSecBasis x n b →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ pts (coordIdeal ℤ x),
        bergmanDensity μ (fun k => secFun (b k)) (wgt (interp m₀ m₁ t) n) z ≤ C * (n : ℝ) ^ D := by
  classical
  obtain ⟨N, U, C, γ, hγ, hC, hcov⟩ := exists_finite_param_cover hg₀
  choose M hM0 hM using fun a => section_basis_local_uniform_bound hg₀ hg₁ (hγ a) (hC a).1 (hC a).2
  refine ⟨∑ a, M a, ?_⟩
  intro n r b hn hb t ht z hz
  have hgt := isGood_interp hg₀ hg₁ ht
  obtain ⟨a, y₀, hy₀, e, he, rfl⟩ := hcov z hz
  have hMa : M a ≤ ∑ a, M a := Finset.single_le_sum (fun a _ => hM0 a) (Finset.mem_univ a)
  have hS0 : 0 ≤ ∑ a, M a := Finset.sum_nonneg fun a _ => hM0 a
  refine berg_le_of_forall μ _ _ (fun z => cone_metric_weight_nonneg _ _ z) (fun i j => integrable_secFun hgt hb i j)
    (posDef_bGram_secFun hgt hb) _ _ (mul_nonneg hS0 (pow_nonneg (Nat.cast_nonneg _) _)) fun c => ?_
  have hdeg := isDegreeZero_weightedCombination (interp m₀ m₁ t) hb.1 c e (γ a y₀) he
  simp only at hdeg ⊢
  rw [hdeg]
  calc _ ≤ M a * (n : ℝ) ^ D * bNormSq μ (fun k => secFun (b k)) (wgt (interp m₀ m₁ t) n) c :=
        hM a n r b hn hb t ht y₀ hy₀ c
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMa (pow_nonneg (Nat.cast_nonneg _) _)) (sectionNormSq_nonneg _ _ _ _)
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
