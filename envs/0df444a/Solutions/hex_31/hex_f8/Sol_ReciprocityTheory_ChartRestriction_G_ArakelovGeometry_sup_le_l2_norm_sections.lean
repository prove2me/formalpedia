-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.sup_le_l2_norm_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:42:11.168909+00:00
-- url     : https://prove2.me/submissions/d5522e8f-8ea4-449d-b8a9-745f3774a10e

import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_01.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AParamSt
import Definitions.hex_fc.hex_44.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_MorseGenSt
import Definitions.hex_b2.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionBasisLocalUniformBound
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SupLeL2NormSections
import Theorems.hex_35.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_berg_le_uniform
import Theorems.hex_8d.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_cone_metric_weight_nonneg
import Theorems.hex_83.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_integrable_secFun
import Theorems.hex_60.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_posDef_bGram_secFun
import Theorems.hex_0c.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_sectionNormSq_nonneg
import Theorems.hex_06.hex_2c.Thm_ReciprocityTheory_GeometryOfNumbersTheory_sq_le_berg_mul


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
theorem _root_.solution {x : Ix κ → Ω} {m : ConeMetric ℂ (Ix κ)} {μ : Measure (Ix κ → ℂ)}
    (hg : IsGood D x m μ) :
    ∃ C : ℝ, ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), 1 ≤ n → IsSecBasis x n b →
      ∀ (c : Fin r → ℂ), ∀ z ∈ pts (coordIdeal ℤ x),
        ‖∑ k, c k * secFun (b k) z‖ ^ 2 * wgt m n z ≤
          C * (n : ℝ) ^ D * bNormSq μ (fun k => secFun (b k)) (wgt m n) c := by
  obtain ⟨C, hC⟩ := berg_le_uniform hg hg
  refine ⟨C, fun n r b hn hb c z hz => ?_⟩
  have hw : wgt (interp m m 0) n = wgt m n := by
    funext z; simp [wgt, interp]
  have h := hC n r b hn hb 0 ⟨le_rfl, zero_le_one⟩ z hz
  rw [hw] at h
  calc _ ≤ bergmanDensity μ (fun k => secFun (b k)) (wgt m n) z * bNormSq μ (fun k => secFun (b k)) (wgt m n) c :=
        sq_le_berg_mul μ _ _ (fun z => cone_metric_weight_nonneg _ _ z) (fun i j => integrable_secFun hg hb i j)
          (posDef_bGram_secFun hg hb) c z
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sectionNormSq_nonneg _ _ _ _)
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
