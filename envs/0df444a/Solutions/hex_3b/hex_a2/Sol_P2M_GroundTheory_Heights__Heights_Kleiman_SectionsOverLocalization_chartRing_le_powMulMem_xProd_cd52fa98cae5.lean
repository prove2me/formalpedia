-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_powMulMem_xProd_cd52fa98cae5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:53:24.926511+00:00
-- url     : https://prove2.me/submissions/a2c552b9-5ad9-48d6-a91b-32fcdd8a77f6

import Mathlib
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_b8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen
import Theorems.hex_f8.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_homog_div_mem_chartRing_d02b559cd7cd
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_9e.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_eq_prod_pow_1a847da8784c
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (I : Kleiman.Chart x) {i : Fin (N + 1)} (hi : i ∈ I.1) :
    Kleiman.chartRing S x I ≤ powMulMem (ReciprocityTheory.ChartRestriction.G.Geo.chartRing S x i)
      (Kleiman.xProd I / x i ^ I.1.card) (xProd_div_pow_mem I i) := by
  rintro _ ⟨f, s, d, hs, hf, hsd, rfl⟩
  obtain ⟨r, d₁, d', s', hsd₁, hs', hdd, hss⟩ := exists_mul_eq_prod_pow hs
  have hs0 : aeval x s ≠ 0 := Kleiman.eval_ne_zero_of_mem_monos I hs
  have hd : d = d₁ := hsd.inj_right hsd₁ (fun h => hs0 (by rw [h, map_zero]))
  subst hd
  have hxi : x i ≠ 0 := (Kleiman.mem_support x).mp (I.2.2 hi)
  refine ⟨r, ?_⟩
  have h1 : aeval x s * aeval x s' = Kleiman.xProd I ^ r := by
    have := congrArg (aeval x) hss
    simpa [map_mul, map_pow, map_prod, Kleiman.xProd] using this
  have key : (Kleiman.xProd I / x i ^ I.1.card) ^ r * (aeval x f / aeval x s) =
      aeval x (f * s') / x i ^ (d + d') := by
    rw [hdd, map_mul, div_pow, ← h1, ← pow_mul, mul_comm I.1.card r]
    field_simp
  rw [key]
  exact homog_div_mem_chartRing x (hf.mul hs') i
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
