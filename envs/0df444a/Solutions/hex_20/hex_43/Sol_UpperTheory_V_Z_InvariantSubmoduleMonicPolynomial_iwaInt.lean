-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.iwaInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:58:57.378486+00:00
-- url     : https://prove2.me/submissions/5c77349c-7d97-4b5b-ba9e-142cf8f92f9b

import Definitions.hex_5b.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_UnipotentBlockPairs
import Definitions.hex_28.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_ParHaar
import Definitions.hex_e3.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_UnipBlocks
import Definitions.hex_46.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_BlkInvVal
import Definitions.hex_20.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_IwaInt
import Theorems.hex_29.hex_9f.Thm_GroundTheory_Automorphic_HaarSK_exists_lintegral_eq
import Theorems.hex_c7.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_6f.hex_c4.Thm_GroundTheory_Automorphic_Reduction_isMulRightInvariant_normOneGL
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_15.hex_8a.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_blkLaws
import Theorems.hex_a7.hex_07.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_iwa
import Theorems.hex_fb.hex_6d.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_parHaar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
theorem _root_.solution :
    ∀ {K : Type} [Field K] [NumberField K] (μ : Measure (G1 K (2 + 2))) [μ.IsHaarMeasure] (μ₂ : Measure (G1 K 2)) [μ₂.IsHaarMeasure] (κ : Measure (KG K (2 + 2))) [κ.IsHaarMeasure], ∃ c : ℝ, 0 < c ∧ ∀ Φ : G1 K (2 + 2) → ℝ≥0∞, Measurable Φ →
      ∫⁻ g, Φ g ∂μ = ENNReal.ofReal c * ∫⁻ m₁, ∫⁻ m₂, ∫⁻ t : ℝ, ∫⁻ k : KG K (2 + 2), ∫⁻ X,
        Φ (nn X * lv m₁ m₂ t * k) * ENNReal.ofReal (Real.exp (-4 * t)) ∂unipMeasure K (2 + 2) 2 ∂κ ∂volume ∂μ₂ ∂μ₂ := by
  intro K _ _ μ _ μ₂ _ κ _
  obtain ⟨S, ν, hS, hν, hmem, hΦ⟩ := UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.parHaar (K := K) μ₂
  have hK : IsCompact (KG K (2 + 2) : Set (G1 K (2 + 2))) :=
    ((UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.blkLaws (K := K)).2.2.2.2.2.2.2.2.2.2.2 (2 + 2)).1
  have : CompactSpace (KG K (2 + 2)) := isCompact_iff_compactSpace.mp hK
  have : μ.IsMulRightInvariant := isMulRightInvariant_normOneGL μ
  have hSK : Function.Surjective (HaarSK.mulMap S (KG K (2 + 2))) := by
    intro g
    obtain ⟨X, m₁, m₂, t, k, hk, rfl⟩ := UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.iwa (K := K) g
    exact ⟨(⟨_, (hmem _).2 ⟨X, m₁, m₂, t, rfl⟩⟩, ⟨k, hk⟩), rfl⟩
  obtain ⟨c, hc0, hc⟩ := HaarSK.exists_lintegral_eq μ hS hK hSK ν κ
  refine ⟨c, by exact_mod_cast pos_iff_ne_zero.mpr hc0, fun Φ hm => ?_⟩
  have hφ : Measurable fun g : G1 K (2 + 2) => ∫⁻ k : KG K (2 + 2), Φ (g * k) ∂κ :=
    (hm.comp (measurable_fst.mul (measurable_subtype_coe.comp measurable_snd))).lintegral_prod_right'
  rw [hc Φ hm, hΦ _ hφ, ENNReal.ofReal_coe_nnreal]
  congr 1
  refine lintegral_congr fun m₁ => lintegral_congr fun m₂ => lintegral_congr fun t => ?_
  have hn : Measurable fun X : UPos (2 + 2) 2 → 𝔸[K] => nn X * lv m₁ m₂ t :=
    ((continuous_unipOne (K := K) (n := 2 + 2) 2).mul continuous_const).measurable
  rw [← lintegral_lintegral_swap]
  · refine lintegral_congr fun X => ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  · exact ((hm.comp ((hn.comp measurable_fst).mul
      (measurable_subtype_coe.comp measurable_snd))).mul_const _).aemeasurable
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
