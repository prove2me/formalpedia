-- Prove2me | solution 1 for GlobalTheory.IwConst.triple_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:18:49.245494+00:00
-- url     : https://prove2.me/submissions/8202d8d3-d936-45e8-874f-2014b7a630b2

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_2d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInterStatement
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebraIsotropicFlagSelfAdjointLeviStatement
import Definitions.hex_b5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadiStatement
import Definitions.hex_83.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeWholeGroupStatement
import Definitions.hex_9c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRiemannianHaarUnitaryJSubgroupOfAlgebraStatement
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_b7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeUnitaryMaximalCompactEqProdStatement
import Definitions.hex_d5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeMaximalCompactInterIsotropicFlagLeviStatement
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaLieAlgebrasRelativePositionStatement
import Definitions.hex_2b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaGaugeDefiniteAndUnitBodyVolumeStatement
import Definitions.hex_76.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagDimensionCountStatement
import Definitions.hex_18.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedIwasawaIntegralSmallBallAsymptoticsStatement
import Definitions.hex_a0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SlabMeasureSqueezeStatement
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaLintegralUnfoldCompactLeviStatement
import Definitions.hex_6d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightInvariantEqSmulLeftInvariantProbabilityStatement
import Definitions.hex_37.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusPropertiesStatement
import Definitions.hex_a9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoSmallBallDensityOfSqueezeStatement
import Definitions.hex_5e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaIntegrationFormulaConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.IwConst
open Filter Topology
namespace GlobalTheory.IwConst
theorem _root_.solution {G : Type} [MeasurableSpace G] {N M K : Set G} {μN μM μK : Measure G} (hN : μN Nᶜ = 0)
    (hM : μM Mᶜ = 0) (hK : μK Kᶜ = 0) (δ : G → ENNReal) {F F' : G → G → G → ENNReal}
    (h : ∀ u ∈ N, ∀ m ∈ M, ∀ k ∈ K, F u m k ≤ F' u m k) :
    ∫⁻ u, ∫⁻ m, δ m * ∫⁻ k, F u m k ∂μK ∂μM ∂μN ≤ ∫⁻ u, ∫⁻ m, δ m * ∫⁻ k, F' u m k ∂μK ∂μM ∂μN := by
  refine lintegral_mono_ae ?_
  filter_upwards [show N ∈ ae μN from mem_ae_iff.mpr hN] with u hu
  refine lintegral_mono_ae ?_
  filter_upwards [show M ∈ ae μM from mem_ae_iff.mpr hM] with m hm
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine lintegral_mono_ae ?_
  filter_upwards [show K ∈ ae μK from mem_ae_iff.mpr hK] with k hk
  exact h u hu m hm k hk
end GlobalTheory.IwConst
