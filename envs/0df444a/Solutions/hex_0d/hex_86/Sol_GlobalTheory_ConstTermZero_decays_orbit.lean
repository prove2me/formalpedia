-- Prove2me | solution 1 for GlobalTheory.ConstTermZero.decays_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:21:11.313134+00:00
-- url     : https://prove2.me/submissions/189899d6-3cb6-4ceb-8fa4-e816d22136e5

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_5c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCutoffFibreIntegralOneSubgroupStatement
import Definitions.hex_1c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorDifferentiableStatement
import Definitions.hex_8e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneParameterConjugationBoundStatement
import Definitions.hex_96.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusModulusUnipotentRadicalUnitaryGroupStatement
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBoundStatement
import Definitions.hex_19.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeffEqZeroOfLipschitzUnitaryFlowDecayStatement
import Definitions.hex_cc.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroupStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DecayOfMemSpan
import Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanDecay
import Definitions.hex_69.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepFormalDegreeBound
import Theorems.hex_2d.hex_fb.Thm_GlobalTheory_ConstTermZero_decays_span_left
import Theorems.hex_38.hex_80.Thm_GlobalTheory_ConstTermZero_decays_span_right
import Theorems.hex_58.hex_26.Thm_GlobalTheory_ConstTermZero_decays_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ConstTermZero
variable {G : Type} [Group G] [TopologicalSpace G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.ConstTermZero
theorem _root_.solution {ρ : G → (H →L[ℂ] H)} (hρ : IsURep ρ) {D : G → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ g g', D (g * g') ≤ D g + D g') {w : H} (h : Decays ρ D c w w) :
    ∀ v ∈ Submodule.span ℂ (Set.range fun g => ρ g w), ∀ u ∈ Submodule.span ℂ (Set.range fun g => ρ g w),
      Decays ρ D c v u := by
  intro v hv u hu
  refine decays_span_left ?_ v hv
  rintro _ ⟨x, rfl⟩
  refine decays_span_right ?_ u hu
  rintro _ ⟨y, rfl⟩
  exact decays_translate hρ hc hD h x y
end GlobalTheory.ConstTermZero
