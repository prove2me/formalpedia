-- Prove2me | solution 1 for Gp91.GlobalTheory.DualStepBound.sum_mem_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:59:33.83349+00:00
-- url     : https://prove2.me/submissions/75fe0ef5-f6df-472d-b527-3a5b655a60f5

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_21.hex_a2.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DualTensorBesselMomentStatement
import Definitions.hex_d5.hex_88.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentEstimateStatement
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsCoordLeOfLOneNormLe
import Definitions.hex_14.hex_ae.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NumericalFamilyShapeGaps
import Definitions.hex_a7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LoweringBound
import Definitions.hex_c2.hex_ad.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_a8.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HaarEqSmul
import Definitions.hex_28.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FixesWedgeAndForm
import Definitions.hex_51.hex_4f.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsFRepDualStandardUnitaryRep
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_fc.hex_1d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupMomentGrowth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory Gp91.GlobalTheory.DualStepBound
namespace Gp91.GlobalTheory.DualStepBound
theorem _root_.solution {k r : ℕ} (R : Rep k r) {ι : Type} [Fintype ι] (x : ι → R.H) (hx : ∀ c, x c ∈ R.sm) :
    ∑ c, x c ∈ R.sm :=
  R.smSub.sum_mem (fun c _ => hx c)
end Gp91.GlobalTheory.DualStepBound
