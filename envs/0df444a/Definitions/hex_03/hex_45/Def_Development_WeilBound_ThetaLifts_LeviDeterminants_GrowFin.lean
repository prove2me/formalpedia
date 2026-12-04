-- Prove2me | Definitions.hex_03.hex_45.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFin
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFin
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:33:39.507251+00:00
-- url     : https://prove2.me/theorems/0345154e-b335-599d-b3c4-9d6ff6b1fc03
-- title:
--   Grow Fin
-- statement:
--   Definitions and structural lemmas for Grow Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowFin.lean

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKF0.Grow.Fi
open scoped Matrix NNReal ENNReal Classical Pointwise
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def Int' (a : Af F) : Prop := ∀ v, a v ∈ v.adicCompletionIntegers F
end PositivityTheory.ThKF0.Grow.Fi
namespace PositivityTheory.ThKF0.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
end PositivityTheory.ThKF0.Grow


