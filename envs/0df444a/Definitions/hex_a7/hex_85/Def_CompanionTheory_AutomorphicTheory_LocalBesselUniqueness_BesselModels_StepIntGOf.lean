-- Prove2me | Definitions.hex_a7.hex_85.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_StepIntGOf
-- name    : CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_StepIntGOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:52:34.848391+00:00
-- url     : https://prove2.me/theorems/a785f739-24ed-58cf-a88d-e4c9bef4610c
-- title:
--   Step Int GOf
-- statement:
--   Definitions and structural lemmas for Step Int GOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/StepIntGOf.lean

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_0f.hex_c4.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocDDQ
import Definitions.hex_39.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UMatInvMul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
namespace Formalism.L2.SG.RealObj.EnergyIntLoc
namespace BM
variable {k r : ℕ}
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
end BM
end Formalism.L2.SG.RealObj.EnergyIntLoc


