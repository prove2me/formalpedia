-- Prove2me | Definitions.hex_b6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatFlagsOfAllSteps
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatFlagsOfAllSteps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:02:14.590466+00:00
-- url     : https://prove2.me/theorems/b648ebc0-9f18-5890-87dd-85fc74b06336
-- title:
--   Has Lat Flags Of All Steps
-- statement:
--   Definitions and structural lemmas for Has Lat Flags Of All Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasLatFlagsOfAllSteps.lean

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Definitions.hex_d9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMapUnique
import Definitions.hex_4c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepAt
import Definitions.hex_a3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepFrameFiberStatement
import Definitions.hex_10.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeFrameFiberRankStatement
import Definitions.hex_60.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeFrameFiberBasisStatement
import Definitions.hex_61.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeFrameFiberInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open GlobalTheory.LocM.MapComp
namespace GlobalTheory.LocM.LatCover
end GlobalTheory.LocM.LatCover


