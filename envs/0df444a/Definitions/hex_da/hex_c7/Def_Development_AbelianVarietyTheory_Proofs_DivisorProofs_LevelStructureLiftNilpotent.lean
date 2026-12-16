-- Prove2me | Definitions.hex_da.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureLiftNilpotent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureLiftNilpotent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:27:13.330481+00:00
-- url     : https://prove2.me/theorems/dac7d8ae-7c04-5323-abac-cb611dfd1314
-- title:
--   Level Structure Lift Nilpotent
-- statement:
--   Definitions and structural lemmas for Level Structure Lift Nilpotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelStructureLiftNilpotent.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_4b.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_FiniteLocalLifts_SmLift
import Definitions.hex_10.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTorsionPointNilpotentStatement
import Definitions.hex_67.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureDescendsStatement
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RealMult.LevelLift
end GlobalTheory.RealMult.LevelLift


