-- Prove2me | Definitions.hex_ee.hex_a7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaCoord
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_RaCoord
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:38:13.32103+00:00
-- url     : https://prove2.me/theorems/eea73628-813c-4a55-8a4c-947bc3a4033e
-- title:
--   Ra Coord
-- statement:
--   Definitions and structural lemmas for Ra Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaCoord.lean

import Definitions.hex_56.hex_b6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaCpaf
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_51.hex_8b.Def_ReciprocityTheory_DualLattices_SumValCoord
import Definitions.hex_90.hex_25.Def_ReciprocityTheory_DualLattices_ProdDvdOfIso
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
namespace PositivityTheory.HtPt.Ra
section Count
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
end Count
end PositivityTheory.HtPt.Ra


