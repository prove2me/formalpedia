-- Prove2me | Definitions.hex_05.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_PfPullC
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_PfPullC
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:10:53.030488+00:00
-- url     : https://prove2.me/theorems/05d2351e-12a4-599a-9dbc-48954a871fdf
-- title:
--   Pf Pull C
-- statement:
--   Definitions and structural lemmas for Pf Pull C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/PfPullC.lean

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_c4.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_LerayClean
import Definitions.hex_6c.hex_56.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_PfOmega
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
namespace CrystallineSemistableComparison.Om.Cech.CechFormPull
open CrystallineSemistableComparison.Om.Cech
open GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull
end CrystallineSemistableComparison.Om.Cech.CechFormPull


