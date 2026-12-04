-- Prove2me | Definitions.hex_25.hex_13.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_PfPull
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_PfPull
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T05:17:19.682494+00:00
-- url     : https://prove2.me/theorems/25134e34-6aad-5774-bc85-5b9d4922c8be
-- title:
--   Pf Pull
-- statement:
--   Definitions and structural lemmas for Pf Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CechDifferentialPullback/PfPull.lean

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_41.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverSystemCechPullNaturalStatement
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
namespace CrystallineSemistableComparison.Om.Cech
open GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull
end CrystallineSemistableComparison.Om.Cech


