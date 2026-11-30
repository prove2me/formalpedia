-- Prove2me | Definitions.hex_c9.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhQuot
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_MhQuot
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T10:18:20.773359+00:00
-- url     : https://prove2.me/theorems/c9901abe-e477-5029-87e5-4f72a10bc905
-- title:
--   Mh Quot
-- statement:
--   Definitions and structural lemmas for Mh Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MhQuot.lean

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_7b.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhBase
import Definitions.hex_02.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorBtOrderStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
namespace PositivityTheory.HtPt.Mh
end PositivityTheory.HtPt.Mh


