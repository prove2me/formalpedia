-- Prove2me | Definitions.hex_09.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullTorsionIsometryOfTateIsoQStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullTorsionIsometryOfTateIsoQStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T20:37:37.704238+00:00
-- url     : https://prove2.me/theorems/096786b3-4de7-5b86-ac53-357241592c78
-- title:
--   Exists Full Torsion Isometry Of Tate Iso QStatement
-- statement:
--   Definitions and structural lemmas for Exists Full Torsion Isometry Of Tate Iso QStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsFullTorsionIsometryOfTateIsoQStatement.lean

import Mathlib
import Definitions.hex_fd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullTorsionIsometryOfTateIsoQ
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel


