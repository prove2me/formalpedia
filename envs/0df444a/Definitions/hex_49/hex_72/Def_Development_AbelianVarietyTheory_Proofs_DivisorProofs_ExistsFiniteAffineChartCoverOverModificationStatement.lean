-- Prove2me | Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAffineChartCoverOverModificationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAffineChartCoverOverModificationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:13:05.256508+00:00
-- url     : https://prove2.me/theorems/4972b43f-0b8e-5c7d-abcd-5e19b6de03a6
-- title:
--   Exists Finite Affine Chart Cover Over Modification Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Affine Chart Cover Over Modification Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAffineChartCoverOverModificationStatement.lean

import Mathlib
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAffineChartCoverOverModification
import Definitions.hex_dd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtLIPreimageMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


