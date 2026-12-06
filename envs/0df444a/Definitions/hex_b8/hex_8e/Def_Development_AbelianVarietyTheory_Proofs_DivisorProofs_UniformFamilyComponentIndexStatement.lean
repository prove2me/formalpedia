-- Prove2me | Definitions.hex_b8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFamilyComponentIndexStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFamilyComponentIndexStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:05:19.612166+00:00
-- url     : https://prove2.me/theorems/b88e2480-c5db-5cd1-b986-73a673798149
-- title:
--   Uniform Family Component Index Statement
-- statement:
--   Definitions and structural lemmas for Uniform Family Component Index Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformFamilyComponentIndexStatement.lean

import Mathlib
import Definitions.hex_98.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFamilyComponentIndex
import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GeoLevel GlobalTheory.LevelCusp GlobalTheory.FrameUnif
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix


