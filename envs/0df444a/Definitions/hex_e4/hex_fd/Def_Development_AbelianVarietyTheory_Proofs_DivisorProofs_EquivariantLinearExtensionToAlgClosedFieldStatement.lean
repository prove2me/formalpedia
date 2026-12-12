-- Prove2me | Definitions.hex_e4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantLinearExtensionToAlgClosedFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantLinearExtensionToAlgClosedFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:23:07.282488+00:00
-- url     : https://prove2.me/theorems/e4fd52a5-8c1e-5b2d-913b-d34135a09083
-- title:
--   Equivariant Linear Extension To Alg Closed Field Statement
-- statement:
--   Definitions and structural lemmas for Equivariant Linear Extension To Alg Closed Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantLinearExtensionToAlgClosedFieldStatement.lean

import Mathlib
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantLinearExtensionToAlgClosedField
import Definitions.hex_d6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionSecPull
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
open GlobalTheory.Mum GlobalTheory.Mum.UpExt GlobalTheory.FieldBaseChange ReciprocityTheory.ChartRestriction.G.DVR


