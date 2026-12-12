-- Prove2me | Definitions.hex_75.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedSymmetricOfSymmetricFieldExtensionPullStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedSymmetricOfSymmetricFieldExtensionPullStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:20:12.705619+00:00
-- url     : https://prove2.me/theorems/75194b25-5399-5853-b667-28be7effb101
-- title:
--   Rigidified Symmetric Of Symmetric Field Extension Pull Statement
-- statement:
--   Definitions and structural lemmas for Rigidified Symmetric Of Symmetric Field Extension Pull Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedSymmetricOfSymmetricFieldExtensionPullStatement.lean

import Mathlib
import Definitions.hex_69.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedSymmetricOfSymmetricFieldExtensionPull
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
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
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc


