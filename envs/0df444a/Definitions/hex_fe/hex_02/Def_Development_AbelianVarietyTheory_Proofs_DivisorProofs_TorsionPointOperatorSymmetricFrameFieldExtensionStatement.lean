-- Prove2me | Definitions.hex_fe.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOperatorSymmetricFrameFieldExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOperatorSymmetricFrameFieldExtensionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:47:17.390833+00:00
-- url     : https://prove2.me/theorems/fe023546-7f6e-594d-8647-f7b93d3f0d5b
-- title:
--   Torsion Point Operator Symmetric Frame Field Extension Statement
-- statement:
--   Definitions and structural lemmas for Torsion Point Operator Symmetric Frame Field Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointOperatorSymmetricFrameFieldExtensionStatement.lean

import Mathlib
import Definitions.hex_6e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOperatorSymmetricFrameFieldExtension
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamExt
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
open GlobalTheory.Mum GlobalTheory.Mum.Desc


