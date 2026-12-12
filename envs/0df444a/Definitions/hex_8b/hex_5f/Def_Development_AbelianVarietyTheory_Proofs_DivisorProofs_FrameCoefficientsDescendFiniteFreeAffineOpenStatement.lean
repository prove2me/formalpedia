-- Prove2me | Definitions.hex_8b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoefficientsDescendFiniteFreeAffineOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoefficientsDescendFiniteFreeAffineOpenStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:08:59.731139+00:00
-- url     : https://prove2.me/theorems/8b5fc257-162a-5d6a-b2f3-5e02a881b216
-- title:
--   Frame Coefficients Descend Finite Free Affine Open Statement
-- statement:
--   Definitions and structural lemmas for Frame Coefficients Descend Finite Free Affine Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameCoefficientsDescendFiniteFreeAffineOpenStatement.lean

import Mathlib
import Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoefficientsDescendFiniteFreeAffineOpen
import Mathlib
import Definitions.hex_2c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedAlong
import Definitions.hex_bc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarriedOver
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


