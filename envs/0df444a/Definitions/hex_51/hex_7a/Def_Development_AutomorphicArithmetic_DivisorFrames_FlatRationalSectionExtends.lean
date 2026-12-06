-- Prove2me | Definitions.hex_51.hex_7a.Def_Development_AutomorphicArithmetic_DivisorFrames_FlatRationalSectionExtends
-- name    : Development_AutomorphicArithmetic_DivisorFrames_FlatRationalSectionExtends
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:44.432688+00:00
-- url     : https://prove2.me/theorems/517aba38-1c6c-507d-bfa8-a2354fdc4632
-- title:
--   Flat Rational Section Extends
-- statement:
--   Definitions and structural lemmas for Flat Rational Section Extends, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FlatRationalSectionExtends.lean

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart


