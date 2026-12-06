-- Prove2me | Definitions.hex_90.hex_f4.Def_Development_AutomorphicArithmetic_DivisorFrames_AbelianQuotientInheritsAction
-- name    : Development_AutomorphicArithmetic_DivisorFrames_AbelianQuotientInheritsAction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:22.71814+00:00
-- url     : https://prove2.me/theorems/90f455cd-d2b7-5cfd-8d08-957d557f5806
-- title:
--   Abelian Quotient Inherits Action
-- statement:
--   Definitions and structural lemmas for Abelian Quotient Inherits Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AbelianQuotientInheritsAction.lean

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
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


