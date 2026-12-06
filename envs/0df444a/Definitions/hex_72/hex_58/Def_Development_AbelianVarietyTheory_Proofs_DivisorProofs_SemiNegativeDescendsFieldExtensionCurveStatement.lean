-- Prove2me | Definitions.hex_72.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiNegativeDescendsFieldExtensionCurveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiNegativeDescendsFieldExtensionCurveStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:19:21.206958+00:00
-- url     : https://prove2.me/theorems/72580cec-c5b3-5cc2-9727-bb329766c4bf
-- title:
--   Semi Negative Descends Field Extension Curve Statement
-- statement:
--   Definitions and structural lemmas for Semi Negative Descends Field Extension Curve Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiNegativeDescendsFieldExtensionCurveStatement.lean

import Mathlib
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiNegativeDescendsFieldExtensionCurve
import Mathlib
import Definitions.hex_06.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoFromNormalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Published
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


