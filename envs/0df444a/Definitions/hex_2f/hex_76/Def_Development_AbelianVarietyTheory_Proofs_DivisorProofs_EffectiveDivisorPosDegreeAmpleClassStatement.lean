-- Prove2me | Definitions.hex_2f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffectiveDivisorPosDegreeAmpleClassStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffectiveDivisorPosDegreeAmpleClassStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:26.887593+00:00
-- url     : https://prove2.me/theorems/2f768fc2-1459-5741-adf4-ed299565410a
-- title:
--   Effective Divisor Pos Degree Ample Class Statement
-- statement:
--   Definitions and structural lemmas for Effective Divisor Pos Degree Ample Class Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EffectiveDivisorPosDegreeAmpleClassStatement.lean

import Mathlib
import Definitions.hex_cc.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffectiveDivisorPosDegreeAmpleClass
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory


