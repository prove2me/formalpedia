-- Prove2me | Definitions.hex_e4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereDensityBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereDensityBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:09:30.609159+00:00
-- url     : https://prove2.me/theorems/e4f367ba-2865-4cec-b698-4b2367680195
-- title:
--   Monge Ampere Density Bound
-- statement:
--   Definitions and structural lemmas for Monge Ampere Density Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MongeAmpereDensityBound.lean

import Mathlib
import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LinearIndependentRealOfIntOfDiscrete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm
namespace GlobalTheory
open scoped ComplexOrder
open Matrix
end GlobalTheory


