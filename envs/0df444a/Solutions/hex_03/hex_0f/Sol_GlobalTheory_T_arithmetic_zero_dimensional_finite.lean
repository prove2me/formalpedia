-- Prove2me | solution 1 for GlobalTheory.T.arithmetic_zero_dimensional_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:40:56.064803+00:00
-- url     : https://prove2.me/submissions/7fbe1794-2160-49a5-bbe3-ffa0e3ec857c

import Mathlib
import Definitions.hex_36.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticZeroDimensionalFinite
import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_d2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticZeroDimensionalFiniteStatement
import Theorems.hex_cf.hex_8e.Thm_GlobalTheory_IsArithVar_moduleFinite_int_of_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [CommRing k] (k' : Type) [CommRing k'] [IsDomain k'] [Algebra k k'],
    IsArithVar (spMap (algebraMap k k')) 0 → Module.Finite ℤ k' := by
  first | exact @GlobalTheory.IsArithVar.moduleFinite_int_of_spec | exact GlobalTheory.IsArithVar.moduleFinite_int_of_spec | (intros; apply GlobalTheory.IsArithVar.moduleFinite_int_of_spec <;> assumption)
end _root_.GlobalTheory.T
