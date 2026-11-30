-- Prove2me | solution 1 for GlobalTheory.T.charpoly_eq_quotient_charpoly_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:04:22.041225+00:00
-- url     : https://prove2.me/submissions/2701e14d-27e1-488a-92f0-493ec97bfe91

import Mathlib
import Definitions.hex_64.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqQuotientCharpolyPow
import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_48.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqQuotientCharpolyPowStatement
import Theorems.hex_a5.hex_82.Thm_GlobalTheory_NilpFiltration_charpoly_eq_charpoly_mapQ_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (X : Type) [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (t T : Module.End K X) (_ : Commute t T) (e : ℕ) (_ : 0 < e) (_ : t ^ e = 0)
    (_ : ∀ x, t x = 0 → x ∈ LinearMap.range (t ^ (e - 1)))
    (hT : LinearMap.range t ≤ (LinearMap.range t).comap T),
    LinearMap.charpoly T = (LinearMap.charpoly ((LinearMap.range t).mapQ (LinearMap.range t) T hT)) ^ e := by
  first | exact @GlobalTheory.NilpFiltration.charpoly_eq_charpoly_mapQ_pow | exact GlobalTheory.NilpFiltration.charpoly_eq_charpoly_mapQ_pow | (intros; apply GlobalTheory.NilpFiltration.charpoly_eq_charpoly_mapQ_pow <;> assumption)
end _root_.GlobalTheory.T
