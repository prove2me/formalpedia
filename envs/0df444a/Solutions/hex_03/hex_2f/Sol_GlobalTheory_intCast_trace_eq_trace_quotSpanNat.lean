-- Prove2me | solution 1 for GlobalTheory.intCast_trace_eq_trace_quotSpanNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:40:44.445414+00:00
-- url     : https://prove2.me/submissions/376e6be7-c833-44eb-93a7-56eeda04da02

import Mathlib
import Definitions.hex_82.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMem
import Theorems.hex_a4.hex_51.Thm_GlobalTheory_quotSpanNatBasis_apply
import Theorems.hex_66.hex_be.Thm_GlobalTheory_quotSpanNatBasis_repr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {S : Type} [CommRing S] [Module.Free ℤ S] [Module.Finite ℤ S]
    (n : ℕ) [NeZero n] [Algebra (ZMod n) (S ⧸ Ideal.span {((n : ℕ) : S)})] (x : S) :
    ((Algebra.trace ℤ S x : ℤ) : ZMod n) =
      Algebra.trace (ZMod n) (S ⧸ Ideal.span {((n : ℕ) : S)}) (Ideal.Quotient.mk _ x) := by
  let b := Module.Free.chooseBasis ℤ S
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace (quotSpanNatBasis b n)]
  simp only [Matrix.trace, Matrix.diag, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply,
    Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', Int.cast_sum, quotSpanNatBasis_apply, ← map_mul,
    quotSpanNatBasis_repr]
end GlobalTheory
