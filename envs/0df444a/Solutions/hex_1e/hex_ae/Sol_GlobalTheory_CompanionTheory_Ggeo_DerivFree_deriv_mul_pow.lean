-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.DerivFree.deriv_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:38:28.4362+00:00
-- url     : https://prove2.me/submissions/f3234fdb-9eb7-41a8-9b3a-609342b0e8a5

import Mathlib
import Definitions.hex_d3.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NilpotentDerivationRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.DerivFree
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
namespace GlobalTheory.CompanionTheory.Ggeo.DerivFree
theorem _root_.solution (D : Derivation k R R) {z : R} (hz : D z = 1) {c : R} (hc : D c = 0) (m : ℕ) :
    D (c * z ^ m) = (m : R) * c * z ^ (m - 1) := by
  rw [D.leibniz, D.leibniz_pow, hz, hc]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  ring
end GlobalTheory.CompanionTheory.Ggeo.DerivFree
