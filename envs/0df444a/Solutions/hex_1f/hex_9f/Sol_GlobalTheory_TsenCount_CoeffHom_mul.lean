-- Prove2me | solution 1 for GlobalTheory.TsenCount.CoeffHom.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:54.851555+00:00
-- url     : https://prove2.me/submissions/40cde7aa-ab80-455f-91c0-c21c69e3fa47

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.TsenCount
open Polynomial
variable {σ k : Type} [CommRing k]
namespace GlobalTheory.TsenCount
namespace CoeffHom
theorem _root_.solution {a b : ℕ} {p q : (MvPolynomial σ k)[X]} (hp : CoeffHom a p)
    (hq : CoeffHom b q) : CoeffHom (a + b) (p * q) := fun j => by
  rw [coeff_mul]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ => (hp _).mul (hq _)
end CoeffHom
end GlobalTheory.TsenCount
