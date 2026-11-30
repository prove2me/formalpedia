-- Prove2me | solution 1 for UpperTheory.GalS.Dbl.hankel_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:19:19.656921+00:00
-- url     : https://prove2.me/submissions/1846e8e0-51c2-439a-a6bc-870153558b3d

import Mathlib
import Definitions.hex_2f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SpanMulMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Dbl
open Polynomial Matrix
namespace UpperTheory.GalS.Dbl
theorem _root_.solution {k : Type} [Field k] {n : ℕ} (ν : Fin n → k) (hν : Function.Injective ν) :
    (Matrix.of fun i j : Fin n => ∑ c, ν c ^ ((i : ℕ) + j)).det ≠ 0 := by
  have e : (Matrix.of fun i j : Fin n => ∑ c, ν c ^ ((i : ℕ) + j)) = (vandermonde ν)ᵀ * vandermonde ν := by
    ext i j; simp [Matrix.mul_apply, pow_add]
  rw [e, det_mul, det_transpose]
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.2 hν) (det_vandermonde_ne_zero_iff.2 hν)
end UpperTheory.GalS.Dbl
