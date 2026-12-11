-- Prove2me | Definitions.hex_2d.hex_85.Def_EulerChunk3641_010bb_f1
-- name    : EulerChunk3641_010bb_f1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:20:51.102615+00:00
-- url     : https://prove2.me/theorems/2d8550ad-fcd1-52ec-904f-1e807d5b219b
-- title:
--   Euler blowup chunk 010bb_f1 (#3641)
-- statement:
--   Chunk 010bb_f1 (split piece 6f1, factored Gevrey convolution steps of the final 010bb unit) of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), after the published predecessor 010bb_e.
-- source:
--   Local v4.33.1 port / narrowed-import split; see handoffs/euler/010bb_f1/metadata.json.

import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c

section EulerChunkUnit

/-!
# Nonnegativity and coefficient bound for the Gevrey convolution sum

The convolution sum appearing in the triangular inverse estimate is nonnegative,
and replacing each coefficient block by its Gevrey bound bounds the convolution
by the constant `C` times the explicit factorial-power sum. This is the factored
`S`/`hsum` step split out of `block_inverse_gevrey_at` (module `010bb_f1`).
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset EulerJetProductBounds EulerGevrey

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

theorem gevreyCoeffConvolution_nonneg (directions : ι → P) (q : ℕ) (u : P → E) (x : P)
    (Rc : ℝ) (hRc : 0 ≤ Rc) (k : ℕ) :
    0 ≤ ∑ j ∈ range k, (k.choose (j+1) : ℝ)*Rc^(j+1)*
      ((j+1).factorial : ℝ)^2*block directions q u (k-(j+1)) x :=
  sum_nonneg (fun _j _ => mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hRc _)) (sq_nonneg _))
    (block_nonneg directions q u _ x))

theorem gevreyCoeffConvolution_le (directions : ι → P) (q : ℕ)
    (A : P → E →L[ℝ] E) (u : P → E) (x : P) (C Rc : ℝ)
    (hcoeff : ∀ j, coefficientBlock directions q A (j+1) x ≤ C*(Rc^(j+1)*((j+1).factorial : ℝ)^2))
    (k : ℕ) :
    (∑ j ∈ range k, (k.choose (j+1) : ℝ)*coefficientBlock directions q A (j+1) x*
      block directions q u (k-(j+1)) x) ≤ C*(∑ j ∈ range k, (k.choose (j+1) : ℝ)*Rc^(j+1)*
      ((j+1).factorial : ℝ)^2*block directions q u (k-(j+1)) x) := by
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hcoeff j) (Nat.cast_nonneg (k.choose (j+1))))
    (block_nonneg directions q u (k-(j+1)) x)
  convert h using 1
  ring

end EulerParameterWordGevrey
end
end EulerChunkUnit


