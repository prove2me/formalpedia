-- Prove2me | Definitions.hex_77.hex_09.Def_ATG_TensorFramework
-- name    : ATG_TensorFramework
-- status  : Definition
-- author  : @LG
-- created : 2026-12-14T16:25:40.777803+00:00
-- url     : https://prove2.me/theorems/7709708c-979b-5963-8e1d-0ccfebbb2076
-- title:
--   Tensor framework for Theorem 1.1 (quantities tied to objects)
-- statement:
--   A tensor framework structure bundling the objects of Theorem 1.1: a tensor type, the spectral supremum P, Frobenius norm, addition, support diameter/Delta and entry count (all functions of a tensor), and the two-error decomposition predicate twoError Y Z G L b q eps (Y=Z+G+L, Z in 2^{-b}Z, G in 2^q Z, relative error eps). The stability-estimate quantities are computed from these objects, not free variables.
-- source:
--   https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex

import Mathlib

namespace ATG

/-- A tensor framework carrying the objects of Theorem 1.1: a tensor type, the whole-plane
spectral supremum `P`, the Frobenius norm, addition (for the decomposition `Y = Z + G + L`),
the support geometry (`supportDiam`, `supportDelta`) and entry count, and the two-error
decomposition predicate. The quantities in the stability estimate are functions of these
objects, not free variables. The genuine arithmetic-tensor-geometry framework instantiates
this structure; here it is the campaign-seed interface. -/
structure TensorFramework where
  Tensor : Type
  P : Tensor → ℝ
  norm : Tensor → ℝ
  add : Tensor → Tensor → Tensor
  supportDiam : Tensor → ℝ
  supportDelta : Tensor → ℝ
  entryCount : Tensor → ℕ
  /-- `twoError Y Z G L b q ε`: `Y = Z + G + L` with `Z` entrywise in `2^{-b}ℤ`,
  `G` entrywise in `2^q ℤ`, and relative norm error `‖L‖/‖Y‖ = ε`. -/
  twoError : Tensor → Tensor → Tensor → Tensor → ℕ → ℕ → ℝ → Prop

end ATG


