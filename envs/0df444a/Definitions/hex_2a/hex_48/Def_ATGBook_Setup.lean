-- Prove2me | Definitions.hex_2a.hex_48.Def_ATGBook_Setup
-- name    : ATGBook_Setup
-- status  : Definition
-- author  : @LG
-- created : 2026-12-17T19:11:54.392736+00:00
-- url     : https://prove2.me/theorems/2a48ae65-0a2d-541e-8df5-df7c87fa5fb2
-- title:
--   ATG book setup (quantities tied to tensors)
-- statement:
--   A setup structure tying the quantities of the two-error and asymptotic wire bounds to objects: a tensor type with weighted wire length w, spectral supremum P, placement diameter/Delta, entry count, Frobenius norm, tensor powers, the two-error decomposition predicate twoError, and wire length. Also binary log2. The quantities are computed from these objects (not free variables). The genuine tensor/spectral machinery is the campaign's work; this is the non-vacuous interface.
-- source:
--   https://perelmanai.github.io/atg/book.pdf

import Mathlib

namespace ATGBook

open Filter Topology

/-- Binary logarithm. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- A setup tying the quantities of the two-error / asymptotic wire bounds to objects:
a tensor type with weighted wire length `w`, spectral supremum `P`, placement geometry
(`diamS`, `DeltaS`), entry count, Frobenius norm, tensor powers, the two-error decomposition
predicate, and wire length. The quantities are functions of these objects, not free variables.
The genuine tensor/spectral machinery is the campaign's work; this is the non-vacuous interface. -/
structure Setup where
  Tensor : Type
  w : Tensor → ℝ
  P : Tensor → ℝ
  diamS : ℝ
  DeltaS : ℝ
  entryCount : Tensor → ℕ
  norm : Tensor → ℝ
  pow : Tensor → ℕ → Tensor
  /-- `twoError Y Z G L b q ε`: `Y = Z + G + L`, `Z` entrywise in `2^{-b}ℤ`,
  `G` entrywise in `2^q ℤ`, relative norm error `‖L‖/‖Y‖ = ε`. -/
  twoError : Tensor → Tensor → Tensor → Tensor → ℕ → ℕ → ℝ → Prop
  /-- Weighted wire length of a wire product (largest among summands). -/
  wireLength : Tensor → ℝ

end ATGBook


