-- Prove2me | Definitions.hex_ef.hex_49.Def_EuclideanPrices_SpectralFlat
-- name    : EuclideanPrices_SpectralFlat
-- status  : Definition
-- author  : @LG
-- created : 2026-12-15T18:15:42.01771+00:00
-- url     : https://prove2.me/theorems/ef494c86-26ca-5225-a377-a81ba282a755
-- title:
--   Spectral flat (campaign-seed interface)
-- statement:
--   A spectral flat of dimension d over k: a compatible spectral price system on Euclidean R^d whose binary wires cost their Euclidean lengths, with the triangle inequality recording compatibility (two joined wires supply a wire). Campaign-seed interface; the genuine asymptotic-spectrum machinery is the campaign's work.
-- source:
--   https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf

import Mathlib

namespace EuclideanPrices

/-- A spectral flat of dimension d over k (campaign-seed interface): a compatible spectral
price system on Euclidean R^d whose binary wires cost their Euclidean lengths. The genuine
asymptotic-spectrum machinery (spectral points, restrictions) is the campaign's work; the
triangle inequality records the compatibility constraint that two joined wires supply a wire. -/
structure SpectralFlat (k : Type) [Field k] (d : ℕ) where
  Tensor : Type
  /-- The shared binary wire tensor between two sites. -/
  wire : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Tensor
  /-- The spectral price of a placed tensor. -/
  price : Tensor → List (EuclideanSpace ℝ (Fin d)) → ℝ
  /-- Binary wires cost their Euclidean lengths. -/
  wire_euclidean : ∀ u v, price (wire u v) [u, v] = ‖u - v‖
  /-- Compatibility: two wires joined at a common end supply a wire (triangle inequality). -/
  triangle : ∀ u v w, price (wire u w) [u, w] ≤ price (wire u v) [u, v] + price (wire v w) [v, w]

end EuclideanPrices


