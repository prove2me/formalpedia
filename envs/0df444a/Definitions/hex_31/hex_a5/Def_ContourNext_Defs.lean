-- Prove2me | Definitions.hex_31.hex_a5.Def_ContourNext_Defs
-- name    : ContourNext_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T07:25:25.653835+00:00
-- url     : https://prove2.me/theorems/31a58595-5e00-559d-a454-9533e48c5da5
-- title:
--   Oriented rectangle boundary integral
-- statement:
--   For $F:\mathbb C\to\mathbb C$ and corners $z,w\in\mathbb C$, the oriented boundary integral of $F$ around the rectangle with opposite corners $z,w$:
--
--   $$\int_{\operatorname{Re}z}^{\operatorname{Re}w}F(x+i\operatorname{Im}z)\,dx-\int_{\operatorname{Re}z}^{\operatorname{Re}w}F(x+i\operatorname{Im}w)\,dx+i\int_{\operatorname{Im}z}^{\operatorname{Im}w}F(\operatorname{Re}w+iy)\,dy-i\int_{\operatorname{Im}z}^{\operatorname{Im}w}F(\operatorname{Re}z+iy)\,dy.$$
--
--   This is the same four-side sum as in Mathlib's rectangle Cauchy theorem.
--
--   **Formalization Note** Declared as `ContourNext.rectangleBoundaryIntegral`.
-- source:
--   mfala22ss, prime-endings proof route, package 3 (2026), project https://github.com/mfala22ss/prime-endings, file results/rh-zero-soundness/NextContour.lean, definitions

import Mathlib

namespace ContourNext

open Filter Set
open scoped Topology

/-- The same oriented four-side sum used by Complex's rectangle Cauchy theorem. -/
noncomputable def rectangleBoundaryIntegral (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (((∫ x in z.re..w.re, F (↑x + z.im * Complex.I)) -
      ∫ x in z.re..w.re, F (↑x + w.im * Complex.I)) +
    Complex.I • ∫ y in z.im..w.im, F (↑w.re + ↑y * Complex.I)) -
      Complex.I • ∫ y in z.im..w.im, F (↑z.re + ↑y * Complex.I)

end ContourNext


