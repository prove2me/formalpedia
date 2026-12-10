-- Prove2me | Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
-- name    : Helfgott_MinorTotalNumericsGamma
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T01:26:33.511088+00:00
-- url     : https://prove2.me/theorems/4d57bcca-26b7-5f73-9b5e-0b902d803663
-- title:
--   Corrected numerical machinery: Fr uses true Euler gamma
-- statement:
--   Same numerical machinery as Helfgott_MinorTotalNumerics, but FrbookGamma uses Real.exp Real.eulerMascheroniConstant (the true Euler-Mascheroni constant) exactly as in calr3/ternary-goldbach MinorArcs/GBound.lean, instead of a 34-digit downward truncation. This restores provability of the totient-ratio bound from the published Rosser-Schoenfeld pointwise theorem.
-- source:
--   calr3/ternary-goldbach MinorArcs/GBound.lean (corrected gamma constant)

import Mathlib

/-!
# Numerical machinery for the minor-arc assembly (book normalisation)

Closed forms of the assembly functional `Mexpr` and its ingredients, transcribed from
calr3/ternary-goldbach `MinorArcs/MinorTotal.lean`, `MinorArcs/LinftyLevels.lean`,
`MinorArcs/GBound.lean`, `MinorArcs/PointwiseBound.lean`, `MinorArcs/LargeSievePrimes.lean`.
-/

namespace Helfgott

noncomputable def cEbook : ℝ := 1.33258

noncomputable def FrbookGamma (r : ℝ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * Real.log (Real.log r) +
    2.50637 / Real.log (Real.log r)

noncomputable def Lgbook (t : ℝ) : ℝ :=
  FrbookGamma (t / 2) * (13 / 4 * Real.log t + 7.82) + 13.66 * Real.log t + 37.55

noncomputable def Rbook (x t : ℝ) : ℝ :=
  0.27125 * Real.log (1 + Real.log (4 * t) /
    (2 * Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)))) + 0.41415

noncomputable def gxbook (x r : ℝ) : ℝ :=
  ((Rbook x (2 * r) * Real.log (2 * r) + 0.8764) * √(FrbookGamma r) + 2.511) / √(2 * r) +
    Lgbook (2 * r) / r + 3.8 * x ^ (-1 / 6 : ℝ)

noncomputable def hfunbook (z : ℝ) : ℝ :=
  0.276 * z ^ (-1 / 6 : ℝ) * Real.log z ^ (3 / 2 : ℝ) + 1234 * z ^ (-1 / 3 : ℝ) * Real.log z

noncomputable def ghatYbook (y n : ℝ) : ℝ :=
  1.398 * max (gxbook y n) (hfunbook y) + 17 * (670 / n) ^ 3 / 3

noncomputable def sigbook (x : ℝ) : ℝ :=
  (0.640208 + 366.91 / √x) * Real.log x - 0.021095

noncomputable def Dxbook (x : ℝ) : ℝ :=
  Real.log (2 * √(x / 784)) + cEbook

noncomputable def cLbook (n : ℕ) : ℝ :=
  Real.log (2 * ((n : ℝ) + 1)) + 2

noncomputable def Mexprbook (x : ℝ) (r₂ : ℕ) : ℝ :=
  ghatYbook (x / 49) 150000 * (cLbook 150000 * sigbook x / Dxbook x - 8.6294) +
    ∑ n ∈ Finset.Ioo 150000 r₂,
      ghatYbook (x / 49) n * (Real.log (((n : ℝ) + 1) / n) * sigbook x / Dxbook x) +
    ghatYbook (x / 49) r₂ * (sigbook x - cLbook (r₂ - 1) * sigbook x / Dxbook x)

end Helfgott


