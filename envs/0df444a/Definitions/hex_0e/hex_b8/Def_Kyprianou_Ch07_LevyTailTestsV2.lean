-- Prove2me | Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
-- name    : Kyprianou_Ch07_LevyTailTestsV2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-29T22:45:12.009586+00:00
-- url     : https://prove2.me/theorems/0eb8a093-2400-5621-af0f-2f7f45894a40
-- title:
--   Corrected large-jump drift ratio tests
-- statement:
--   Integrate the one-sided jump tails from one to the jump magnitude, and restrict the outer ratio integrals to magnitudes exceeding two.
-- source:
--   Sato, Basic results on Lévy processes (2001), Theorem 5.8, https://ksato.jp/pdf/th5-8.pdf

import Mathlib
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

/-- Integral of the negative-jump Lévy-measure tail over (1,u). -/
noncomputable def negativeIntegratedTailV2
    (Pi : Measure Real) (u : Real) : ENNReal :=
  ∫⁻ y : Real in Set.Ioo 1 u, Pi (Set.Iio (-y)) ∂volume

/-- Integral of the positive-jump Lévy-measure tail over (1,u). -/
noncomputable def positiveIntegratedTailV2
    (Pi : Measure Real) (u : Real) : ENNReal :=
  ∫⁻ y : Real in Set.Ioo 1 u, Pi (Set.Ioi y) ∂volume

/-- Theorem 7.2(i): large positive jump ratio integral. -/
noncomputable def negativeDriftTailTestV2 (Pi : Measure Real) : ENNReal :=
  ∫⁻ x : Real in Set.Ioi 2,
    (ENNReal.ofReal x) / negativeIntegratedTailV2 Pi x ∂Pi

/-- Theorem 7.2(ii): large negative jump ratio integral. -/
noncomputable def positiveDriftTailTestV2 (Pi : Measure Real) : ENNReal :=
  ∫⁻ x : Real in Set.Iio (-2),
    (ENNReal.ofReal |x|) / positiveIntegratedTailV2 Pi |x| ∂Pi

end Kyprianou.Ch07


