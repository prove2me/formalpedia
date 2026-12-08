-- Prove2me | Definitions.hex_04.hex_b5.Def_FourTermEquation_Arithmetic_PlaneOctic_HeightLe_v2
-- name    : FourTermEquation_Arithmetic_PlaneOctic_HeightLe_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:36.335487+00:00
-- url     : https://prove2.me/theorems/04b569c3-0437-53e2-9c50-c8fd9967cb25
-- title:
--   Height bound for four-term equations
-- statement:
--   A predicate on exponent data $n$, $N$ and vectors $c$, $x$. It says that $N$ times the height of $x$ is bounded by a quantity involving the height of $c$ inverse, a count of primes, and the discriminant.
-- source:
--   alpo.ge/statements_only, FourTermEquation.lean:22

import Mathlib
import Definitions.hex_d3.hex_65.Def_FourTermEquation_Arithmetic_LevelSeven_NumberFieldForm_count_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace FourTermEquation
namespace Arithmetic.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven.NumberFieldForm

def HeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (count fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))


