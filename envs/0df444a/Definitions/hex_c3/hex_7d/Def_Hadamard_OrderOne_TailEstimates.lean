-- Prove2me | Definitions.hex_c3.hex_7d.Def_Hadamard_OrderOne_TailEstimates
-- name    : Hadamard_OrderOne_TailEstimates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:39:15.70758+00:00
-- url     : https://prove2.me/theorems/c37d13f6-a9b4-4e1e-8e0c-b0e49c639273
-- title:
--   Tail Estimates
-- statement:
--   Definitions and structural lemmas for Tail Estimates, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/TailEstimates.lean

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
import Theorems.hex_de.hex_f6.Thm_Hadamard_OrderOne_finite_norm_le_of_summable_inv_norm_sq

set_option autoImplicit false
open scoped BigOperators
set_option linter.style.longFile 1700
namespace Hadamard
namespace OrderOne
open Real
theorem zerosBallFinite {f : ℂ → ℂ} (Z : ZeroSet f)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_summable : Summable (fun ρ : Z.Zero => (1 : ℝ) / ‖Z.z ρ‖ ^ 2))
    (n : ℕ) : ({ρ : Z.Zero | ‖Z.z ρ‖ ≤ (2 : ℝ) ^ n} : Set Z.Zero).Finite :=
  Hadamard.OrderOne.finite_norm_le_of_summable_inv_norm_sq
    (z := Z.z) (hz0 := h_z_ne_zero) h_summable (R := (2 : ℝ) ^ n) (by positivity)
noncomputable def zerosBallFinset {f : ℂ → ℂ} (Z : ZeroSet f)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_summable : Summable (fun ρ : Z.Zero => (1 : ℝ) / ‖Z.z ρ‖ ^ 2))
    (n : ℕ) : Finset Z.Zero :=
  (zerosBallFinite Z h_z_ne_zero h_summable n).toFinset
end OrderOne
end Hadamard


