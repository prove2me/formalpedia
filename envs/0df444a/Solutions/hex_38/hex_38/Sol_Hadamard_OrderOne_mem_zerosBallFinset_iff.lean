-- Prove2me | solution 1 for Hadamard.OrderOne.mem_zerosBallFinset_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:53:59.022472+00:00
-- url     : https://prove2.me/submissions/58dc71b1-dbfc-439c-89fb-e6b08ed53907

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
import Definitions.hex_c3.hex_7d.Def_Hadamard_OrderOne_TailEstimates
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open scoped BigOperators
set_option linter.style.longFile 1700
open Hadamard
open Hadamard.OrderOne
open Real
namespace Hadamard.OrderOne
theorem _root_.solution {f : ℂ → ℂ} (Z : ZeroSet f)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_summable : Summable (fun ρ : Z.Zero => (1 : ℝ) / ‖Z.z ρ‖ ^ 2))
    (n : ℕ) (ρ : Z.Zero) :
    ρ ∈ zerosBallFinset Z h_z_ne_zero h_summable n ↔ ‖Z.z ρ‖ ≤ (2 : ℝ) ^ n := by
  classical
  simp [zerosBallFinset]
end Hadamard.OrderOne
