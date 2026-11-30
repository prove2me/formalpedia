-- Prove2me | solution 1 for Fraction.ofPos_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:08:27.671138+00:00
-- url     : https://prove2.me/submissions/e2529181-51f9-4be3-ad0c-2193e2fc8db5

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
attribute [local simp] Fraction.Fraction_coe

set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction
namespace Fraction
theorem _root_.solution {n : ℕ} (hn : 0 < n) : ((ofPos hn) : ℝ) = (1/n : ℝ) := by simp
end Fraction
