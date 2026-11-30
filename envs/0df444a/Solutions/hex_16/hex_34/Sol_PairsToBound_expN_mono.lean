-- Prove2me | solution 1 for PairsToBound.expN_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:14:34.557099+00:00
-- url     : https://prove2.me/submissions/de22e051-78df-48cb-a28f-7ee62f471e20

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6c.hex_4a.Def_PairsToBound_Defs
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_79.hex_3f.Def_VariableBound_Printed_VariablesA_StepSparsify
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_d8.hex_3a.Def_PairsToBound_Arith
import Theorems.hex_27.hex_09.Thm_VariableBound_Paper_expN_eq
import Theorems.hex_a2.hex_12.Thm_VariableBound_Paper_two_le_base


set_option autoImplicit false
section
section
open PairsToBound
open MainTheoremForms VariableBound.Paper
namespace PairsToBound
theorem _root_.solution {k k' n : ℕ} (hn : 4 ≤ n) (h : k ≤ k') : expN k n ≤ expN k' n := by
  rw [expN_eq, expN_eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast h) 2) (by linarith [two_le_base hn])
end PairsToBound
