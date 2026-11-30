-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.jA_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:44:21.851651+00:00
-- url     : https://prove2.me/submissions/7eef293f-baea-4bd9-9022-56afe447182e

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (l : ℕ) (hl : 5 ≤ l) (hA : 1 ≤ lA L) : (jA L l : ℝ) + 1 ≤ 3 + Real.log (lA L) := by
  have hl1 : (4 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (5 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hlog1 : 1 ≤ Real.log ((l : ℝ) - 1) := by
    have : Real.exp 1 ≤ (l : ℝ) - 1 := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) this
  have hA0 : 0 ≤ Real.log (lA L) := Real.log_nonneg hA
  have hb : Real.logb ((l : ℝ) - 1) (lA L) ≤ Real.log (lA L) := by
    unfold Real.logb
    exact div_le_self hA0 hlog1
  have hb0 : 0 ≤ Real.logb ((l : ℝ) - 1) (lA L) := by
    unfold Real.logb; exact div_nonneg hA0 (by linarith)
  unfold jA
  have hc : (⌈Real.logb ((l : ℝ) - 1) (lA L)⌉₊ : ℝ) ≤ Real.log (lA L) + 1 :=
    (Nat.ceil_lt_add_one hb0).le.trans (by linarith)
  rcases le_total 1 ⌈Real.logb ((l : ℝ) - 1) (lA L)⌉₊ with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; push_cast; linarith
end Formalism.MainNotions.TwistedPlaces
