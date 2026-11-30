-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.fl_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:43:18.186865+00:00
-- url     : https://prove2.me/submissions/b4090a5f-9eac-4824-b855-5ff7f297054f

import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (D : D7) (s : Scale) (C : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp : p.Prime) :
    0 ≤ fl D s C p ∧ Real.log p * fl D s C p ≤ cfl D s C := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl : 0 < Real.log p := Real.log_pos hp1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2p : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have ha := sc_one_lt_a s
  have hla : 0 ≤ Real.log s.a := Real.log_nonneg ha.le
  have hlb : 0 ≤ Real.logb p s.a := Real.logb_nonneg hp1 ha.le
  have hCf : 0 ≤ C * (D.R.f : ℝ) := mul_nonneg hC (Nat.cast_nonneg _)
  constructor
  · unfold fl
    have h1 : 0 ≤ C * (D.R.f : ℝ) * Nm D ^ 2 * Real.logb p s.a := mul_nonneg (mul_nonneg hCf (by positivity)) hlb
    have h2 : 0 ≤ C * (D.R.f : ℝ) * Real.logb p s.a ^ 2 := mul_nonneg hCf (by positivity)
    linarith
  · have e : Real.log p * fl D s C p = C * (D.R.f : ℝ) * (Nm D ^ 2 * Real.log s.a + Real.log s.a ^ 2 / Real.log p) := by
      unfold fl Real.logb
      field_simp
    rw [e]
    unfold cfl
    apply mul_le_mul_of_nonneg_left _ hCf
    have : Real.log s.a ^ 2 / Real.log p ≤ Real.log s.a ^ 2 / Real.log 2 :=
      div_le_div_of_nonneg_left (by positivity) hl2 hl2p
    linarith
end Formalism.MainNotions.AuxBlock8.Pf.G5
