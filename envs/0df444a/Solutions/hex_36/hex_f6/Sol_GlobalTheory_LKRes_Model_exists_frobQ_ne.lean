-- Prove2me | solution 1 for GlobalTheory.LKRes.Model.exists_frobQ_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:37:11.652868+00:00
-- url     : https://prove2.me/submissions/648761e3-aff8-4829-b450-85e2821f45ee

import Mathlib
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Theorems.hex_ad.hex_ed.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsFrobOn_pow_fixes_iff
import Theorems.hex_e7.hex_09.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsFrob_isFrobOn
import Theorems.hex_3d.hex_c5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isFrob_frobK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.Model
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace GlobalTheory.LKRes.Model
theorem _root_.solution {r : ℕ} (hr : 2 ≤ r) : ∃ b : Qr p r, b ≠ 0 ∧ frobQ p r b ≠ b := by
  by_contra hc
  push Not at hc
  have hK : FiniteDimensional ℚ_[p] (Q0 p) := inferInstance
  have h := (IsFrobOn.pow_fixes_iff p (Q0 p) hK (by omega : 0 < r) ((isFrob_frobK hK).isFrobOn r) 1).1 (by
    intro x hx
    rw [pow_one]
    by_cases h0 : (⟨x, hx⟩ : Qr p r) = 0
    · have : x = 0 := congrArg Subtype.val h0
      rw [this, map_zero]
    · exact congrArg Subtype.val (hc ⟨x, hx⟩ h0))
  have := Nat.le_of_dvd one_pos h
  omega
end GlobalTheory.LKRes.Model
