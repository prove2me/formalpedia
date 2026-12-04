-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.kerProd_prin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:11.275997+00:00
-- url     : https://prove2.me/submissions/5df82dca-5e05-4350-b963-2e106abb0c2b

import Mathlib
import Definitions.hex_fe.hex_ec.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedKerPoly
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_f5.hex_05.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedKerPrin
import Theorems.hex_e9.hex_26.Thm_ReciprocityTheory_ChartRestriction_L1_kerProdAt_of_norm
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (d : ℕ) (L : PeriodPair) (hd4 : d % 4 = 3) (hCM : HasCMBy d L) (l : ℕ) (hl : l.Prime)
    (h5 : 5 ≤ l) (hld : ¬ l ∣ d) (e : ℕ) (he : e = 2 ∨ e = 3 ∧ ¬ 3 ∣ d) : KerProdAt d L l e := by
  rcases he with rfl | ⟨rfl, h3⟩
  · refine kerProdAt_of_norm d L hCM l 2 0 ?_ ?_ ?_ ?_
    · rw [Nat.odd_iff]; omega
    · simpa using hld
    · omega
    · omega
  · have hmod : d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · by_cases hl2 : l ∣ 2 ^ 2 + d
      · have hl4 : ¬ l ∣ 4 ^ 2 + d := by
          intro h
          have h12 : l ∣ 12 := by
            have := Nat.dvd_sub h hl2
            have e12 : 4 ^ 2 + d - (2 ^ 2 + d) = 12 := by omega
            rwa [e12] at this
          have hle : l ≤ 12 := Nat.le_of_dvd (by norm_num) h12
          interval_cases l <;> omega
        refine kerProdAt_of_norm d L hCM l 3 4 ?_ hl4 ?_ ?_
        · rw [Nat.odd_iff]; omega
        · omega
        · omega
      · refine kerProdAt_of_norm d L hCM l 3 2 ?_ hl2 ?_ ?_
        · rw [Nat.odd_iff]; omega
        · omega
        · omega
    · refine kerProdAt_of_norm d L hCM l 3 0 ?_ ?_ ?_ ?_
      · rw [Nat.odd_iff]; omega
      · simpa using hld
      · omega
      · omega
end ReciprocityTheory.ChartRestriction.L1
