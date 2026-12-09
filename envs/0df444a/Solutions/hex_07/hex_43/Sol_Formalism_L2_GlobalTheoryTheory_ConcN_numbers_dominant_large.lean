-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.numbers_dominant_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:25.287349+00:00
-- url     : https://prove2.me/submissions/1cdf2d20-810a-44d7-8720-16a67ad9adfd

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution : NumbersDominantLarge := by
  intro hND C ε hε
  filter_upwards [hND C ε hε] with x hx εC W₁ W₂ hN
  obtain ⟨h0, h12, hW1, hW2⟩ := hN
  have hq : (1 + εC) / (1 - εC) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hq0 : 0 ≤ (1 + εC) / (1 - εC) := div_nonneg (by linarith) (by linarith)
  unfold LChain6.E7
  have he : 0 ≤ Real.exp (-x ^ (ε / 7)) := (Real.exp_pos _).le
  rcases le_total 0 (W₁ + W₂) with hs | hs
  · calc (1 + εC) / (1 - εC) * (W₁ + W₂) ≤ 3 * (W₁ + W₂) := mul_le_mul_of_nonneg_right hq hs
      _ ≤ Real.exp (-x ^ (ε / 7)) := by linarith
  · calc (1 + εC) / (1 - εC) * (W₁ + W₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0 hs
      _ ≤ Real.exp (-x ^ (ε / 7)) := he
end Formalism.L2.GlobalTheoryTheory.ConcN
