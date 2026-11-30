-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:54:37.086161+00:00
-- url     : https://prove2.me/submissions/dd39e5e4-e267-42c9-a480-1fd969e6758c

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_b5.hex_84.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_ms_mem
import Theorems.hex_d8.hex_9a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_ms_le
import Theorems.hex_a6.hex_ef.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_ms_surj
import Theorems.hex_6b.hex_90.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_ms_next

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable (T : Finset ℕ) (r u t : ℕ)
variable {T r u t}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {M : ℕ} (hcond : ∀ s₀ < t, ∃ j ≤ M, Formalism.G0.Marked T r u ((s₀ + j) % t)) (hMt : M + 1 < t) {a : ℕ}
    (ha : a < (bf_MS T r u t).card) :
    (a + 1 < (bf_MS T r u t).card → bf_ms T r u t (a + 1) ≤ bf_ms T r u t a + M + 1) ∧
    (a + 1 = (bf_MS T r u t).card → bf_ms T r u t 0 + t ≤ bf_ms T r u t a + M + 1) := by
  have hs := mem_range.1 (mem_filter.1 (bf_ms_mem ha)).1
  have ht : 0 < t := by omega
  obtain ⟨j', hj', hM⟩ := hcond ((bf_ms T r u t a + 1) % t) (Nat.mod_lt _ ht)
  rw [Nat.mod_add_mod] at hM
  by_cases hv : bf_ms T r u t a + 1 + j' < t
  · rw [Nat.mod_eq_of_lt hv] at hM
    have hmem : bf_ms T r u t a + 1 + j' ∈ bf_MS T r u t := mem_filter.2 ⟨mem_range.2 hv, hM⟩
    obtain ⟨h1, h2⟩ := bf_ms_next ha hmem (by omega)
    exact ⟨fun _ => by omega, fun h => by omega⟩
  · have hv' : (bf_ms T r u t a + 1 + j') % t = bf_ms T r u t a + 1 + j' - t := by
      rw [Nat.mod_eq_sub_mod (not_lt.1 hv), Nat.mod_eq_of_lt (by omega)]
    rw [hv'] at hM
    have hmem : bf_ms T r u t a + 1 + j' - t ∈ bf_MS T r u t := mem_filter.2 ⟨mem_range.2 (by omega), hM⟩
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · have := mem_range.1 (mem_filter.1 (bf_ms_mem h)).1
      omega
    · obtain ⟨a'', h1, h2⟩ := bf_ms_surj hmem
      have := bf_ms_le (Nat.zero_le a'') h1
      omega
end Formalism.MainNotions.G.WittFrameLocaliserOrders
