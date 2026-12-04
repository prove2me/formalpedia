-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Exhaustion.tsum_exhaust
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:15.83342+00:00
-- url     : https://prove2.me/submissions/b099b1de-73d6-404c-b5b5-882395d1f273

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_dd.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumExhaustionUnramified
import Theorems.hex_56.hex_4a.Thm_GlobalTheory_CompanionTheory_Exhaustion_summable_norm_of_exhaustion
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_a8.Thm_GlobalTheory_Eis_CosetConv_hasSum
import Theorems.hex_6e.hex_40.Thm_GlobalTheory_Eis_EisConv_hasSum
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Exhaustion
open Filter Topology
variable {α E : Type*} [NormedAddCommGroup E]
namespace GlobalTheory.CompanionTheory.Exhaustion
theorem _root_.solution [CompleteSpace E] {f : α → E} {C : ℕ → Finset α} (hC : Monotone C)
    (hex : ∀ a, ∃ k, a ∈ C k) {K : ℝ} (hK : ∀ k, ∑ a ∈ C k, ‖f a‖ ≤ K) :
    Summable f ∧ Tendsto (fun k => ∑ a ∈ C k, f a) atTop (𝓝 (∑' a, f a)) := by
  have hs : Summable f := (summable_norm_of_exhaustion hC hex hK).of_norm
  exact ⟨hs, hs.hasSum.comp (tendsto_atTop_finset_of_monotone hC hex)⟩
end GlobalTheory.CompanionTheory.Exhaustion
