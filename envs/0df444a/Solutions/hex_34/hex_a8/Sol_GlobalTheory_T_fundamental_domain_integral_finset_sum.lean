-- Prove2me | solution 1 for GlobalTheory.T.fundamental_domain_integral_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:33:05.368311+00:00
-- url     : https://prove2.me/submissions/c72dd473-1b97-4d3f-aeda-daa732eb7711

import Mathlib
import Definitions.hex_2a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralFinsetSum
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_60.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralFinsetSumStatement
import Theorems.hex_80.hex_a9.Thm_GlobalTheory_setIntegral_finset_sum_of_periodic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (M : Submodule ℤ (Fl g)), IsLat M → ∀ (D : Set (Fl g)), IsAddFundamentalDomain M D volume → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {ι : Type} (s : Finset ι) (ψ : ι → Fl g → V), (∀ i ∈ s, Continuous (ψ i)) → (∀ i ∈ s, ∀ l ∈ M, ∀ x, ψ i (x + l) = ψ i x) → ∫ x in D, ∑ i ∈ s, ψ i x = ∑ i ∈ s, ∫ x in D, ψ i x := by
  first | exact @GlobalTheory.setIntegral_finset_sum_of_periodic | exact GlobalTheory.setIntegral_finset_sum_of_periodic | (intros; apply GlobalTheory.setIntegral_finset_sum_of_periodic <;> assumption)
end _root_.GlobalTheory.T
