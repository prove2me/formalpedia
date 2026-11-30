-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_tendsto_sum_primesIn_cad7ae45b4aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:56:14.416465+00:00
-- url     : https://prove2.me/submissions/a5181c11-16c0-4bab-8f3b-47df06bd91c6

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_ce.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PLimitsExist
import Theorems.hex_34.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
import Theorems.hex_37.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution {d : IndexData} (S : EndSystem d) (B0 : ℕ) (g : ℕ → ℝ)
    (hg : Summable (fun p : primesAbove S B0 => g p)) :
    Tendsto (fun B : ℕ => ∑ p ∈ primesIn S B0 B, g p) atTop
      (𝓝 (∑' p : primesAbove S B0, g p)) := by
  have hs : Summable ((primesAbove S B0).indicator g) := summable_subtype_iff_indicator.mp hg
  rw [_root_.tsum_subtype]
  have h' := (tendsto_add_atTop_iff_nat 1).mpr hs.hasSum.tendsto_sum_nat
  refine h'.congr (fun B => ?_)
  have hsub : primesIn S B0 B ⊆ range (B + 1) := by
    intro p hp
    simp only [primesIn, mem_filter, mem_Ioc] at hp
    exact mem_range.2 (Nat.lt_succ_of_le hp.1.2)
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    simp only [primesIn, mem_filter, mem_Ioc] at hp
    exact Set.indicator_of_mem (show p ∈ primesAbove S B0 from ⟨hp.2.1, hp.2.2, hp.1.1⟩) g
  · intro p hp hpn
    refine Set.indicator_of_notMem (fun hmem => hpn ?_) g
    obtain ⟨h1, h2, h3⟩ := hmem
    simp only [primesIn, mem_filter, mem_Ioc]
    exact ⟨⟨h3, Nat.le_of_lt_succ (mem_range.1 hp)⟩, h1, h2⟩
end GroundTheory.Heights₂.Heights.TheoremB
