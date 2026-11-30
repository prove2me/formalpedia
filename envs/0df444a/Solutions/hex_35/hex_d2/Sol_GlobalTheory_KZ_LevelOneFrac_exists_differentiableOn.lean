-- Prove2me | solution 1 for GlobalTheory.KZ.LevelOneFrac.exists_differentiableOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:50:08.874938+00:00
-- url     : https://prove2.me/submissions/32d191af-ab55-4717-a3b3-efb64b29916f

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
import Theorems.hex_e1.hex_69.Thm_P2M_GlobalTheory_KZ_LevelOneFrac_isOpen_Hs__9e8bfd66f340
import Theorems.hex_8f.hex_56.Thm_GlobalTheory_KZ_LevelOneFrac_eventually_nhdsNE
import Theorems.hex_a3.hex_66.Thm_GlobalTheory_KZ_LevelOneFrac_not_order_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOneFrac
open Filter Topology Polynomial
namespace GlobalTheory.KZ.LevelOneFrac
theorem _root_.solution {h : ℂ → ℂ} (hm : MeromorphicOn h Hs) (n : ℕ) (c : ℕ → ℂ → ℂ)
    (hc : ∀ i, DifferentiableOn ℂ (c i) Hs)
    (hrel : ∀ᶠ w in codiscreteWithin Hs, h w ^ n + ∑ i ∈ Finset.range n, c i w * h w ^ i = 0) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ h =ᶠ[codiscreteWithin Hs] φ := by
  refine ⟨toMeromorphicNFOn h Hs, ?_, toMeromorphicNFOn_eqOn_codiscrete hm⟩
  intro z hz
  have hNF : MeromorphicNFAt (toMeromorphicNFOn h Hs) z := meromorphicNFOn_toMeromorphicNFOn h Hs hz
  rcases meromorphicNFAt_iff_analyticAt_or.1 hNF with ha | ⟨-, hneg, -⟩
  · exact ha.differentiableAt.differentiableWithinAt
  · rw [meromorphicOrderAt_toMeromorphicNFOn hm hz] at hneg
    exact absurd hneg (not_order_neg n c
      (fun i => (hc i).continuousOn.continuousAt (isOpen_Hs'.mem_nhds hz)) (eventually_nhdsNE hrel hz))
end GlobalTheory.KZ.LevelOneFrac
