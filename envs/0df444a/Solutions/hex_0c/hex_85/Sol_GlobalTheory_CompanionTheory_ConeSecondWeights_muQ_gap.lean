-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeSecondWeights.muQ_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:32:07.005479+00:00
-- url     : https://prove2.me/submissions/de062d91-f721-45bb-94b6-f2851322d6a2

import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeights
import Theorems.hex_fd.hex_95.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_lt_of_lev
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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeSecondWeights
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ConeSecondWeights
theorem _root_.solution {lam : Fin n → ℤ} (hlam : Antitone lam) {lev : Fin n → ℕ} (hlev : IsLev lam lev)
    {a b : Fin n} (h : lev a < lev b) : 0 < muQ lam lev a - muQ lam lev b := by
  have hab := lt_of_lev hlev h
  have h1 : (lam b : ℝ) ≤ lam a := by exact_mod_cast hlam hab.le
  have h2 : (univ.filter fun c => lev b < lev c).card < (univ.filter fun c => lev a < lev c).card := by
    refine Finset.card_lt_card ⟨fun c hc => ?_, fun hs => ?_⟩
    · have := (Finset.mem_filter.1 hc).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.trans this⟩
    · have := hs (Finset.mem_filter.2 ⟨Finset.mem_univ b, h⟩)
      exact lt_irrefl _ (Finset.mem_filter.1 this).2
  have h3 : (univ.filter fun c => lev c < lev a).card ≤ (univ.filter fun c => lev c < lev b).card := by
    refine Finset.card_le_card fun c hc => ?_
    have := (Finset.mem_filter.1 hc).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this.trans h⟩
  have h2' : ((univ.filter fun c => lev b < lev c).card : ℝ) < ((univ.filter fun c => lev a < lev c).card : ℝ) := by
    exact_mod_cast h2
  have h3' : ((univ.filter fun c => lev c < lev a).card : ℝ) ≤ ((univ.filter fun c => lev c < lev b).card : ℝ) := by
    exact_mod_cast h3
  unfold muQ rhoU
  linarith
end GlobalTheory.CompanionTheory.ConeSecondWeights
