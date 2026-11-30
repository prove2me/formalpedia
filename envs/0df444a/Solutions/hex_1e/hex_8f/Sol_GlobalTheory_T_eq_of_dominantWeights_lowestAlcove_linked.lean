-- Prove2me | solution 1 for GlobalTheory.T.eq_of_dominantWeights_lowestAlcove_linked
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:42:41.920745+00:00
-- url     : https://prove2.me/submissions/f13544ce-6b57-411e-a275-cbd89899475f

import Mathlib
import Definitions.hex_51.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOfDominantWeightsLowestAlcoveLinked
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_59.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOfDominantWeightsLowestAlcoveLinkedStatement
import Theorems.hex_8c.hex_a8.Thm_GlobalTheory_Alc_eq_of_shifted_residues_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p N : ℕ), p.Prime → ∀ (ν μ : Fin N → ℕ), Antitone ν → Antitone μ → (∀ h : 0 < N, ν ⟨N - 1, by omega⟩ = 0 ∧ μ ⟨0, h⟩ ≤ ν ⟨0, h⟩ ∧ ν ⟨0, h⟩ + (N - 1) ≤ p) → (∀ x : ZMod p, (Finset.univ.filter fun i : Fin N => ((ν i + (N - 1 - i.val) : ℕ) : ZMod p) = x).card = (Finset.univ.filter fun i : Fin N => ((μ i + (N - 1 - i.val) : ℕ) : ZMod p) = x).card) → μ = ν := by
  first | exact @GlobalTheory.Alc.eq_of_shifted_residues_eq | exact GlobalTheory.Alc.eq_of_shifted_residues_eq | (intros; apply GlobalTheory.Alc.eq_of_shifted_residues_eq <;> assumption)
end _root_.GlobalTheory.T
