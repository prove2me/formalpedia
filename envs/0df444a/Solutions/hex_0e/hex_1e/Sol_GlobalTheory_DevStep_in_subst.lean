-- Prove2me | solution 1 for GlobalTheory.DevStep.in_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:14:53.528414+00:00
-- url     : https://prove2.me/submissions/292a0a44-fb5e-4252-a5b5-e6ce059b3af0

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_a0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageStepIndependent
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.DevStep
namespace GlobalTheory.DevStep
theorem _root_.solution {B Q σ τ : Type} [CommRing B] [CommRing Q] [Algebra B Q] [Finite σ] {N : Ideal B}
    {a : σ → MvPowerSeries τ B} (ha : ∀ i, constantCoeff (a i) = 0) {f : MvPowerSeries σ Q}
    (hf : In N f) : In N (subst (fun i => map (algebraMap B Q) (a i)) f) := by
  choose g hgN hg using hf
  let G : MvPowerSeries σ B := fun α => g α
  have hfG : f = map (algebraMap B Q) G := by ext α; rw [coeff_map, hg]; rfl
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  intro α
  refine ⟨coeff α (subst a G), ?_, ?_⟩
  · rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs G α)]
    exact Ideal.sum_mem _ fun d _ => by rw [smul_eq_mul]; exact N.mul_mem_right _ (hgN d)
  · rw [hfG, ← map_subst hs, coeff_map]
end GlobalTheory.DevStep
