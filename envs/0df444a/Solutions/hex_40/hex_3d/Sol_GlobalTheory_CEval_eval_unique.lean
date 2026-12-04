-- Prove2me | solution 1 for GlobalTheory.CEval.eval_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:08:32.607479+00:00
-- url     : https://prove2.me/submissions/f15379e0-570f-45d7-8247-8ee63aed6bf1

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Theorems.hex_ce.hex_4c.Thm_GlobalTheory_CEval_ext_of_cont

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
open GlobalTheory GlobalTheory.CEval
namespace GlobalTheory.CEval
theorem _root_.solution {σ R A : Type} [Fintype σ] [CommRing R] [CommRing A] [Algebra R A] (p : ℕ)
    [IsHausdorff (Ideal.span {(p : A)}) A] (x : σ → A) (E₁ E₂ : MvPowerSeries σ R →ₐ[R] A)
    (h₁ : IsEval p x E₁) (h₂ : IsEval p x E₂) : E₁ = E₂ := by
  ext f
  exact ext_of_cont p E₁.toRingHom E₂.toRingHom
    (fun c => by
      show E₁ (C c) = E₂ (C c)
      rw [c_eq_algebraMap, AlgHom.commutes, AlgHom.commutes])
    (fun i => by
      show E₁ (X i) = E₂ (X i)
      rw [h₁.1, h₂.1])
    h₁.2 h₂.2 f
end GlobalTheory.CEval
