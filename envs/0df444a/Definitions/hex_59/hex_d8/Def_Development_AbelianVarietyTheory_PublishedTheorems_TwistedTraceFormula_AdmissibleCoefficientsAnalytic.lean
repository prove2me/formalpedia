-- Prove2me | Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:03:22.667417+00:00
-- url     : https://prove2.me/theorems/59d85ca8-c192-526a-a75b-bae5502f18a6
-- title:
--   Admissible Coefficients Analytic
-- statement:
--   Definitions and structural lemmas for Admissible Coefficients Analytic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/AdmissibleCoefficientsAnalytic.lean

import Mathlib
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Theorems.hex_cb.hex_0b.Thm_GlobalTheory_Published_det_isURepOn
import Theorems.hex_c8.hex_8b.Thm_GlobalTheory_RealInd_isIrrAdm_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd
open scoped InnerProductSpace
namespace GlobalTheory.Published
def AdmissibleCoefficientsAnalytic : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsAdmRep ε π →
    ∀ v w : H, IsKFin ε π v → IsKFin ε π w → AnalyticOnUJ ε fun g => ⟪w, π g v⟫_ℂ
def LeviSubmoduleDense : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (a : ℕ) (j : Fin a → ℕ) (W : Flag n a), IsIsoFlag ε j W → (∀ i, 1 ≤ j i) →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsURepOn (mats (leviOne ε W)) σ → IsIrredOn (mats (leviOne ε W)) σ →
      ∀ S : Submodule ℂ V, S ≠ ⊥ → (∀ v ∈ S, IsKFinIn (leviOne ε W) σ v) →
        (∀ X : Matrix (Fin n) (Fin n) ℂ, (∀ t : ℝ, NormedSpace.exp (t • X) ∈ mats (leviOne ε W)) →
          ∀ v ∈ S, ∃ v' ∈ S, HasDerivAt (fun t : ℝ => σ (NormedSpace.exp (t • X)) v) v' 0) →
        Dense (S : Set V)
def HarishChandraAnalyticity : Prop := AdmissibleCoefficientsAnalytic ∧ LeviSubmoduleDense
example {n : ℕ} (ε : Fin n → Bool) : IsAdmRep ε (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) ∧
    ∀ v, IsKFin ε (fun g => g.det • (1 : ℂ →L[ℂ] ℂ)) v :=
  ⟨(isIrrAdm_det (ε := ε)).2.1, (det_isURepOn ε).2.2⟩
end GlobalTheory.Published
end


