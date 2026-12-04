-- Prove2me | solution 1 for GlobalTheory.Published.TemperedComplex.conclusion_of_steps_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:21:18.251487+00:00
-- url     : https://prove2.me/submissions/e8d41e92-ab35-489e-b6fb-89f00e5622d4

import Mathlib
import Definitions.hex_7f.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentationComplex
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclusionOfStepsOne
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Definitions.hex_c8.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HypothesesDet
import Theorems.hex_9b.hex_d5.Thm_GlobalTheory_Published_TemperedComplex_isIndModel_self
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_LeviFactor_glPart_le
import Theorems.hex_ed.hex_3e.Thm_GlobalTheory_Published_TemperedSub_isIndModel_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.LeviFactor GlobalTheory.FlagMeas.Model
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.TemperedComplex
variable {n a : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.Published.TemperedComplex
theorem _root_.solution {W : Flag n a} (hW : IsIsoFlag ε (fun _ => 1) W)
    {π : Matrix (Fin n) (Fin n) ℂ → (ℂ →L[ℂ] ℂ)} (hπ : IsURepOn (mats (glPart ε W)) π) :
    ∃ (χ : Matrix (Fin n) (Fin n) ℂ → (ℂ →L[ℂ] ℂ)) (y : Fin a → ℝ),
      IsURepOn (mats (leviOne ε W ⊓ glPart ε W)) χ ∧
      ∀ μ : Measure ↥(KG ε ⊓ glPart ε W), μ.IsHaarMeasure → IsProbabilityMeasure μ →
        ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
          (ρ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X))
          (ι : indFun (glPart ε W) (fun _ => 1) W χ (fun l => Complex.I * y l) →ₗ[ℂ] X),
          IsIndModel (glPart ε W) (KG ε ⊓ glPart ε W) μ _ ρ ι ∧
          ∃ T : ℂ →ₗᵢ[ℂ] X, ∀ g ∈ glPart ε W, ∀ v, T (π (uMat g) v) = ρ (uMat g) (T v) := by
  refine ⟨π, 0, by rwa [inf_eq_right.2 (glPart_le W)], fun μ _ _ => ⟨ℂ, _, _, inferInstance, π, _,
    isIndModel_self hW (fun _ => le_rfl) hπ _ μ, LinearIsometry.id, fun _ _ _ => rfl⟩⟩
end GlobalTheory.Published.TemperedComplex
