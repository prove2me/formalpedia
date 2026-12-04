-- Prove2me | solution 1 for GlobalTheory.Published.TemperedSub.conclusion_of_steps_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:30:35.018542+00:00
-- url     : https://prove2.me/submissions/42301b93-b0f4-4b1d-8c94-357d35e65979

import Mathlib
import Definitions.hex_25.hex_6e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentation
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclusionOfStepsOne
import Theorems.hex_ed.hex_3e.Thm_GlobalTheory_Published_TemperedSub_isIndModel_self
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_1a.hex_31.Thm_GlobalTheory_RealInd_IsIndModel_unique
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique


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
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.TemperedSub
variable {n a : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.Published.TemperedSub
theorem _root_.solution (D : Datum ε) (h : D.j = fun _ => 1) :
    ∃ (b : ℕ) (W' : Flag n b), IsIsoFlag ε (fun _ => 1) W' ∧ (∀ i, D.W i ∈ Set.range W') ∧
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
      (τ : Matrix (Fin n) (Fin n) ℂ → (U →L[ℂ] U)) (y : Fin b → ℝ), IsIrrTempered (leviOne ε W') τ ∧
      ∀ μ : Measure ↥(KG ε ⊓ D.M), μ.IsHaarMeasure → IsProbabilityMeasure μ →
        ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
          (ρ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X))
          (ι : indFun D.M (fun _ => 1) W' τ (fun l => Complex.I * y l) →ₗ[ℂ] X),
          IsIndModel D.M (KG ε ⊓ D.M) μ _ ρ ι →
          ∃ T : D.V →ₗᵢ[ℂ] X, ∀ m ∈ D.M, ∀ v, T (D.σ (uMat m) v) = ρ (uMat m) (T v) := by
  have hW : IsIsoFlag ε (fun _ => 1) D.W := h ▸ D.flag
  refine ⟨D.a, D.W, hW, fun i => ⟨i, rfl⟩, D.V, _, _, inferInstance, D.σ, 0, D.temp, fun μ _ _ X _ _ _ ρ ι hm => ?_⟩
  obtain ⟨U, -, hU⟩ := (isIndModel_self hW (fun _ => le_rfl) D.temp.2.2.1 _ μ).unique hm
    fun _ hf _ hy => indFun_mul_right hf hy
  exact ⟨U.toLinearIsometry, fun m hm v => hU _ ⟨m, hm, rfl⟩ v⟩
end GlobalTheory.Published.TemperedSub
