-- Prove2me | solution 1 for GlobalTheory.RealInd.IsIndModel.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:24:58.550668+00:00
-- url     : https://prove2.me/submissions/267d50be-fb66-4fe1-960f-bd1132ec3e84

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsIsotropicFlagUnitaryOneOne
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Definitions.hex_e2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMapMulRightEqSmul
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_99.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocSizeBlocks
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.RealInd
variable {n a : ℕ}
variable (ε : Fin n → Bool)
variable {ε}
variable {V H H' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {S C : Subgroup (UJ ε)} {μ : Measure C}
  {F : Submodule ℂ (UJ ε → V)} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ι : F →ₗ[ℂ] H}
  {ρ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')} {ι' : F →ₗ[ℂ] H'}
namespace GlobalTheory.RealInd
namespace IsIndModel
theorem _root_.solution [CompleteSpace H] [CompleteSpace H'] (h : IsIndModel S C μ F ρ ι)
    (h' : IsIndModel S C μ F ρ' ι') (hR : ∀ f ∈ F, ∀ y ∈ S, (fun g => f (g * y)) ∈ F) :
    ∃ U : H ≃ₗᵢ[ℂ] H', (∀ f, U (ι f) = ι' f) ∧ ∀ g ∈ mats S, ∀ v, U (ρ g v) = ρ' g (U v) := by
  have hn : ∀ f, ‖ι' (LinearEquiv.refl ℂ F f)‖ = ‖ι f‖ := fun f =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((h'.norm_sq f).trans (h.norm_sq f).symm)
  have e := (LinearEquiv.refl ℂ F).extendOfIsometry_eq ι ι' h.dense h'.dense hn
  refine ⟨_, e, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ v
  refine h.dense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  rw [h.transl y hy f ⟨_, hR _ f.2 y hy⟩ fun _ => rfl, e, e]
  exact (h'.transl y hy _ _ fun _ => rfl).symm
end IsIndModel
end GlobalTheory.RealInd
