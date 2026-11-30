-- Prove2me | solution 1 for GlobalTheory.intertwiner_dOp_of_stabiliser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:01:41.245789+00:00
-- url     : https://prove2.me/submissions/2c377ff9-a16c-4bc0-8dbc-7b9ac31e1cf5

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_38.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntertwinerDOpOfStabiliser
import Theorems.hex_0d.hex_14.Thm_Formalism_FourierDecayAlt_P_QrD_dOp_hasDeriv
import Theorems.hex_e2.hex_9e.Thm_Formalism_FourierDecayAlt_P_QrD_exp_uw
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d7.hex_09.Thm_Formalism_FourierDecayAlt_P_Qx2_exp_fix
import Theorems.hex_96.hex_9b.Thm_Formalism_FourierDecayAlt_P_Qx3_exp_fix
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_24.hex_0d.Thm_Formalism_FourierDecayAlt_Q_EabLie_exp_fix
import Theorems.hex_9c.hex_03.Thm_Formalism_FourierDecayAlt_Q_TInvW_exp_fix
import Theorems.hex_ea.hex_66.Thm_Formalism_FourierDecayAlt_Q_TPresLie_exp_fix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
    [FiniteDimensional ℂ V₁] {V₂ : Type} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    [FiniteDimensional ℂ V₂] {k r : ℕ} {z e : Fin (2 * r + k + 1) → ℂ}
    {π₁ : Mx k r → (V₁ →L[ℂ] V₁)} {π₂ : Mx k r → (V₂ →L[ℂ] V₂)} (T : V₁ →L[ℂ] V₂)
    (h₁ : IsRepW k r z π₁) (h₂ : IsRepW k r z π₂)
    (hT : ∀ h ∈ UWset k r z, h *ᵥ e = e → ∀ v, T (π₁ h v) = π₂ h (T v))
    {X : Mx k r} (hX : InLieW k r z X) (he : X *ᵥ e = 0) (v : V₁) :
    T (dOp π₁ X v) = dOp π₂ X (T v) := by
  have d₁ := dOp_hasDeriv h₁.1 h₁.2 hX
  have d₂ := dOp_hasDeriv h₂.1 h₂.2 hX
  have e₁ := ((T.comp (ContinuousLinearMap.apply ℂ V₁ v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) d₁
  have e₂ := ((ContinuousLinearMap.apply ℂ V₂ (T v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) d₂
  have hf : (((T.comp (ContinuousLinearMap.apply ℂ V₁ v)).restrictScalars ℝ) ∘
      fun t : ℝ => π₁ (NormedSpace.exp ((t : ℂ) • X))) =
      (((ContinuousLinearMap.apply ℂ V₂ (T v)).restrictScalars ℝ) ∘
      fun t : ℝ => π₂ (NormedSpace.exp ((t : ℂ) • X))) := by
    funext t
    exact hT _ (exp_uw hX t) (Qx8.exp_fix he t) v
  rw [hf] at e₁
  exact e₁.unique e₂
end GlobalTheory
