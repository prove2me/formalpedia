-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.DerivRep.dA_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:32.865199+00:00
-- url     : https://prove2.me/submissions/1f9668ba-9ca5-4aa5-b043-7440cf2def53

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
import Theorems.hex_55.hex_c7.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_conj_skew
import Theorems.hex_b8.hex_30.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_eU_neg
import Theorems.hex_5d.hex_23.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_dA_conj
import Theorems.hex_67.hex_ba.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_dB_skew
import Theorems.hex_f3.hex_6c.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_ring_conj
import Theorems.hex_ac.hex_48.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_lin_conj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.DerivRep
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  (ρ : (Un n) →* (H →L[ℂ] H))
variable {ρ}
namespace GlobalTheory.CompanionTheory.RealCount.DerivRep
theorem _root_.solution (hρ : Continuous ρ) {X Y : (Mn n)} (hX : Xᴴ = -X) (hY : Yᴴ = -Y)
    (h : (X * Y - Y * X)ᴴ = -(X * Y - Y * X)) :
    dA ρ (X * Y - Y * X) h = dA ρ X hX * dA ρ Y hY - dA ρ Y hY * dA ρ X hX := by
  have : CompleteSpace H := FiniteDimensional.complete ℂ H
  have h1 := lin_conj (dB (ρ := ρ) hρ) X Y
  have h2 := ring_conj (dA ρ X hX) (dA ρ Y hY)
  have e : (fun s : ℝ => dB (ρ := ρ) hρ (NormedSpace.exp ((s : ℂ) • X) * Y * NormedSpace.exp ((s : ℂ) • (-X)))) =
      fun s : ℝ => NormedSpace.exp (s • dA ρ X hX) * dA ρ Y hY * NormedSpace.exp (s • (-dA ρ X hX)) := by
    funext s
    have hs : NormedSpace.exp ((s : ℂ) • (-X)) = star ((eU X hX s : (Un n)) : (Mn n)) := by
      have h3 : ((eU X hX s)⁻¹ : (Un n)).1 = star ((eU X hX s : (Un n)) : (Mn n)) := rfl
      rw [← h3, eU_neg]
      show _ = NormedSpace.exp (((-s : ℝ) : ℂ) • X)
      rw [Complex.ofReal_neg, neg_smul, smul_neg]
    have hk := conj_skew (eU X hX s) hY
    show dB hρ (((eU X hX s : (Un n)) : (Mn n)) * Y * NormedSpace.exp ((s : ℂ) • (-X))) = _
    rw [hs, dB_skew hρ hk, dA_conj hρ _ hY hk, eU_neg, rho_exp hρ, rho_exp hρ, smul_neg, neg_smul]
  rw [e] at h1
  rw [← dB_skew hρ h]
  exact h1.unique h2
end GlobalTheory.CompanionTheory.RealCount.DerivRep
