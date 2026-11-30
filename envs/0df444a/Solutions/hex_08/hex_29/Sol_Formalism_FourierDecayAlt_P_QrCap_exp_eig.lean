-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.exp_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:41:47.197051+00:00
-- url     : https://prove2.me/submissions/76163d9d-f936-476c-ae85-36d542a1e6a5

import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_48.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowKAllPos
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (A : W →L[ℂ] W) (μ : ℂ)
    (x : W) (hx : A x = μ • x) : NormedSpace.exp A x = Complex.exp μ • x := by
  have hpow : ∀ n : ℕ, (A ^ n) x = μ ^ n • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      show (A ^ n) (A x) = _
      rw [hx, map_smul, ih, smul_smul, pow_succ, mul_comm]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ (𝔸 := W →L[ℂ] W), NormedSpace.exp_eq_tsum ℂ (𝔸 := ℂ)]
  simp only
  have h := (ContinuousLinearMap.apply ℂ W x).map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) A)
  simp only [ContinuousLinearMap.apply_apply] at h
  rw [h]
  simp only [_root_.smul_apply, hpow, smul_smul]
  rw [← (NormedSpace.expSeries_summable' (𝕂 := ℂ) μ).tsum_smul_const x]
  simp only [smul_eq_mul]
end Formalism.FourierDecayAlt.P.QrCap
