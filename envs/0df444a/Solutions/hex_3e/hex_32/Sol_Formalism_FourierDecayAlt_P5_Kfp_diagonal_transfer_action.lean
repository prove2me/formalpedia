-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.Kfp.diagonal_transfer_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:49:16.586196+00:00
-- url     : https://prove2.me/submissions/9aa09fe2-5af4-4568-ae00-e8225c19dd15

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_01.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticFormTwoTwo_RadialDecompositionOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Theorems.hex_a6.hex_55.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_frame_sub
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx8_Dp_dom
import Theorems.hex_a8.hex_27.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_sub
import Theorems.hex_a2.hex_b0.Thm_Formalism_FourierDecayAlt_P_Qx8_slice_FF
import Theorems.hex_09.hex_9a.Thm_Formalism_FourierDecayAlt_P_capelli_two_by_two
import Theorems.hex_b0.hex_ef.Thm_Formalism_FourierDecayAlt_P_frame_general_linear
import Theorems.hex_62.hex_15.Thm_Formalism_FourierDecayAlt_P_right_type_action
import Theorems.hex_1b.hex_82.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_frame_sub
import Theorems.hex_fa.hex_dc.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_top_level_pointwise_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.Kfp
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)}
  {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P5.Kfp
theorem _root_.solution (X : ActualOps k r z z' π π') (hz : inWb k r z) (hz' : inWb k r z')
    (hπ'r : IsCRepOn (UWset k r z') π') (hπ'c : ContinuousOn π' (UWset k r z'))
    {c : Fin r → ℂ} {g : Mx k r} (hx : (c, g) ∈ DomR k r z z')
    (Bs : Fin (k - 1) → Fin (2 * r + k + 1) → ℂ) (hBs : IsFrameOf k r [g⁻¹ *ᵥ z, z'] Bs)
    (Y : ℂ) (Ψ : RadSp k r z z' π π') (v : Wq) :
    (((X.fn 5 * X.t Y 1 1) Ψ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g v =
      (Ψ : Fn k r (Wq →L[ℂ] Wp)) c g (qdet (EB π' Bs) (Y + ((k : ℂ) - 2) / 2) v) := by
  obtain ⟨hc, hg, hG⟩ := hx
  have hGG : GGl k r z z' g ≠ 0 := hG.ne'
  rw [Module.End.mul_apply, X.fn_apply 5 _ (c, g) ⟨hc, hg, hG⟩, X.t_apply Y 1 1 Ψ (c, g) ⟨hc, hg, hG⟩]
  have hF := Qx5.slice_FF hz hz' Ψ.2 hc
  have h := LieAlgebraWeightVectors.top_level_pointwise_identity capelli_two_by_two right_type_action hz hz' (Qx5.Dp_dom k r z z')
    hπ'r hπ'c hF ⟨hg, hG⟩ hGG Bs hBs Y v
  have hq := (frame_general_linear Wq k r (k - 1) z' π' Bs ⟨hπ'r, hπ'c⟩ (LieAlgebraWeightVectors.frame_sub hBs (by simp))).2
  rw [ContinuousLinearMap.smul_apply]
  erw [h]
  rw [← hq, smul_smul]
  have : (fnVal k r z z' 5 g) * (GGl k r z z' g : ℂ) = 1 := by
    simp only [fnVal]
    exact inv_mul_cancel₀ (by exact_mod_cast hGG)
  rw [this, one_smul]
end Formalism.FourierDecayAlt.P5.Kfp
