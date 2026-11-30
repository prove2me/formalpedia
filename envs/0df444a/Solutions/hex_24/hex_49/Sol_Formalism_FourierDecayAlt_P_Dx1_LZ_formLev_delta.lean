-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.formLev_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:12:52.237168+00:00
-- url     : https://prove2.me/submissions/062308a5-0053-472b-a7f1-0c3129674541

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_e2.hex_06.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_RRop
import Theorems.hex_cf.hex_26.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_beta_zero_right
import Theorems.hex_eb.hex_0d.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_QQlev
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (T : LevTower k r Wp Wq) (s : ℂ) (h0 : 0 < r + 1) (w : List C.Letter)
    (x : Wd.Ix (Fin w.length) → B.Mat k (r - ((⟨0, h0⟩ : Fin (r + 1)) : ℕ)) → (Wq →L[ℂ] Wp))
    (F : B.Mat k r → (Wq →L[ℂ] Wp)) (hx : ∀ a, x a = if a = Wd.e1 then F else 0) :
    formLev T s ⟨0, h0⟩ w x x = B.beta T.base (ap (RRlev T s ⟨0, h0⟩ w Wd.e1 Wd.e1) F) F := by
  unfold formLev
  rw [Finset.sum_eq_single Wd.e1]
  · have hact : actOp (RRlev T s ⟨0, h0⟩ w) x Wd.e1 = ap (RRlev T s ⟨0, h0⟩ w Wd.e1 Wd.e1) F := by
      unfold actOp
      rw [Finset.sum_eq_single Wd.e1]
      · rw [hx, if_pos rfl]
      · intro b _ hb
        rw [hx, if_neg hb]
        exact z0_RRop (fun Y a b => z0_QQlev T s _ Y a b) _ _ _
      · simp
    rw [hact, hx, if_pos rfl]
    rfl
  · intro a _ ha
    rw [hx a, if_neg ha]
    exact beta_zero_right _ _
  · simp
end Formalism.FourierDecayAlt.P.Dx1.LZ
