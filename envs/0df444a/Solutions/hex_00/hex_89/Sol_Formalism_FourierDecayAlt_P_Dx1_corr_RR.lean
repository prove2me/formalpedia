-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.corr_RR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:55:20.616472+00:00
-- url     : https://prove2.me/submissions/3e82afd7-d6f3-4486-89fa-1d4250f1c9db

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_f3.hex_13.Thm_Formalism_FourierDecayAlt_P_Dx1_corrA_mul
import Theorems.hex_2b.hex_ee.Thm_Formalism_FourierDecayAlt_P_Dx1_corrA_one
import Theorems.hex_3c.hex_d8.Thm_Formalism_FourierDecayAlt_P_Dx1_corr_TT
import Theorems.hex_28.hex_75.Thm_Formalism_FourierDecayAlt_P_Dx1_corr_ins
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
variable {X : Type} [AddCommGroup X] [Module ℂ X] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {A : Type} [Ring A] [Algebra ℂ A]
  (K : Submodule ℂ X) (res : X →ₗ[ℂ] Y) (φ : A →ₐ[ℂ] Module.End ℂ Y)
variable {S : Type} [Fintype S] [DecidableEq S]
variable [StarRing A]
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution (Qop : ℂ → Wd.M2 (Op X)) (QQ : ℂ → Wd.M2 A)
    (hQ : ∀ y a b, Corr K res φ (Qop y a b) (QQ y a b)) :
    ∀ w : List (Wd.Letter ℂ S), CorrA K res φ (RRop Qop w) (Wd.RRw QQ w) := by
  intro w
  induction w with
  | nil =>
    simp only [RRop, Wd.RRw]
    exact corrA_one K res φ
  | cons l w ih =>
    simp only [RRop, Wd.RRw]
    refine corrA_mul K res φ ih (corr_ins K res φ l.intersection_update_fsHerm_neg_one ?_)
    split_ifs
    · exact corr_TT K res φ Qop QQ hQ w l.pt
    · intro i j
      exact corr_TT K res φ Qop QQ hQ w l.pt j i
end Formalism.FourierDecayAlt.P.Dx1
