-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.corr_TT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:21:08.722186+00:00
-- url     : https://prove2.me/submissions/59ee352d-aecd-4b9e-a2e5-27a8825210b3

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_ce.hex_a0.Thm_Formalism_FourierDecayAlt_P_Dx1_corr_zero
import Theorems.hex_38.hex_9d.Thm_Formalism_FourierDecayAlt_P_Dx1_corrM_mul
import Theorems.hex_80.hex_55.Thm_Formalism_FourierDecayAlt_P_Dx1_corrM_scal
import Theorems.hex_78.hex_ae.Thm_Formalism_FourierDecayAlt_P_Dx1_Rh0_map
import Theorems.hex_04.hex_85.Thm_Formalism_FourierDecayAlt_P_Dx1_Rht0_map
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
    ∀ (w : List (Wd.Letter ℂ S)) (Y : ℂ), CorrM K res φ (TTop Qop w Y) (Wd.TTw QQ w Y) := by
  intro w
  induction w with
  | nil =>
    intro Y i j x y
    simp only [TTop, Wd.TTw, Wd.lift0, Wd.io, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · exact hQ Y i j
    · exact corr_zero K res φ
  | cons l w ih =>
    intro Y
    cases hl : l.plus
    · simp only [TTop, Wd.TTw, hl, Bool.false_eq_true, if_false]
      rw [Rht0_map (A := A)]
      exact corrM_mul K res φ (corrM_scal K res φ _) (ih Y)
    · simp only [TTop, Wd.TTw, hl, if_true]
      rw [Rh0_map (A := A)]
      exact corrM_mul K res φ (ih Y) (corrM_scal K res φ _)
end Formalism.FourierDecayAlt.P.Dx1
