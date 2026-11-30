-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.corr_ins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:12:58.701544+00:00
-- url     : https://prove2.me/submissions/6ec74c9b-e689-4f1a-b3da-dff7f0979836

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_f3.hex_13.Thm_Formalism_FourierDecayAlt_P_Dx1_corrA_mul
import Theorems.hex_de.hex_76.Thm_Formalism_FourierDecayAlt_P_Dx1_corrA_sum
import Theorems.hex_fe.hex_fb.Thm_Formalism_FourierDecayAlt_P_Dx1_corrA_map
import Theorems.hex_69.hex_47.Thm_Formalism_FourierDecayAlt_P_Dx1_eU_map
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
theorem _root_.solution (a : S) {M : Wd.M2 (Wd.SlopeTestRemainingChoices S (Op X))} {N : Wd.M2 (Wd.SlopeTestRemainingChoices S A)} (h : CorrM K res φ M N) :
    CorrA K res φ (insOp a M) (Wd.ins a N) := by
  simp only [insOp, Wd.ins]
  refine corrA_sum K res φ _ _ _ fun i _ => corrA_sum K res φ _ _ _ fun j _ => ?_
  rw [eU_map (A := A)]
  exact corrA_mul K res φ (corrA_map K res φ _) (h i j)
end Formalism.FourierDecayAlt.P.Dx1
