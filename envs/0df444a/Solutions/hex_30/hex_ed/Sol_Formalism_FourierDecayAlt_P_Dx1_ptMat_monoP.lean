-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.ptMat_monoP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:11:42.849635+00:00
-- url     : https://prove2.me/submissions/ecc87284-691d-4c60-92d1-93c7d06c55af

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_cf.hex_dd.Thm_Formalism_FourierDecayAlt_P_Dx1_entry_spec
import Theorems.hex_68.hex_65.Thm_Formalism_FourierDecayAlt_P_Dx1_ptPerm_val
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
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution (p : C.LPt) : ptMat p = C2.monoP (ptPerm p) (ptDiag p) := by
  ext i a
  simp only [ptMat, ptMatN, C2.monoP, Matrix.of_apply, ptDiag]
  rw [entry_spec p i a i.2 a.2]
  by_cases h : i = ptPerm p a
  · rw [if_pos h, if_pos (by rw [h, ptPerm_val])]
  · rw [if_neg h, if_neg (fun h' => h (Fin.ext (by rw [h', ptPerm_val])))]
end Formalism.FourierDecayAlt.P.Dx1
