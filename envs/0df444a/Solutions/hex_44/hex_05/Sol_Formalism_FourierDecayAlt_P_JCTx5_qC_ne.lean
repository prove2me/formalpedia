-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.qC_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:56:11.110788+00:00
-- url     : https://prove2.me/submissions/be6f97dd-4b54-4b23-b3a3-0a0eb5bb6697

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_18.hex_e5.Thm_Formalism_FourierDecayAlt_P_JCTx5_cut_facts
import Theorems.hex_7a.hex_8b.Thm_Formalism_FourierDecayAlt_P_JCTx5_gap4
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.JCTx5
theorem _root_.solution (hOK : P.OK) (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ P.k) (y : ℝ) (hy : I.OnCut P.u P.u' l y)
    (e : ℝ) (he1 : -1 ≤ e) (he2 : e ≤ 0) : M.qC P ((y + e : ℝ) : ℂ) ≠ 0 := by
  have hg4 := gap4 P hOK
  obtain ⟨_, hT, hT', _, _, _⟩ := hOK
  unfold M.qC
  refine mul_ne_zero ?_ ?_
  · have h1 : (P.T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have h2 : (P.T' : ℂ) ≠ 0 := by exact_mod_cast hT'.ne'
    exact neg_ne_zero.mpr (mul_ne_zero h1 h2)
  · rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_Icc] at hi
    have key : y + e + 1 / 2 + P.u i ≠ 0 ∧ y + e + 1 / 2 + P.u' i ≠ 0 := by
      unfold I.OnCut at hy
      rcases hy with hy | hy
      · exact (cut_facts P.u P.u' P.k l hl1 hlk hg4 y hy).2 i hi.1 hi.2 e he1 he2
      · have h3 := (cut_facts P.u' P.u P.k l hl1 hlk
          (fun j hj1 hj2 => ⟨(hg4 j hj1 hj2).2.1, (hg4 j hj1 hj2).1, (hg4 j hj1 hj2).2.2.2, (hg4 j hj1 hj2).2.2.1⟩)
          y hy).2 i hi.1 hi.2 e he1 he2
        exact ⟨h3.2, h3.1⟩
    refine mul_ne_zero ?_ ?_
    · intro h0
      apply key.1
      first
        | exact_mod_cast h0
        | (have h1 := congrArg Complex.re h0
           simp at h1
           linarith)
    · intro h0
      apply key.2
      first
        | exact_mod_cast h0
        | (have h1 := congrArg Complex.re h0
           simp at h1
           linarith)
end Formalism.FourierDecayAlt.P.JCTx5
