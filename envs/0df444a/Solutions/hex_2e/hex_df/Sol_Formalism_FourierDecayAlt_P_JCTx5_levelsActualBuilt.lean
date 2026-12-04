-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.levelsActualBuilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:11:06.402155+00:00
-- url     : https://prove2.me/submissions/f1766c65-337e-468b-aa05-b0233f2812b5

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_f9.hex_22.Thm_Formalism_FourierDecayAlt_P_JCTx5_isPlace_lev
import Theorems.hex_57.hex_58.Thm_Formalism_FourierDecayAlt_P_JCTx5_exists_haar_level_zero
import Theorems.hex_d4.hex_f1.Thm_Formalism_FourierDecayAlt_P_JCTx5_haar_glev
import Theorems.hex_d7.hex_23.Thm_Formalism_FourierDecayAlt_P_JCTx5_wordOK_of
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_da.hex_c0.Thm_Formalism_FourierDecayAlt_P_actual_operators_exist
import Theorems.hex_b6.hex_49.Thm_Formalism_FourierDecayAlt_P_level_start_actual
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
namespace Formalism.FourierDecayAlt.P.JCTx5
theorem _root_.solution : Formalism.FourierDecayAlt.JCT.LevelsActualBuilt := by
  refine ⟨0, ?_⟩
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S T f χ ν' m₀ top A₀ hP
  obtain ⟨_, _, _, hB, hl1, hlk, hG, _, _, _, _, _, hOn⟩ := hP
  intro v j
  have hPl0 := (hB.2 v).2.2.2.1
  have hPl := isPlace_lev (Formalism.FourierDecayAlt.D.parOf S v) (T v) j hPl0
  obtain ⟨X⟩ := Formalism.FourierDecayAlt.P.actual_operators_exist _ _ _ _ _ _ _ hPl
  obtain ⟨L, st, h1, h2, h3, h4, h5, h6⟩ := Formalism.FourierDecayAlt.P.level_start_actual _ _ _ _ _ _ _ hPl X (S.l + 1)
  obtain ⟨μ0, hμ0⟩ := exists_haar_level_zero (Nat.sub_self S.G.r) ((T v).bs S.G.r)
  refine ⟨X, μ0.map (embL S.G.k (S.G.r - j)), L, st, ⟨hPl, haar_glev μ0 hμ0, h1, h2, h3, h4, h5, h6⟩, ?_⟩
  intro w hw
  obtain ⟨W, rfl⟩ := hw
  obtain ⟨-, -, -, -, -, h6G⟩ := hG v
  refine wordOK_of _ _ _ _ _ st (S.l + 1) hPl.1 (by omega) (by change S.l + 1 ≤ S.G.k; omega) h3 h4 (W.1 v) (fun a => ?_) (fun a b hab => ?_)
  · have hn := W.2.1.1 v a.val a.isLt
    have hin : ∀ y, y ∈ S.grid v ((W.1 v).length - a.val) ∪ S.grid1 v →
        y ∈ (S.G.place (S.pl v)).cutI S.l ∧ y + 1 ∈ (S.G.place (S.pl v)).cutI S.l := by
      intro y hy
      rcases Finset.mem_union.1 hy with h | h
      · exact ⟨(h6G y (Or.inl ⟨_, h⟩)).1, (h6G y (Or.inl ⟨_, h⟩)).2.1⟩
      · exact ⟨(h6G y (Or.inr h)).1, (h6G y (Or.inr h)).2.1⟩
    have hpt : ((W.1 v).get a).2 ∈ (S.G.place (S.pl v)).cutI S.l := by
      rw [List.get_eq_getElem]
      by_cases hp : ((W.1 v)[a.val]'a.isLt).1 = true
      · rw [if_pos hp] at hn
        exact (hin _ hn).1
      · rw [if_neg hp] at hn
        have := (hin _ hn).2
        simpa using this
    apply hOn v
    simp only [Formalism.FourierDecayAlt.Sz.Cfg.cutI, Set.mem_ofPred_eq] at hpt
    simp only [Formalism.FourierDecayAlt.C.HidaSetting.cutLo, Formalism.FourierDecayAlt.C.HidaSetting.cutHi, Set.mem_Icc]
    constructor <;> linarith [hpt.1, hpt.2]
  · have := W.2.1.2 v a.val b.val a.isLt b.isLt (fun h => hab (Fin.ext h)) 0 (by norm_num) (by norm_num)
    simpa [List.get_eq_getElem] using this
end Formalism.FourierDecayAlt.P.JCTx5
