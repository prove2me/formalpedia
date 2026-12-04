-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.node_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:43:24.827319+00:00
-- url     : https://prove2.me/submissions/c693f84f-904b-4d99-98d5-c2804bc1f0c3

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_21.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelOneWordEstimate
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_f5.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealWeightedForms
import Definitions.hex_de.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupremumAIsMajorant
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Definitions.hex_64.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleAtOfAdmissibleList
import Definitions.hex_23.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCutInside
import Definitions.hex_e0.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutIntervalLong
import Theorems.hex_53.hex_0c.Thm_P2M_Formalism_FourierDecayAlt_P_PBL_ntop_eq_N__9934c2b8d9c4
import Theorems.hex_66.hex_31.Thm_Formalism_FourierDecayAlt_P_PBL_cutI_eq
import Theorems.hex_07.hex_95.Thm_Formalism_FourierDecayAlt_P_PBL_qC_re
import Theorems.hex_8a.hex_d1.Thm_Formalism_FourierDecayAlt_P_PBL_q_pos_cut
import Theorems.hex_fd.hex_a7.Thm_Formalism_FourierDecayAlt_P_PBL_core_le_supA
import Theorems.hex_4e.hex_49.Thm_Formalism_FourierDecayAlt_P_PBL_node_far
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_57.hex_fc.Thm_Formalism_FourierDecayAlt_P_PBD_level_one_word_estimate
import Theorems.hex_91.hex_35.Thm_Formalism_FourierDecayAlt_P_PBF_qC_ofReal
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_fc.hex_4e.Thm_Formalism_FourierDecayAlt_P_RealWeightedForms_qwOfReal
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt NumberField Finset
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
  {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution (hB : KB.IsLeadingFormSetting Cb Cc S p f χ A₀) (v : Fin S.f) (a : List C.Letter) (ha : D.AdmAt S v a)
    (haN : a.length ≤ S.Ntop) (y : ℝ) (one : Bool)
    (hy : (one = false ∧ ∃ a', a.length < a' ∧ a' ≤ S.Ntop ∧ y ∈ S.grid v a') ∨
      (one = true ∧ y ∈ S.grid1 v ∧ ∀ x ∈ a, PBD.Sep (true, y) x)) :
    0 < (Wd.qw (M.qC (D.parOf S v)) (D.positionted a) (y : ℂ)).re ∧
      |S.P v y * S.P v (y + 1)| / (Wd.qw (M.qC (D.parOf S v)) (D.positionted a) (y : ℂ)).re ≤
        (Real.exp 1 * J.supA S.G S.de S.de' S.T S.T' S.l one (S.pl v)) ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hG, -⟩ := id hB
  have hcut : y ∈ (S.G.place (S.pl v)).cutI S.l := by
    refine ((hG v).2.2.2.2.2 y ?_).1
    rcases hy with ⟨-, a', -, -, h⟩ | ⟨-, h, -⟩
    · exact Or.inl ⟨a', h⟩
    · exact Or.inr h
  have hyc : y ∈ Set.Icc (S.cutLo v) (S.cutHi v) := by
    rw [← cutI_eq]
    exact hcut
  have hqpos := q_pos_cut hB v y hyc
  have hreal : ∀ l ∈ D.positionted a, l.pt.im = 0 := by
    intro l hl
    simp only [D.positionted, List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl
    simp
  have hqim : (M.qC (D.parOf S v) (y : ℂ)).im = 0 := by
    rw [PBF.qC_ofReal, Complex.ofReal_im]
  have hconv := RealWeightedForms.qwOfReal (Fin a.length) (M.qC (D.parOf S v)) (D.positionted a) y hqim hreal
  have h8 : 8 ≤ S.Ntop := by
    unfold C.HidaSetting.Ntop C.Kst
    omega
  have hlen : ((D.positionted a).map fun l => (⟨l.plus, l.intersection_update_fsHerm_neg_one, l.pt.re⟩ : Wd.Letter ℝ (Fin a.length))).length
      ≤ S.Ntop := by
    simpa [D.positionted] using haN
  have hdl : (S.Ntop : ℝ) ^ 2 / 8 ≤ (if one then (S.Ntop : ℝ) ^ 2 / 8 else (S.Ntop : ℝ) ^ 2 + 1) := by
    split_ifs <;> linarith [sq_nonneg (S.Ntop : ℝ)]
  have hlet : ∀ l ∈ (D.positionted a).map fun l => (⟨l.plus, l.intersection_update_fsHerm_neg_one, l.pt.re⟩ : Wd.Letter ℝ (Fin a.length)),
      if l.plus then (if one then (S.Ntop : ℝ) ^ 2 / 8 else (S.Ntop : ℝ) ^ 2 + 1) ≤ |y - l.pt| else
        (if one then (S.Ntop : ℝ) ^ 2 / 8 else (S.Ntop : ℝ) ^ 2 + 1) ≤ |y - l.pt| ∧
          (if one then (S.Ntop : ℝ) ^ 2 / 8 else (S.Ntop : ℝ) ^ 2 + 1) ≤ |y - (l.pt - 1)| := by
    intro l hl
    simp only [List.mem_map, D.positionted, List.mem_ofFn] at hl
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hl
    have hz : a.get i ∈ a := List.get_mem a i
    have hf := node_far hB v a ha y one hy (a.get i) hz
    simp only [Complex.ofReal_re]
    generalize a.get i = z at hf
    obtain ⟨b, t⟩ := z
    cases b
    · simp only [PBD.nodeOf, Bool.false_eq_true, ↓reduceIte, sub_add_cancel] at hf ⊢
      exact ⟨hf.2, hf.1⟩
    · simp only [PBD.nodeOf, ↓reduceIte] at hf ⊢
      exact hf.1
  have hq8 := PBD.level_one_word_estimate (Fin a.length) (fun t : ℝ => (M.qC (D.parOf S v) (t : ℂ)).re)
    ((D.positionted a).map fun l => (⟨l.plus, l.intersection_update_fsHerm_neg_one, l.pt.re⟩ : Wd.Letter ℝ (Fin a.length))) S.Ntop
    (if one then (S.Ntop : ℝ) ^ 2 / 8 else (S.Ntop : ℝ) ^ 2 + 1) y h8 hlen hdl hlet hqpos.ne'
  obtain ⟨hlo, -⟩ := hq8
  rw [hconv, Complex.ofReal_re]
  generalize Wd.qw (fun t : ℝ => (M.qC (D.parOf S v) (t : ℂ)).re)
    ((D.positionted a).map fun l => (⟨l.plus, l.intersection_update_fsHerm_neg_one, l.pt.re⟩ : Wd.Letter ℝ (Fin a.length))) y = Q at hlo ⊢
  have hlo' : Real.exp (-2) * (M.qC (D.parOf S v) (y : ℂ)).re ≤ Q := by
    have := (le_div_iff₀ hqpos).mp hlo
    linarith
  have hpos : 0 < Real.exp (-2) * (M.qC (D.parOf S v) (y : ℂ)).re := mul_pos (Real.exp_pos _) hqpos
  refine ⟨lt_of_lt_of_le hpos hlo', ?_⟩
  have hmem1 : if one then y ∈ (S.G.place (S.pl v)).cutIntervalLong S.l S.G.N else y ∈ (S.G.place (S.pl v)).cutI S.l := by
    rcases hy with ⟨rfl, -⟩ | ⟨rfl, h1, -⟩
    · rw [if_neg (by decide)]
      exact hcut
    · rw [if_pos rfl, ← ntop_eq_N' S]
      exact ((hG v).2.2.1 y h1).1
  have hcore := core_le_supA hB v one y hmem1
  have hc0 : 0 ≤ (S.G.place (S.pl v)).core S.de S.de' S.T S.T' y := Real.sqrt_nonneg _
  have hqR := qC_re S v y
  have hcsq : ((S.G.place (S.pl v)).core S.de S.de' S.T S.T' y) ^ 2 =
      |S.P v y * S.P v (y + 1)| / (M.qC (D.parOf S v) (y : ℂ)).re := by
    unfold Sz.Cfg.core
    rw [Real.sq_sqrt (abs_nonneg _), abs_div, hqR, abs_of_pos (a := (S.G.place (S.pl v)).q S.de S.de' S.T S.T' y) (by rw [← hqR]; exact hqpos)]
    rfl
  have hne : (M.qC (D.parOf S v) (y : ℂ)).re ≠ 0 := hqpos.ne'
  calc |S.P v y * S.P v (y + 1)| / Q
      ≤ |S.P v y * S.P v (y + 1)| / (Real.exp (-2) * (M.qC (D.parOf S v) (y : ℂ)).re) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hpos hlo'
    _ = Real.exp 2 * (|S.P v y * S.P v (y + 1)| / (M.qC (D.parOf S v) (y : ℂ)).re) := by
        rw [Real.exp_neg]
        field_simp
    _ = Real.exp 2 * ((S.G.place (S.pl v)).core S.de S.de' S.T S.T' y) ^ 2 := by rw [hcsq]
    _ ≤ Real.exp 2 * (J.supA S.G S.de S.de' S.T S.T' S.l one (S.pl v)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hcore 2) (Real.exp_pos 2).le
    _ = (Real.exp 1 * J.supA S.G S.de S.de' S.T S.T' S.l one (S.pl v)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        norm_num
end Formalism.FourierDecayAlt.P.PBL
