-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Asm.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:07:32.054968+00:00
-- url     : https://prove2.me/submissions/1b917910-5e71-4133-b281-e0c875ace32d

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_e3.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeBoundInBanachSpace
import Definitions.hex_f9.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetTopConvergence
import Definitions.hex_c9.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerAveragingInputOfSliceData
import Definitions.hex_85.hex_a2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AveragingVanishes
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Theorems.hex_fc.hex_e2.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptSize_append
import Theorems.hex_45.hex_b1.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptMatN_append
import Theorems.hex_c1.hex_52.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptMatN_long
import Theorems.hex_bc.hex_91.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptMatN_one
import Theorems.hex_9e.hex_ec.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_hMat_one_single
import Theorems.hex_2d.hex_6b.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_hMat_rev
import Theorems.hex_c6.hex_00.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptBlock_eq
import Theorems.hex_35.hex_3f.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptMatN_block
import Theorems.hex_70.hex_d4.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_exists_hMat
import Theorems.hex_33.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_phiTop_one
import Theorems.hex_e2.hex_07.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_germ_step
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_ac.hex_1b.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_ptSize_append
import Theorems.hex_4d.hex_d1.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_hMat_sigQ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Asm
namespace Formalism.FourierDecayAlt.P.PBJ.Asm
theorem _root_.solution (hFub : FubTop) (hFr : FreezeLast) (hOL : OmLongTop) (hOB : OmBlockTop) (β : ℂ) (hβ : β ≠ 0) :
    ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (Ψ : G.Mat n → V), KCls Ψ →
    (∀ d : Fin n → ℂ, (∀ a, d a ≠ 0) → U.PhiTop (p := n) (s := 0) β 1 d Ψ (fun x => x.elim0) = 0) →
    ∀ (a : C.LPt) (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ), D.IsLocPt a n → U.hMat σ d = D.ptMatN a n →
      U.PhiTop (p := n) (s := 0) β σ d Ψ (fun x => x.elim0) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ Ψ hΨ hbig

  have hone : ∀ (h : C.LPt) (c : ℂ) (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ), D.IsLocPt (h ++ [(1, c)]) n →
      U.hMat σ d = D.ptMatN (h ++ [(1, c)]) n → U.PhiTop (p := n) (s := 0) β σ d Ψ (fun x => x.elim0) = 0 := by
    intro h c σ d ha hM
    obtain ⟨hab, hsz⟩ := ha
    have hn : D.ptSize h + 1 = n := by rw [← hsz, ptSize_append]; simp [D.ptSize]
    subst hn
    have hc : c ≠ 0 := (hab (1, c) (by simp)).2
    have hh : ∀ b ∈ h, 1 ≤ b.1 ∧ b.2 ≠ 0 := fun b hb => hab b (List.mem_append_left _ hb)
    obtain ⟨σh, dh, hdh, hMh⟩ := exists_hMat h hh
    obtain ⟨Ψc, hΨc, hfr⟩ := hFr β (D.ptSize h) V Ψ hΨ c hc
    have hMb : U.hMat (1 : Equiv.Perm (Fin 1)) (fun _ => c) = D.ptMatN [(1, c)] (D.ptSize [(1, c)]) := by
      rw [hMat_one_single]; exact (ptMatN_one c).symm
    have hM' : U.hMat σ d = U.blk2 (U.hMat σh dh) 0 0 (U.hMat (1 : Equiv.Perm (Fin 1)) (fun _ => c)) := by
      rw [hM, hMh, hMb]; exact ptMatN_append h [(1, c)]
    rw [hFub β (D.ptSize h) 1 σ d σh dh 1 (fun _ => c) V Ψ hdh (fun _ => hc) hM' hΨ, phiTop_one]
    refine (hfr σh dh hdh).trans ?_
    refine ih (D.ptSize h) (by omega) V Ψc hΨc ?_ h σh dh ⟨hh, rfl⟩ hMh
    intro d' hd'
    have hsig : Fub.sigQ (1 : Equiv.Perm (Fin (D.ptSize h))) (1 : Equiv.Perm (Fin 1)) = 1 := by
      ext i; simp [Fub.sigQ]
    have hdQ : ∀ i : Fin (D.ptSize h + 1), Fub.dQ d' (fun _ : Fin 1 => c) i ≠ 0 := by
      intro i
      induction i using Fin.addCases with
      | left j => simp only [Fub.dQ, Fin.addCases_left]; exact hd' j
      | right j => simp only [Fub.dQ, Fin.addCases_right]; exact hc
    calc U.PhiTop (p := D.ptSize h) (s := 0) β 1 d' Ψc (fun x => x.elim0)
        = U.PhiTop (p := D.ptSize h) (s := 1) β 1 d' Ψ (fun _ _ => c) := (hfr 1 d' hd').symm
      _ = U.PhiTop (p := 1) (s := 0) β 1 (fun _ => c) (U.PhiTop (p := D.ptSize h) (s := 1) β 1 d' Ψ)
            (fun x => x.elim0) := (phiTop_one β 1 (fun _ => c) _).symm
      _ = U.PhiTop (p := D.ptSize h + 1) (s := 0) β (Fub.sigQ 1 1) (Fub.dQ d' (fun _ => c)) Ψ (fun x => x.elim0) :=
          (hFub β (D.ptSize h) 1 (Fub.sigQ 1 1) (Fub.dQ d' (fun _ => c)) 1 d' 1 (fun _ => c) V Ψ hd' (fun _ => hc)
            (Fub.hMat_sigQ 1 1 d' (fun _ => c)) hΨ).symm
      _ = 0 := by rw [hsig]; exact hbig _ hdQ
  intro a σ d ha hM
  rcases List.eq_nil_or_concat a with rfl | ⟨h, ⟨s, t⟩, rfl⟩
  · have hn : n = 0 := by have := ha.2; simp [D.ptSize] at this; omega
    subst hn
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ
    exact hbig d (fun i => i.elim0)
  · simp only [List.concat_eq_append] at ha hM
    obtain ⟨hab, hsz⟩ := ha
    have hs1 : 1 ≤ s := (hab (s, t) (by simp)).1
    have ht : t ≠ 0 := (hab (s, t) (by simp)).2
    rcases Nat.lt_or_ge s 2 with hs | hs
    · have : s = 1 := by omega
      subst this
      exact hone h t σ d ⟨hab, hsz⟩ hM
    · obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 + 1 := ⟨s - 2, by omega⟩
      have hn : D.ptSize h + (m + 1 + 1) = n := by rw [← hsz, ptSize_append]; simp [D.ptSize]
      subst hn
      have hh : ∀ b ∈ h, 1 ≤ b.1 ∧ b.2 ≠ 0 := fun b hb => hab b (List.mem_append_left _ hb)
      obtain ⟨σh, dh, hdh, hMh⟩ := exists_hMat h hh
      have hMb : U.hMat (Fin.revPerm : Equiv.Perm (Fin (m + 1 + 1))) (fun _ => t) =
          D.ptMatN [(m + 1 + 1, t)] (D.ptSize [(m + 1 + 1, t)]) := by
        rw [hMat_rev]; exact (ptMatN_long (m + 1 + 1) t).symm
      have hM' : U.hMat σ d = U.blk2 (U.hMat σh dh) 0 0 (U.hMat Fin.revPerm (fun _ => t)) := by
        rw [hM, hMh, hMb]; exact ptMatN_append h [(m + 1 + 1, t)]
      rw [hFub β (D.ptSize h) (m + 1 + 1) σ d σh dh Fin.revPerm (fun _ => t) V Ψ hdh (fun _ => ht) hM' hΨ]
      obtain ⟨κ, hκ, hL⟩ := hOL β hβ (m + 1)
      have hz := hL Fin.revPerm (fun _ => t) t V (U.PhiTop (p := D.ptSize h) (s := m + 1 + 1) β σh dh Ψ) ht
        (hMat_rev _ t)
      have h0 := germ_step β hβ (D.ptSize h) m σh dh hdh V Ψ hΨ ?_ t ht
      · rw [h0] at hz
        exact (smul_eq_zero.1 hz.symm).resolve_left hκ
      · intro t' c' ht' hc'
        obtain ⟨κB, _, hB⟩ := hOB β hβ (m + 1)
        have hbl : U.hMat (Fub.sigQ (Fin.revPerm : Equiv.Perm (Fin (m + 1))) (1 : Equiv.Perm (Fin 1)))
            (Fub.dQ (fun _ => t') (fun _ => c')) = G.ptBlock (m + 1) t' c' := by
          rw [Fub.hMat_sigQ, hMat_rev, hMat_one_single, ptBlock_eq]
        have hdb : ∀ i, Fub.dQ (fun _ : Fin (m + 1) => t') (fun _ : Fin 1 => c') i ≠ 0 := by
          intro i
          induction i using Fin.addCases with
          | left j => simp only [Fub.dQ, Fin.addCases_left]; exact ht'
          | right j => simp only [Fub.dQ, Fin.addCases_right]; exact hc'
        rw [hB _ _ t' c' V _ ht' hc' hbl,
          ← hFub β (D.ptSize h) (m + 1 + 1) _ _ σh dh _ _ V Ψ hdh hdb (Fub.hMat_sigQ _ _ _ _) hΨ]
        have hpt : U.hMat (Fub.sigQ σh (Fub.sigQ (Fin.revPerm : Equiv.Perm (Fin (m + 1))) (1 : Equiv.Perm (Fin 1))))
            (Fub.dQ dh (Fub.dQ (fun _ => t') (fun _ => c'))) =
            D.ptMatN ((h ++ [(m + 1, t')]) ++ [(1, c')]) (D.ptSize h + (m + 1 + 1)) := by
          rw [Fub.hMat_sigQ, hbl, hMh, ← ptMatN_block, List.append_assoc]
          exact (ptMatN_append h [(m + 1, t'), (1, c')]).symm
        rw [hone (h ++ [(m + 1, t')]) c' _ _ ⟨?_, ?_⟩ hpt, smul_zero]
        · intro b hb
          simp only [List.mem_append, List.mem_singleton] at hb
          rcases hb with (hb | rfl) | rfl
          · exact hh b hb
          · exact ⟨by omega, ht'⟩
          · exact ⟨le_rfl, hc'⟩
        · rw [ptSize_append, ptSize_append]; simp [D.ptSize]; omega
end Formalism.FourierDecayAlt.P.PBJ.Asm
