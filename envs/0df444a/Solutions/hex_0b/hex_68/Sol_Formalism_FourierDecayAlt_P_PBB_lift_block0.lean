-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.lift_block0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:23:02.237187+00:00
-- url     : https://prove2.me/submissions/1fff13d1-ba4b-4b55-afc3-f955eb35f35d

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Theorems.hex_e6.hex_bb.Thm_Formalism_FourierDecayAlt_P_PBB_psd_congr
import Theorems.hex_ed.hex_1f.Thm_Formalism_FourierDecayAlt_P_PBB_gN_psd
import Theorems.hex_be.hex_13.Thm_Formalism_FourierDecayAlt_P_B1_decay
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_bc.hex_ae.Thm_Formalism_FourierDecayAlt_P_Dx1_psd_pull
import Theorems.hex_67.hex_9c.Thm_Formalism_FourierDecayAlt_P_JCx1_decay_psd_pull
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Jx7_psd_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBB
open Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBB
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hpos : C.ThmPPos S) (v : Fin S.f) (ε : ℝ) (hε : 0 < ε) (j : ℕ)
    (hj : j ≤ S.G.r + 1) (w : S.W) (Y : Finset (TB.Pt E)) (P P' : TB.Pt E → C.LPt) :
    KB.BlockPSD Y Y (fun p q => KB.gN S v ε j (w.1 v) (P p) (P q))
      (fun p q => KB.gN S v ε j (w.1 v) (P p) (P' q)) (fun p q => KB.gN S v ε j (w.1 v) (P' p) (P' q)) := by
  let G : TB.Pt E ⊕ TB.Pt E → C.LPt := Sum.elim P P'
  have hZ := gN_psd S hpos v ε hε j hj w ((Y.disjSum Y).image G)
  have hpull := Formalism.FourierDecayAlt.P.JCx1.decay.psd_pull _ _ hZ (Y.disjSum Y) G
    (fun x hx => Finset.mem_image_of_mem G hx)
  unfold KB.BlockPSD
  refine psd_congr _ _ _ (fun x hx y hy => ?_) hpull
  rcases x with p | p <;> rcases y with q | q
  · rfl
  · rfl
  · have hp : G (.inr p) ∈ (Y.disjSum Y).image G := Finset.mem_image_of_mem G hx
    have hq : G (.inl q) ∈ (Y.disjSum Y).image G := Finset.mem_image_of_mem G hy
    have := hZ.1.apply (⟨G (.inr p), hp⟩ : (Y.disjSum Y).image G) (⟨G (.inl q), hq⟩ : (Y.disjSum Y).image G)
    simp only [Matrix.of_apply] at this
    exact this.symm
  · rfl
end Formalism.FourierDecayAlt.P.PBB
