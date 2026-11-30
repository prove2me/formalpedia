-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBB.rhs_eval2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:51:36.229727+00:00
-- url     : https://prove2.me/submissions/785a16b8-d738-4257-b884-591efaae68f4

import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_46.hex_17.Thm_Formalism_FourierDecayAlt_P_PBB_prod_sum_words
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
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
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (ε : ℝ) (j : ℕ) (Y : Finset (TB.Pt E))
    (κ : TB.Pt E → TB.Pt E → ℂ) (n : ℕ) (hn : n ≤ S.Ntop) (U : Fin S.f → Finset (List C.Letter))
    (θ : Fin S.f → List C.Letter → ℝ) (hU : ∀ v, KB.LocProb S v n (U v) (θ v)) (s : Fin S.f → ℝ)
    (P P' : Fin S.f → TB.Pt E → C.LPt) :
    (∑ h ∈ Y, ∑ h' ∈ Y, κ h h' * ∏ v, ((s v : ℂ) * ∑ a ∈ U v, (θ v a : ℂ) *
        KB.gN S v ε j a (P v h) (P' v h'))).re =
      (∏ v, s v) * ∑ w' ∈ S.base.Wb n, (∏ v, θ v (w'.1 v)) *
        ((∑ h ∈ Y, ∑ h' ∈ Y, κ h h' * ∏ v, S.gramLoc v ε j (w'.1 v) (P v h) (P' v h')) /
          (C.Word.size S.P w'.1 : ℂ)).re := by
  have e1 : ∀ h h' : TB.Pt E, ∏ v, ((s v : ℂ) * ∑ a ∈ U v, (θ v a : ℂ) * KB.gN S v ε j a (P v h) (P' v h')) =
      ((∏ v, s v : ℝ) : ℂ) * ∑ w' ∈ S.base.Wb n, ((∏ v, θ v (w'.1 v) : ℝ) : ℂ) *
        ((∏ v, S.gramLoc v ε j (w'.1 v) (P v h) (P' v h')) / (C.Word.size S.P w'.1 : ℂ)) := by
    intro h h'
    rw [Finset.prod_mul_distrib,
      ← prod_sum_words S n hn U θ hU (fun v a => KB.gN S v ε j a (P v h) (P' v h'))]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun w' _ => ?_
    congr 1
    simp only [KB.gN, Finset.prod_div_distrib]
    congr 1
    simp only [C.Word.size, C.HidaSetting.sizeAt, Complex.ofReal_prod]
  have e2 : ∑ h ∈ Y, ∑ h' ∈ Y, κ h h' * ∏ v, ((s v : ℂ) * ∑ a ∈ U v, (θ v a : ℂ) *
        KB.gN S v ε j a (P v h) (P' v h')) =
      ((∏ v, s v : ℝ) : ℂ) * ∑ w' ∈ S.base.Wb n, ((∏ v, θ v (w'.1 v) : ℝ) : ℂ) *
        ((∑ h ∈ Y, ∑ h' ∈ Y, κ h h' * ∏ v, S.gramLoc v ε j (w'.1 v) (P v h) (P' v h')) /
          (C.Word.size S.P w'.1 : ℂ)) := by
    rw [Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => by rw [e1 h h']]
    simp only [Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_congr rfl (fun h _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
    ring
  rw [e2, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Complex.re_ofReal_mul]
end Formalism.FourierDecayAlt.P.PBB
