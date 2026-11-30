-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.curvNumStatement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:24:31.766082+00:00
-- url     : https://prove2.me/submissions/41e357d1-0477-482a-be04-8a2db60aa8b3

import Definitions.hex_87.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpolationModelInequalities
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_18.hex_6f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_CurvatureStatementHolds
import Definitions.hex_c5.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CurvNumStatementPf
import Theorems.hex_07.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_coefR_nonneg
import Theorems.hex_f7.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_affine_nonneg
import Theorems.hex_f9.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_curvature_statement_holds
import Theorems.hex_f6.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_levi_formula
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_d8.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantNormalForms_exists_normal_frame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf ReciprocityTheory.L2DbarEstimates Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution : CurvNumStatement (E := E) := by
  intro r X L de Fp T rr η hη hrr hT hL hLde hdom
  refine ⟨fun x0 _ z hz ξ hξ => (curvature_statement_holds r X L x0 z hz).2 hL ξ hξ,
    fun x0 _ z hz ξ hξ => (curvature_statement_holds r X (2 • L - de) x0 z hz).2 hLde ξ hξ, ?_⟩
  intro t ht htT x0 _ z hz ξ
  obtain ⟨b, hb, hgr⟩ := MajorantNormalForms.exists_normal_frame X hz
  have hgram : ∀ τ, gram τ.1 X.Gm (mat (rmul (cpt X x0 z) b) τ) =
      diagonal fun a : Fin r => ((sgn X.p0 (a : ℕ) : ℝ) : ℂ) := fun τ => (hgr τ).1
  set v : X.Ψ → Fin r → ℝ := fun τ a =>
    ((Fp - kapW X - nd X • L) τ a : ℝ) - t * (rr / 2) * (de τ a : ℝ) - 2 * η * (L τ a : ℝ) with hv

  have ht1 : t ≤ 2 * T / rr := by rw [le_div_iff₀ hrr]; linarith
  have hv0 := hdom 0 (by simp)
  have hv1 := hdom (2 * T / rr) (by simp)
  have hvt : IsDominantR X v := by
    intro τ
    obtain ⟨a0, b0, c0⟩ := hv0 τ
    obtain ⟨a1, b1, c1⟩ := hv1 τ
    have gen : ∀ i j : Fin r,
        (fun τ a => ((Fp - kapW X - nd X • L) τ a : ℝ) - 0 * (rr / 2) * (de τ a : ℝ) - 2 * η * (L τ a : ℝ)) τ j ≤
          (fun τ a => ((Fp - kapW X - nd X • L) τ a : ℝ) - 0 * (rr / 2) * (de τ a : ℝ) - 2 * η * (L τ a : ℝ)) τ i →
        (fun τ a => ((Fp - kapW X - nd X • L) τ a : ℝ) - 2 * T / rr * (rr / 2) * (de τ a : ℝ) -
          2 * η * (L τ a : ℝ)) τ j ≤
          (fun τ a => ((Fp - kapW X - nd X • L) τ a : ℝ) - 2 * T / rr * (rr / 2) * (de τ a : ℝ) -
            2 * η * (L τ a : ℝ)) τ i → v τ j ≤ v τ i := by
      intro i j e0 e1
      simp only at e0 e1
      simp only [hv]
      have h := affine_nonneg
        ((((Fp - kapW X - nd X • L) τ i : ℝ) - 2 * η * (L τ i : ℝ)) -
          (((Fp - kapW X - nd X • L) τ j : ℝ) - 2 * η * (L τ j : ℝ)))
        (-(rr / 2) * ((de τ i : ℝ) - de τ j)) t (2 * T / rr) (by linarith) (by linarith) ht ht1
      linarith
    exact ⟨fun i j hij hj => gen i j (a0 i j hij hj) (a1 i j hij hj),
      fun i j hi hij => gen i j (b0 i j hi hij) (b1 i j hi hij),
      fun i j hi hj => gen j i (c0 i j hi hj) (c1 i j hi hj)⟩
  unfold leviM phla
  rw [levi_formula X L x0 z hz b hb hgram ξ, levi_formula X (Fp - kapW X - nd X • L) x0 z hz b hb hgram ξ,
    levi_formula X de x0 z hz b hb hgram ξ]
  rw [← sub_nonneg]
  have key : (∑ τ, ∑ a : Fin r, ∑ j : Fin r, if (a : ℕ) < j then
        coef X (Fp - kapW X - nd X • L) τ a j * ‖Yd X b z (WithLp.toLp 2 ξ) τ j a‖ ^ 2 else 0) -
      t * (rr / 2) * (∑ τ, ∑ a : Fin r, ∑ j : Fin r, if (a : ℕ) < j then
        coef X de τ a j * ‖Yd X b z (WithLp.toLp 2 ξ) τ j a‖ ^ 2 else 0) -
      2 * η * (∑ τ, ∑ a : Fin r, ∑ j : Fin r, if (a : ℕ) < j then
        coef X L τ a j * ‖Yd X b z (WithLp.toLp 2 ξ) τ j a‖ ^ 2 else 0) =
      ∑ τ, ∑ a : Fin r, ∑ j : Fin r, if (a : ℕ) < j then
        coefR X v τ a j * ‖Yd X b z (WithLp.toLp 2 ξ) τ j a‖ ^ 2 else 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · unfold coef coefR; simp only [hv]; ring
    · ring
  have hnn : 0 ≤ ∑ τ, ∑ a : Fin r, ∑ j : Fin r, if (a : ℕ) < j then
      coefR X v τ a j * ‖Yd X b z (WithLp.toLp 2 ξ) τ j a‖ ^ 2 else 0 :=
    Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => by
      split_ifs with h
      · exact mul_nonneg (coefR_nonneg X v hvt τ a j h) (sq_nonneg _)
      · exact le_rfl
  linarith
end ReciprocityTheory.ChartRestriction.G.AR.Up
