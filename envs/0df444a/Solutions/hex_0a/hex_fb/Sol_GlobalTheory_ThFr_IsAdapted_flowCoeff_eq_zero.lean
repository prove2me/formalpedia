-- Prove2me | solution 1 for GlobalTheory.ThFr.IsAdapted.flowCoeff_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:21:42.696164+00:00
-- url     : https://prove2.me/submissions/50f703fc-2bbd-4b65-bfda-f52acd90e0a5

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
import Theorems.hex_8e.hex_6e.Thm_GlobalTheory_ThFr_cuspNu_nonneg
import Theorems.hex_3c.hex_3c.Thm_GlobalTheory_ThFr_cuspNu_eq_zero_iff
import Theorems.hex_74.hex_eb.Thm_GlobalTheory_ThFr_IsAdapted_hMat_mulVec_part
import Theorems.hex_72.hex_5e.Thm_GlobalTheory_ThFr_IsAdapted_part_ne_zero
import Theorems.hex_6a.hex_2c.Thm_GlobalTheory_ThFr_IsAdapted_splitMat_mulVec_part
import Theorems.hex_63.hex_88.Thm_GlobalTheory_ThFr_analyticAt_splitTerm
import Theorems.hex_c2.hex_1d.Thm_GlobalTheory_ThFr_sum_letterDir_xVar
import Theorems.hex_55.hex_a3.Thm_GlobalTheory_ThFr_sum_letterDir_yVar
import Theorems.hex_5c.hex_ff.Thm_GlobalTheory_ThFr_splitTerm_add_single
import Theorems.hex_d7.hex_55.Thm_GlobalTheory_GaussGauge_polyDeriv_eq_zero_x_dir
import Theorems.hex_cf.hex_34.Thm_GlobalTheory_GaussGauge_polyDeriv_eq_zero_y_dir
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {q0 : ℕ} (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
  (idx : Fin g ≃ X.Ψ × Fin r)
variable {X bas} (hs : IsSympl X bas)
include hs
variable {ξ : Fin r → E} {S : Finset (Fin g)} (hA : IsAdapted X bas ξ S)
include hA
namespace GlobalTheory.ThFr
namespace IsAdapted
theorem _root_.solution (hξ : X.IsIso ξ) (n : ℕ) (a b : Fin n → Fin g → ℝ)
    {c : X.Ψ → Fin q0 → ℕ} {c' : X.Ψ → Fin X.p0 → ℕ} {P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)}
    (hP : P ∈ GaussGauge.minorSpan (Fin n) c c') {τ : X.Ψ}
    (hc : (∃ i : Fin q0, i.val + 1 = q0 ∧ 1 ≤ c τ i) ∨ ∃ i : Fin X.p0, i.val + 1 = X.p0 ∧ 1 ≤ c' τ i)
    {y : Frame X.Ψ r} (hy : y ∈ X.dom) (h : coper X y ξ = 0) {m : Fin n → Fin g → ℤ}
    (hm : (∑ k, cuspNu X bas ξ fun i => (m k i : ℝ) + a k i) τ = 0) :
    flowCoeff X hr bas idx n a b P y m = 0 := by
  rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun k _ => cuspNu_nonneg X bas ξ _ τ] at hm
  have h1 (k) := (cuspNu_eq_zero_iff X bas ξ _ τ).1 (hm k (Finset.mem_univ _))
  have h2 (k) := congrArg conj (h1 k)
  simp only [map_sum, map_mul, conj_ofReal, map_zero] at h2
  push_cast at h1 h2
  refine mul_eq_zero_of_right _ ?_
  rcases hc with ⟨i, hi, hc⟩ | ⟨i, hi, hc⟩
  · refine GaussGauge.polyDeriv_eq_zero_x_dir hP hi hc
      (v := fun i => per X y ξ (rowOf X hr (τ, .inl i))) (fun h0 => ?_) _
      (analyticAt_splitTerm X bas idx a b y m) fun k z t => ?_
    · refine (hA.part_ne_zero hs idx hξ hy τ).2 ?_
      have h3 := congrFun (sum_letterDir_xVar X hr idx y ξ τ (0 : Fin 1)) 0
      simp only [show ∀ i, per X y ξ (rowOf X hr (τ, .inl i)) = 0 from congrFun h0, zero_smul,
        Finset.sum_const_zero, Pi.single_eq_same] at h3
      exact funext fun p => by simpa using (congrFun h3 (idx.symm p)).symm
    · rw [sum_letterDir_xVar]
      refine splitTerm_add_single idx hs a b hy m (hA.splitMat_mulVec_part hs idx hξ.1 hy h τ).1
        (fun k => ?_) k z t
      simp only [dotProduct, (hA.hMat_mulVec_part hs idx hξ.1 hy τ _).1, Pi.add_apply, ← neg_mul]
      rw [Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _, ← Finset.mul_sum, h2, mul_zero]
  · refine GaussGauge.polyDeriv_eq_zero_y_dir hP hi hc
      (v := fun i => per X y ξ (rowOf X hr (τ, .inr i))) (fun h0 => ?_) _
      (analyticAt_splitTerm X bas idx a b y m) fun k z t => ?_
    · refine (hA.part_ne_zero hs idx hξ hy τ).1 ?_
      have h3 := congrFun (sum_letterDir_yVar X hr idx y ξ τ (0 : Fin 1)) 0
      simp only [show ∀ i, per X y ξ (rowOf X hr (τ, .inr i)) = 0 from congrFun h0, zero_smul,
        Finset.sum_const_zero, Pi.single_eq_same] at h3
      exact funext fun p => by simpa using (congrFun h3 (idx.symm p)).symm
    · rw [sum_letterDir_yVar]
      refine splitTerm_add_single idx hs a b hy m (hA.splitMat_mulVec_part hs idx hξ.1 hy h τ).2
        (fun k => ?_) k z t
      simp only [dotProduct, (hA.hMat_mulVec_part hs idx hξ.1 hy τ _).2, Pi.add_apply]
      rw [Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _, ← Finset.mul_sum, h1, mul_zero]
end IsAdapted
end GlobalTheory.ThFr
