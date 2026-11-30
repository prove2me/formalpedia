-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge.dens_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:09:50.609131+00:00
-- url     : https://prove2.me/submissions/b2008114-402f-4006-8ade-903a599b4cb1

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Definitions.hex_ae.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfB
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_bf.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainCellCoordinates
import Theorems.hex_fc.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OrthBridge_norm_dmin_eq
import Theorems.hex_07.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OrthBridge_mat_nmat_toChart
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
open MeasureTheory Filter Topology Matrix NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Cmp
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {Ψ : Type} [Fintype Ψ] {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge
theorem _root_.solution (X : Data E r) {x0 : Frame X.Ψ r} (ho : IsOrth X x0) {j : ℕ} (hp : X.p0 = r - j)
    (lab : Ψ ≃ X.Ψ) (q : LowEnt Ψ r ≃ Fin e) {z : Fin e → ℂ} (hz : toChart X lab q z ∈ OmF X x0) :
    densF X x0 (toChart X lab q z) = cellDens j q z := by
  unfold densF cellDens
  rw [← Equiv.prod_comp lab]
  refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun i _ => ?_
  have hz' : cpt X x0 (toChart X lab q z) ∈ X.dom := hz
  have hne : dmin X.Gm (cpt X x0 (toChart X lab q z)) (lab t) i.castSucc ≠ 0 := by
    intro h0
    have h1 := (hz' (lab t)).2 i.castSucc
    rw [h0] at h1
    simp at h1
  have hn := norm_dmin_eq X ho hp (toChart X lab q z) (lab t) i.castSucc
  rw [mat_nmat_toChart, Fin.val_castSucc] at hn
  have hd : 0 < ‖(gramHead (sigForm r j) i (lowMat q z t)).det‖ := by
    rw [← hn]; exact norm_pos_iff.2 hne
  rw [hn, gramLog, show (-4 : ℝ) * (1 / 2 * Real.log ‖(gramHead (sigForm r j) i (lowMat q z t)).det‖) =
      Real.log ‖(gramHead (sigForm r j) i (lowMat q z t)).det‖ * ((-2 : ℤ) : ℝ) by push_cast; ring,
    ← Real.rpow_def_of_pos hd, Real.rpow_intCast]
end GlobalTheory.CompanionTheory.Ar.Cmp.OrthBridge
