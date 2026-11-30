-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_isPotential_resPot_e2d0b2970065
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:06:20.752574+00:00
-- url     : https://prove2.me/submissions/d9fc8cb8-c29d-45fe-a6b2-5033bec7e072

import Mathlib
import Definitions.hex_68.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionMetricObjects
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_63.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMixSt
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
import Theorems.hex_d1.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_resLift_continuousOn_12ac147179d9
import Theorems.hex_15.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_resPot_smoothOn_94c351fe11b4
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_3a.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gaamix_ne_zero_of_mcPts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
noncomputable section
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (d : HSMDatum D Ω κ) {m : ConeMetric ℂ (Ix κ)} (hm : IsSmoothMetric m) :
    IsPotential d.R.A (resPot d m) := by
  refine ⟨resPot_smoothOn d hm, fun x x' y hy => ?_⟩
  have hy' : y ∈ d.R.U x ∩ d.R.U x' := hy
  obtain ⟨p, hp⟩ := (d.R.mem x' y hy'.2).1 ()
  obtain ⟨c, hc, hcy⟩ := d.R.compat x x' y hy'
  have hnum : d.R.lift x y ⟨(), p⟩ ≠ 0 := by
    rw [hcy]
    exact mul_ne_zero (hc ()) hp
  set r : ℂ := d.R.lift x y ⟨(), p⟩ / d.R.lift x' y ⟨(), p⟩ with hr_def
  have hr : r ≠ 0 := div_ne_zero hnum hp
  have hO : IsOpen (d.R.U x ∩ d.R.U x') := (d.R.isOpen_U x).inter (d.R.isOpen_U x')
  let q : d.R.X → ℂ := fun z => d.R.lift x z ⟨(), p⟩ / d.R.lift x' z ⟨(), p⟩ / r
  let W : Set d.R.X :=
    {z | z ∈ d.R.U x ∩ d.R.U x' ∧ d.R.lift x' z ⟨(), p⟩ ≠ 0 ∧ q z ∈ Complex.slitPlane}
  have hW : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have hn : ContinuousAt (fun z => d.R.lift x z ⟨(), p⟩) z :=
      ((resLift_continuousOn d x _).mono Set.inter_subset_left).continuousAt (hO.mem_nhds hz.1)
    have hd : ContinuousAt (fun z => d.R.lift x' z ⟨(), p⟩) z :=
      ((resLift_continuousOn d x' _).mono Set.inter_subset_right).continuousAt (hO.mem_nhds hz.1)
    filter_upwards [hO.mem_nhds hz.1, hd.eventually_ne hz.2.1,
      ((hn.div hd hz.2.1).div_const r).eventually_mem (Complex.isOpen_slitPlane.mem_nhds hz.2.2)]
      with w h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hyW : y ∈ W := by
    refine ⟨hy', hp, ?_⟩
    have h1 : q y = 1 := div_self hr
    rw [h1]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
  let G : d.R.X → ℂ := fun z => Complex.log (q z) + ((Real.log ‖r‖ : ℝ) : ℂ)
  refine ⟨W, hW, hyW, G, fun j y' hy'' => ?_, fun z hz => ?_⟩
  · have hz : (d.R.A.chart j).symm y' ∈ W := hy''.2
    have hn : AnalyticAt ℂ (fun y'' => d.R.lift x ((d.R.A.chart j).symm y'') ⟨(), p⟩) y' :=
      d.R.holo x _ j y' ⟨hy''.1, hz.1.1⟩
    have hd : AnalyticAt ℂ (fun y'' => d.R.lift x' ((d.R.A.chart j).symm y'') ⟨(), p⟩) y' :=
      d.R.holo x' _ j y' ⟨hy''.1, hz.1.2⟩
    have hq : AnalyticAt ℂ (fun y'' => q ((d.R.A.chart j).symm y'')) y' :=
      (hn.div hd hz.2.1).div analyticAt_const hr
    have hl : AnalyticAt ℂ (Complex.log ∘ fun y'' => q ((d.R.A.chart j).symm y'')) y' :=
      AnalyticAt.comp (f := fun y'' => q ((d.R.A.chart j).symm y'')) (analyticAt_clog hz.2.2) hq
    exact hl.add analyticAt_const
  · have hzW : z ∈ W := hz.1.1
    obtain ⟨c', hc', hcz⟩ := d.R.compat x x' z hzW.1
    have hpos : 0 < m.ρ (d.R.lift x' z) := m.pos _ (gaamix_ne_zero_of_mcPts (d.R.mem x' z hzW.1.2))
    have hsm : d.R.lift x z = c' () • d.R.lift x' z := by
      rw [hcz]
      funext w
      rfl
    have hqz : q z = c' () / r := by
      show d.R.lift x z ⟨(), p⟩ / d.R.lift x' z ⟨(), p⟩ / r = _
      rw [hsm, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hzW.2.1, mul_one]
    show Real.log (m.ρ (d.R.lift x z)) - Real.log (m.ρ (d.R.lift x' z)) = (G z).re
    rw [hsm, m.smul, Real.log_mul (norm_ne_zero_iff.mpr (hc' ())) hpos.ne', add_sub_cancel_right]
    show Real.log ‖c' ()‖ = (Complex.log (q z) + ((Real.log ‖r‖ : ℝ) : ℂ)).re
    rw [Complex.add_re, Complex.log_re, Complex.ofReal_re, hqz, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr (hc' ())) (norm_ne_zero_iff.mpr hr)]
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel
