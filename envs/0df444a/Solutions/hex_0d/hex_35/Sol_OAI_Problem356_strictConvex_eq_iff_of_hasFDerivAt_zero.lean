-- Prove2me | solution 1 for OAI.Problem356.strictConvex_eq_iff_of_hasFDerivAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T21:00:08.501966+00:00
-- url     : https://prove2.me/submissions/fb68490b-edbc-4cf6-8a3c-6418823f8656

import Mathlib
import Definitions.hex_dd.hex_ab.Def_CoulombCounterexample
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_CoulombTransport_AxisHessian
import Definitions.hex_96.hex_c1.Def_OAI_Analysis_CoulombTransport_BranchCoupling
import Definitions.hex_e4.hex_da.Def_OAI_Analysis_CoulombTransport_CoulombEstimates
import Definitions.hex_8c.hex_12.Def_OAI_Analysis_CoulombTransport_BranchSeparation
import Definitions.hex_b8.hex_24.Def_OAI_Analysis_CoulombTransport_GraphBridge
import Definitions.hex_a3.hex_dd.Def_OAI_Analysis_CoulombTransport_DualCertificate
import Definitions.hex_1f.hex_17.Def_OAI_Analysis_CoulombTransport_OptimalLocalization
import Definitions.hex_ad.hex_4e.Def_OAI_Analysis_CoulombTransport_Calibration
import Definitions.hex_9f.hex_44.Def_OAI_Analysis_CoulombTransport_CertificateAttainment
import Definitions.hex_f6.hex_b4.Def_OAI_Analysis_CoulombTransport_SplitMeasure
import Definitions.hex_e5.hex_a7.Def_OAI_Analysis_CoulombTransport_PartitionLabel
import Definitions.hex_17.hex_ab.Def_OAI_Analysis_CoulombTransport_CenterCertificate
import Definitions.hex_db.hex_bb.Def_OAI_Analysis_CoulombTransport_CommonBranches
import Definitions.hex_68.hex_ab.Def_OAI_Analysis_CoulombTransport_DensityMeasure
import Definitions.hex_2f.hex_09.Def_OAI_Analysis_CoulombTransport_ComponentPotential
import Definitions.hex_eb.hex_77.Def_OAI_Analysis_CoulombTransport_LocalImplicit
import Definitions.hex_ff.hex_6d.Def_OAI_Analysis_CoulombTransport_HessianCLM
import Definitions.hex_b3.hex_c9.Def_OAI_Analysis_CoulombTransport_CoulombCalculus
import Definitions.hex_3c.hex_86.Def_OAI_Analysis_CoulombTransport_StationaryEquation
import Definitions.hex_08.hex_ed.Def_OAI_Analysis_CoulombTransport_HessianMatrix
import Definitions.hex_83.hex_85.Def_OAI_Analysis_CoulombTransport_CoulombCoercivity

open OAI OAI.Problem356
universe uE uP
open Set Filter
open scoped Topology
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem pb_convex_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {x : E}
    (hf : ConvexOn ℝ s f) (hx : x ∈ s)
    (hd : HasFDerivAt f (0 : E →L[ℝ] ℝ) x) : IsMinOn f s x := by
  intro y hy
  show f x ≤ f y
  by_contra hlt
  push Not at hlt
  set φ : ℝ → ℝ := fun t => f (x + t • (y - x)) with hφ
  have hline : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hd' : HasFDerivAt f (0 : E →L[ℝ] ℝ) (x + (0 : ℝ) • (y - x)) := by simpa using hd
  have hφd : HasDerivAt φ 0 0 := by
    have := hd'.comp_hasDerivAt (0 : ℝ) hline
    rw [ContinuousLinearMap.zero_apply] at this
    exact this
  have hsl := hasDerivAt_iff_tendsto_slope.mp hφd
  have hsl' : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 0) := hsl.mono_left (nhdsGT_le_nhdsNE 0)
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, slope φ 0 t ≤ f y - f x := by
    intro t ht
    have hconv := hf.2 hx hy (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1.le (by ring)
    have heq : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq] at hconv
    rw [slope_def_field]
    simp only [hφ, zero_smul, add_zero, sub_zero, smul_eq_mul] at hconv ⊢
    rw [div_le_iff₀ ht.1]
    nlinarith
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope φ 0 t ≤ f y - f x :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) hbound
  have := le_of_tendsto hsl' hev
  linarith

theorem solution {s : Set E} {f : E → ℝ} {x : E}
    (hf : StrictConvexOn ℝ s f) (hx : x ∈ s)
    (hd : HasFDerivAt f (0 : E →L[ℝ] ℝ) x) {y : E} (hy : y ∈ s) :
    f y = f x ↔ y = x := by
  constructor
  · intro hxy
    by_contra hne
    have hmin := pb_convex_min hf.convexOn hx hd
    have hm := hf.2 hy hx hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hms : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x ∈ s :=
      hf.1 hy hx (by norm_num) (by norm_num) (by norm_num)
    have := hmin hms
    simp only [Set.mem_setOf_eq] at this
    rw [hxy] at hm
    simp only [smul_eq_mul] at hm
    linarith
  · rintro rfl; rfl

