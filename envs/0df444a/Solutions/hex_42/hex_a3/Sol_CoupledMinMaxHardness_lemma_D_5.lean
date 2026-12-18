-- Prove2me | solution 1 for CoupledMinMaxHardness.lemma_D_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:56:36.157638+00:00
-- url     : https://prove2.me/submissions/4a12aa9a-57d3-4efa-bc2a-8503857655da

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_54.hex_30.Def_CoupledMinMaxHardness_Hausdorff
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI

set_option autoImplicit false


open scoped Matrix

namespace CoupledMinMaxHardness.MSH

theorem nrm_eq {d : ℕ} (u : Fin d → ℝ) :
    nrm u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]; unfold nrm
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_; simp [sq_abs]

theorem nrm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ nrm u := Real.sqrt_nonneg _

theorem nrm_add_le {d : ℕ} (u v : Fin d → ℝ) : nrm (u + v) ≤ nrm u + nrm v := by
  rw [nrm_eq, nrm_eq, nrm_eq, WithLp.toLp_add]; exact norm_add_le _ _

theorem nrm_sub_le {d : ℕ} (u v : Fin d → ℝ) : nrm (u - v) ≤ nrm u + nrm v := by
  rw [nrm_eq, nrm_eq, nrm_eq, WithLp.toLp_sub]; exact norm_sub_le _ _

theorem nrm_neg {d : ℕ} (u : Fin d → ℝ) : nrm (-u) = nrm u := by
  unfold nrm; simp

theorem nrm_sub_comm {d : ℕ} (u v : Fin d → ℝ) : nrm (u - v) = nrm (v - u) := by
  rw [← neg_sub, nrm_neg]

theorem nrm_smul {d : ℕ} (a : ℝ) (u : Fin d → ℝ) : nrm (a • u) = |a| * nrm u := by
  rw [nrm_eq, nrm_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem abs_le_nrm {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : |u i| ≤ nrm u := by
  unfold nrm
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem nrm_eq_zero {d : ℕ} (u : Fin d → ℝ) (h : nrm u = 0) : u = 0 := by
  rw [nrm_eq, norm_eq_zero] at h
  have := congrArg (WithLp.ofLp) h
  simpa using this

theorem abs_dot_le {d : ℕ} (u v : Fin d → ℝ) : |dot u v| ≤ nrm u * nrm v := by
  unfold dot nrm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  apply Real.abs_le_sqrt
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem nrm_cube_sub_le {d : ℕ} (u v : Fin d → ℝ) (hu : u ∈ cube d) (hv : v ∈ cube d) :
    nrm (u - v) ≤ Real.sqrt d := by
  unfold nrm
  apply Real.sqrt_le_sqrt
  have : ∀ i, (u - v) i ^ 2 ≤ 1 := by
    intro i
    have b1 := hu.1 i; have b2 := hu.2 i; have b3 := hv.1 i; have b4 := hv.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at b1 b2 b3 b4
    simp only [Pi.sub_apply]; nlinarith
  calc ∑ i, (u - v) i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => this i
    _ = d := by simp

end CoupledMinMaxHardness.MSH


open scoped Matrix

namespace CoupledMinMaxHardness.MSD5
open CoupledMinMaxHardness.MSH

theorem dist_toLp_eq' {d : ℕ} (x y : Fin d → ℝ) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) = nrm (x - y) := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, ← nrm_eq]

theorem approx5 {d n : ℕ} (P : QVIFun d n) (G L : ℝ) (hP : P.Promise G L) (β : ℝ)
    (hβ : 0 < β) (z : Fin d → ℝ) (hz : z ∈ cube d) (z' : Fin d → ℝ) (hz' : z' ∈ cube d)
    (w : Fin d → ℝ) (hw : w ∈ P.Q β z) :
    ∃ v ∈ P.Q β z', nrm (w - v) ≤ 2 * L * Real.sqrt d / β * nrm (z - z') := by
  obtain ⟨hF, hA, hb, hne⟩ := hP
  obtain ⟨z0, hz0⟩ := hne z' hz'
  set r := nrm (z - z') with hr
  have hr' : nrm (z' - z) = r := by rw [nrm_sub_comm]
  have hLr : 0 ≤ L * r := (nrm_nonneg _).trans (hb z hz z' hz')
  set s := 2 * L * r with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hsβ : 0 < s + β := by linarith
  set α := β / (s + β) with hα
  have hα0 : 0 ≤ α := div_nonneg hβ.le hsβ.le
  have hα1 : α ≤ 1 := (div_le_one hsβ).mpr (by linarith)
  have hαe : α * (β + s) = β := by rw [hα]; field_simp; ring
  refine ⟨α • w + (1 - α) • z0, ⟨?_, fun i => ?_⟩, ?_⟩
  · exact (convex_Icc (0 : Fin d → ℝ) 1) hw.1 hz0.1 hα0 (by linarith) (by ring)
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e1 := abs_le_nrm (P.A z' *ᵥ w - P.A z *ᵥ w) i
    have e2 := hA w hw.1 z' hz' z hz
    rw [hr'] at e2
    have e3 := abs_le_nrm (P.b z - P.b z') i
    have e4 := hb z hz z' hz'
    simp only [Pi.sub_apply] at e1 e3
    have k1 : (P.A z' *ᵥ w) i ≤ P.b z' i + β + s := by
      have := hw.2 i
      have := le_abs_self ((P.A z' *ᵥ w) i - (P.A z *ᵥ w) i)
      have := le_abs_self (P.b z i - P.b z' i)
      rw [hs]; linarith
    have k2 := hz0.2 i
    have : α * (P.A z' *ᵥ w) i ≤ α * (P.b z' i + β + s) := mul_le_mul_of_nonneg_left k1 hα0
    have : (1 - α) * (P.A z' *ᵥ z0) i ≤ (1 - α) * (P.b z' i + 0) :=
      mul_le_mul_of_nonneg_left k2 (by linarith)
    nlinarith
  · have hdiff : w - (α • w + (1 - α) • z0) = (1 - α) • (w - z0) := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, nrm_smul, abs_of_nonneg (by linarith)]
    have h1 : 1 - α = s / (s + β) := by rw [hα]; field_simp; ring
    have hc := nrm_cube_sub_le w z0 hw.1 hz0.1
    have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    calc (1 - α) * nrm (w - z0) ≤ s / (s + β) * Real.sqrt d := by
          rw [h1]; exact mul_le_mul_of_nonneg_left hc (div_nonneg hs0 hsβ.le)
      _ ≤ s / β * Real.sqrt d :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hs0 hβ (by linarith)) hsd
      _ = 2 * L * Real.sqrt d / β * r := by rw [hs]; field_simp

end CoupledMinMaxHardness.MSD5

open CoupledMinMaxHardness CoupledMinMaxHardness.MSH CoupledMinMaxHardness.MSD5 in
theorem solution {d n : ℕ} (P : QVIFun d n) (G L : ℝ) (hP : P.Promise G L) (β : ℝ)
    (hβ : 0 < β) :
    HausdorffLipschitzOn (P.Q β) (2 * L * Real.sqrt d / β) (cube d) := by
  intro z hz z' hz'
  unfold hausdorffDist2
  apply Metric.hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hd⟩ := approx5 P G L hP β hβ z hz z' hz' x hx
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    rw [edist_dist, dist_toLp_eq']
    exact ENNReal.ofReal_le_ofReal hd
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hd⟩ := approx5 P G L hP β hβ z' hz' z hz x hx
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    rw [edist_dist, dist_toLp_eq', nrm_sub_comm z z']
    exact ENNReal.ofReal_le_ofReal hd
