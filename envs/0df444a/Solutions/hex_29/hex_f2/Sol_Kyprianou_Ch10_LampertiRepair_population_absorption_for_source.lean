-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.population_absorption_for_source
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:16:29.405746+00:00
-- url     : https://prove2.me/submissions/ea68f244-aa66-48ae-93a6-38dfb411e42f

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_94.hex_70.Thm_Kyprianou_Ch10_LampertiRepair_population_endpoints_absorbing_from_actual_cumulant
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem positive_initial_cumulant_stays_positive
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time) (hθ : 0 < θ) (t : ℝ) (ht : 0 ≤ t) :
    0 < u t θ := by
  let f := fun z : ℝ => Mechanism.psi T z.toNNReal
  let y := fun s : ℝ => u s θ
  have hc : ConvexOn ℝ (Ici 0) f :=
    (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
  have hf0 : f 0 ≤ 0 := by
    simp [f, Mechanism.psi, Mechanism.jumpIntegrand]
  have hy : ContinuousOn y (Icc 0 t) := fun s hs =>
    (hu.2 s hs.1 θ).2.continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨r, hr, hR⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) t).Nonempty from ⟨0, le_rfl, ht⟩) hy
  let R := max 1 (y r)
  have hRp : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let K := f R / R
  have hBd (z : ℝ) (hz : 0 ≤ z) (hzR : z ≤ R) : f z ≤ K * z := by
    have ha : 0 ≤ z/R := div_nonneg hz hRp.le
    have hb : 0 ≤ 1 - z/R := sub_nonneg.mpr ((div_le_iff₀ hRp).mpr (by simpa using hzR))
    have h := hc.2 (show R ∈ Ici (0:ℝ) from hRp.le) (show (0:ℝ) ∈ Ici 0 by simp)
      ha hb (show z/R + (1-z/R) = 1 by ring)
    have hEq : (z/R) • R + (1-z/R) • (0:ℝ) = z := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hRp.ne']
    rw [hEq, smul_eq_mul, smul_eq_mul] at h
    calc f z ≤ (z/R)*f R + (1-z/R)*f 0 := h
      _ ≤ (z/R)*f R := by linarith [mul_nonpos_of_nonneg_of_nonpos hb hf0]
      _ = K*z := by dsimp [K]; ring
  let Z := fun s : ℝ => Real.exp (K*s) * y s
  have hDiff (s : ℝ) (hs : s ∈ interior (Icc 0 t)) :
      HasDerivAt Z (Real.exp (K*s) * (K * y s - f (y s))) s := by
    rw [interior_Icc] at hs
    have hY : HasDerivAt y (-(f (y s))) s :=
      (hu.2 s hs.1.le θ).2.hasDerivAt
        (Filter.mem_of_superset (Ioi_mem_nhds hs.1) Ioi_subset_Ici_self)
    have hE : HasDerivAt (fun q : ℝ => Real.exp (K*q)) (Real.exp (K*s)*K) s := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id s).const_mul K).exp)
    exact (hE.mul hY).congr_deriv (by ring)
  have hZc : ContinuousOn Z (Icc 0 t) := (by fun_prop : Continuous (fun s : ℝ => Real.exp (K*s))).continuousOn.mul hy
  have hM : MonotoneOn Z (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hZc
      (fun s hs => (hDiff s hs).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hDiff s hs).deriv]
    have hs' := interior_subset (s := Icc (0:ℝ) t) hs
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
      (hBd (y s) (hu.2 s hs'.1 θ).1 ((hR hs').trans (le_max_right _ _))))
  have hZ0 : 0 < Z 0 := by
    simpa [Z, y, hu.1] using (show (0 : ℝ) < θ by exact_mod_cast hθ)
  have hp := hZ0.trans_le (hM ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (K*t))).mp hp

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hY : HasBranching Y) (hM : HasPathMarkov Y)
    (hC : StageDPathwise.HasAlmostSureCadlag Y)
    (T : Mechanism.Parameters) (hT : HasIdentifiedMechanism Y T) (x : Time) :
    ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t →
      (Y.process s w = 0 → Y.process t w = 0) ∧
      (Y.process s w = ⊤ → Y.process t w = ⊤) := by
  obtain ⟨u,hu,hl⟩ := hT
  have hp := positive_initial_cumulant_stays_positive T u hu 1 zero_lt_one
  have H (b : Bool) := Kyprianou.Ch10.LampertiRepair.population_endpoints_absorbing_from_actual_cumulant
    Y hY hM hC T u hu hl hp x b
  filter_upwards [H false,H true] with w h0 hi
  intro s t hst
  exact ⟨h0 s t hst,hi s t hst⟩
