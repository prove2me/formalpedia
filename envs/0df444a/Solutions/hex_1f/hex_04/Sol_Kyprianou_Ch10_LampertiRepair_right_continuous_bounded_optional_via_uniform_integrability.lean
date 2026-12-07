-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.right_continuous_bounded_optional_via_uniform_integrability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:21:21.20647+00:00
-- url     : https://prove2.me/submissions/f5869971-a763-4509-bdbd-ff0162c8bedb

import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hR : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ w, τ w ≤ T) :
    Integrable (fun w => M (τ w) w) P ∧
      (∫ w, M (τ w) w ∂P) = ∫ w, M 0 w ∂P := by
  let G (n k : ℕ) : ℝ≥0 := (k : ℝ≥0)/(2 : ℝ≥0)^n
  let N (n : ℕ) (w : Ω) : ℕ := Nat.ceil ((τ w : ℝ)*(2 : ℝ)^n)
  let R (n : ℕ) (w : Ω) := G n (N n w)
  let U := T+1
  let σ (n : ℕ) (w : Ω) := (R n w : WithTop ℝ≥0)
  let f (n : ℕ) (w : Ω) := M (R n w) w
  let z := fun w => M (τ w) w
  have hp (n : ℕ) : 0 < (2 : ℝ)^n := pow_pos (by norm_num) _
  have hLow (n : ℕ) (w : Ω) : τ w ≤ R n w := by
    have H := (le_div_iff₀ (hp n)).mpr (Nat.le_ceil ((τ w : ℝ)*(2 : ℝ)^n))
    apply NNReal.coe_le_coe.mp
    simpa [R,G,N] using H
  have hUp (n : ℕ) (w : Ω) : R n w ≤ τ w + 1 := by
    have hp1 : (1 : ℝ) ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
    have hc := Nat.ceil_lt_add_one (show 0 ≤ (τ w : ℝ)*(2 : ℝ)^n by positivity)
    apply NNReal.coe_le_coe.mp
    change ((R n w : ℝ≥0) : ℝ) ≤ ((τ w + 1 : ℝ≥0) : ℝ)
    push_cast
    change (N n w : ℝ) / (2 : ℝ)^n ≤ (τ w : ℝ)+1
    apply (div_le_iff₀ (hp n)).mpr
    change (Nat.ceil ((τ w : ℝ)*(2 : ℝ)^n) : ℝ) ≤ ((τ w : ℝ)+1)*(2 : ℝ)^n
    nlinarith only [hc,hp1]
  have hσU (n : ℕ) (w : Ω) : σ n w ≤ (U : WithTop ℝ≥0) :=
    WithTop.coe_le_coe.mpr ((hUp n w).trans (add_le_add (hT w) le_rfl))
  have hGrid (n : ℕ) (r : ℝ≥0) : G n (Nat.floor ((r : ℝ)*(2 : ℝ)^n)) ≤ r := by
    apply NNReal.coe_le_coe.mp
    change (Nat.floor ((r : ℝ)*(2 : ℝ)^n) : ℝ)/(2 : ℝ)^n ≤ (r : ℝ)
    exact (div_le_iff₀ (hp n)).mpr (Nat.floor_le (by positivity))
  have hσ (n : ℕ) : IsStoppingTime F (σ n) := by
    intro r
    let k := Nat.floor ((r : ℝ)*(2 : ℝ)^n)
    have hEq : {w | σ n w ≤ (r : WithTop ℝ≥0)} =
        {w | (τ w : WithTop ℝ≥0) ≤ (G n k : WithTop ℝ≥0)} := by
      ext w
      change ((R n w : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)) ↔
        (τ w : WithTop ℝ≥0) ≤ (G n k : WithTop ℝ≥0)
      rw [WithTop.coe_le_coe,WithTop.coe_le_coe,← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
      change (N n w : ℝ)/(2 : ℝ)^n ≤ (r : ℝ) ↔
        (τ w : ℝ) ≤ (k : ℝ)/(2 : ℝ)^n
      rw [div_le_iff₀ (hp n),le_div_iff₀ (hp n)]
      exact (Nat.le_floor_iff (by positivity : 0 ≤ (r : ℝ)*(2 : ℝ)^n)).symm.trans Nat.ceil_le
    rw [hEq]
    exact F.mono (hGrid n r) _ (hτ (G n k))
  have hCount (n : ℕ) : (range (σ n)).Countable :=
    (Set.countable_range (fun k : ℕ => (G n k : WithTop ℝ≥0))).mono
      (by rintro _ ⟨w,rfl⟩; exact ⟨N n w,rfl⟩)
  let hist (n : ℕ) := (hσ n).measurableSpace
  have hCE (n : ℕ) : f n =ᵐ[P] P[M U | hist n] := by
    have H := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hσ n) (hσU n) (hCount n)
    change f n =ᵐ[P] P[M U | hist n] at H
    exact H
  have hUI : UniformIntegrable f 1 P :=
    ((hM.integrable U).uniformIntegrable_condExp (ℱ := hist)
      (fun n => (hσ n).measurableSpace_le)).ae_eq (fun n => (hCE n).symm)
  have hLim : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (z w)) := by
    filter_upwards [hR] with w hw
    have H : Tendsto (fun n => R n w) atTop (𝓝 (τ w)) :=
      AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto (τ w)
    have HR : Tendsto (fun n => R n w) atTop (𝓝[Ici (τ w)] (τ w)) :=
      tendsto_nhdsWithin_iff.mpr ⟨H,Eventually.of_forall (fun n => hLow n w)⟩
    exact (hw (τ w)).tendsto.comp HR
  have hz : MemLp z 1 P := hUI.memLp_of_ae_tendsto hLim
  have hLp := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hUI.1 hz hUI.2.1 hLim
  have hi (n : ℕ) : Integrable (f n) P := memLp_one_iff_integrable.mp (hUI.memLp n)
  have H := tendsto_integral_of_L1' z hz.1 (Eventually.of_forall hi) hLp
  have hMean (n : ℕ) : (∫ w, f n w ∂P) = ∫ w, M U w ∂P := by
    rw [integral_congr_ae (hCE n),integral_condExp ((hσ n).measurableSpace_le)]
  have HU : Tendsto (fun n => ∫ w, f n w ∂P) atTop (𝓝 (∫ w, M U w ∂P)) := by
    simp_rw [hMean]
    exact tendsto_const_nhds
  have H0 : (∫ w, M 0 w ∂P) = ∫ w, M U w ∂P := by
    simpa only [setIntegral_univ] using
      hM.setIntegral_eq (show (0 : ℝ≥0) ≤ U from zero_le)
        (MeasurableSet.univ : MeasurableSet[F 0] (univ : Set Ω))
  exact ⟨memLp_one_iff_integrable.mp hz,(tendsto_nhds_unique H HU).trans H0.symm⟩
