-- Prove2me | Definitions.hex_d7.hex_48.Def_Chemotaxis_Paper2_IntervalBFormSquareHeatT0RestartDerivativeData
-- name    : Chemotaxis_Paper2_IntervalBFormSquareHeatT0RestartDerivativeData
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:55:19.414614+00:00
-- url     : https://prove2.me/theorems/d7486b1d-7a3b-544a-8ade-f87528b412ef
-- title:
--   Positive-time regularity of the restarted Neumann heat profile
-- statement:
--   Let $f$ be continuous on $\mathbb R$ and let $(a_n)_{n\ge0}$ be its Neumann cosine coefficients on $[0,1]$. Assume $|a_n|\le K$ for every $n$ and $\sum_{n\ge0}a_n^2<\infty$. At every $\tau+s>0$, the time derivative of the shifted heat profile exists at all $x\in[0,1]$ and equals the cosine heat Laplacian. The positive-time spatial derivatives of orders one and two exist for the real-variable heat profile, and the second derivative agrees with that Laplacian for $0<x<1$. Thus on the stated interior,
--   $$
--   \partial_s\bigl(S_N(\tau+s)f\bigr)(x)=\partial_{xx}\bigl(S_N(\tau+s)f\bigr)(x).
--   $$
--   For $\tau>0$ the shifted profile and its exponentially weighted square are continuous on $[0,L]\times[0,1]$. The squared profile is bounded there for $L\ge0$. These facts supply the derivative data for the restarted barrier. The full comparison data still require $L>0$ and the separate comparison hypotheses.
--
--   This bundle supplies the semigroup regularity needed for a positive-time restart without requiring any assertion about the value of the heat operator at time zero.
-- source:
--   Chemotaxis/Paper2/IntervalBFormSquareHeatT0RestartDerivativeData.lean, lines 22-279, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_d3.Def_Chemotaxis_PDE_Interval_FullKernelCosineExpansion
import Definitions.hex_7d.hex_c5.Def_Chemotaxis_PDE_Interval_IntervalFullSemigroupNeumann
import Definitions.hex_e8.hex_46.Def_Chemotaxis_PDE_Interval_IntervalSemigroupNeumann
import Definitions.hex_68.hex_3c.Def_Chemotaxis_PDE_Interval_RegularityBootstrap
import Definitions.hex_a9.hex_eb.Def_Chemotaxis_Paper2_IntervalBFormSquareHeatT0Restart
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.FullKernelCosineExpansion
open Filter Topology Set
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
/-- Positive-time time differentiability of the full interval semigroup at all
closed interval points, transported from the cosine spectral form. -/
 theorem intervalFullSemigroupOperator_time_hasDerivAt_laplacian_Icc
    {σ x : ℝ} (hσ : 0 < σ) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K)
    (hl2 : Summable fun n : ℕ => (cosineCoeffs f n) ^ 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => intervalFullSemigroupOperator r f x)
      (Chemotaxis.RegularityBootstrap.unitIntervalCosineHeatLaplacianValue
        σ (cosineCoeffs f) x) σ := by
  have hcos :
      HasDerivAt
        (fun r : ℝ => unitIntervalCosineHeatValue r (cosineCoeffs f) x)
        (Chemotaxis.RegularityBootstrap.unitIntervalCosineHeatLaplacianValue
          σ (cosineCoeffs f) x) σ :=
    Chemotaxis.RegularityBootstrap.unitIntervalCosineHeatValue_hasTimeDerivAt_of_l2
      (t := σ) (x := x) hσ hl2
  refine hcos.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hσ] with r hr
  exact
    Chemotaxis.FullKernelCosineExpansion.intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
      (t := r) hr (f := f) hf (M := K) hK hx
 theorem intervalFullSemigroupOperator_time_shift_hasDerivAt_laplacian
    {τ s x : ℝ} (hτs : 0 < τ + s) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K)
    (hl2 : Summable fun n : ℕ => (cosineCoeffs f n) ^ 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => intervalFullSemigroupOperator (τ + r) f x)
      (Chemotaxis.RegularityBootstrap.unitIntervalCosineHeatLaplacianValue
        (τ + s) (cosineCoeffs f) x) s := by
  have hbase :=
    intervalFullSemigroupOperator_time_hasDerivAt_laplacian_Icc
      (σ := τ + s) (x := x) hτs hf hK hl2 hx
  have hshift : HasDerivAt (fun r : ℝ => τ + r) (1 : ℝ) s := by
    have hsimpa := (hasDerivAt_const (x := s) (c := τ)).add (hasDerivAt_id s);
    simp only [zero_add] at hsimpa ⊢; exact hsimpa
  have hsimpa := hbase.comp s hshift; simp only [mul_one] at hsimpa ⊢; exact hsimpa
 theorem intervalFullSemigroupOperator_time_shift_hasDerivAt_deriv
    {τ s x : ℝ} (hτs : 0 < τ + s) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K)
    (hl2 : Summable fun n : ℕ => (cosineCoeffs f n) ^ 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => intervalFullSemigroupOperator (τ + r) f x)
      (deriv (fun r : ℝ => intervalFullSemigroupOperator (τ + r) f x) s) s := by
  have h :=
    intervalFullSemigroupOperator_time_shift_hasDerivAt_laplacian
      (τ := τ) (s := s) (x := x) hτs hf hK hl2 hx
  simpa [h.deriv] using h
 theorem intervalFullSemigroupOperator_space_hasDerivAt_deriv
    {t x : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K) :
    HasDerivAt (fun y : ℝ => intervalFullSemigroupOperator t f y)
      (deriv (fun y : ℝ => intervalFullSemigroupOperator t f y) x) x := by
  have hC2 :
      ContDiff ℝ 2 (fun y : ℝ => intervalFullSemigroupOperator t f y) :=
    intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients
      ht hf hK
  exact ((hC2.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) x).hasDerivAt
 theorem intervalFullSemigroupOperator_space_second_hasDerivAt_deriv
    {t x : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K) :
    HasDerivAt
      (fun y : ℝ =>
        deriv (fun z : ℝ => intervalFullSemigroupOperator t f z) y)
      (deriv (fun y : ℝ =>
        deriv (fun z : ℝ => intervalFullSemigroupOperator t f z) y) x) x := by
  have hC2 :
      ContDiff ℝ 2 (fun y : ℝ => intervalFullSemigroupOperator t f y) :=
    intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients
      ht hf hK
  have hD : ContDiff ℝ 1
      (deriv (fun y : ℝ => intervalFullSemigroupOperator t f y)) :=
    hC2.deriv' (n := 1)
  exact ((hD.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)) x).hasDerivAt
open Chemotaxis.FullKernelCosineExpansion (intervalFullSemigroupOperator_eq_cosineHeatValue_of_continuous) in
 theorem intervalFullSemigroupOperator_secondDeriv_eq_laplacian_Ioo
    {t x : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (_hK : ∀ n, |cosineCoeffs f n| ≤ K)
    (hl2 : Summable fun n : ℕ => (cosineCoeffs f n) ^ 2)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun y : ℝ =>
        deriv (fun z : ℝ => intervalFullSemigroupOperator t f z) y) x =
      Chemotaxis.RegularityBootstrap.unitIntervalCosineHeatLaplacianValue
        t (cosineCoeffs f) x := by
  let H : ℝ → ℝ := fun z => intervalFullSemigroupOperator t f z
  let G : ℝ → ℝ := fun z => unitIntervalCosineHeatValue t (cosineCoeffs f) z
  have hcos :
      HasDerivAt (fun y : ℝ => deriv G y)
        (Chemotaxis.RegularityBootstrap.unitIntervalCosineHeatLaplacianValue
          t (cosineCoeffs f) x) x := by
    simpa [G] using
      (Chemotaxis.RegularityBootstrap.unitIntervalCosineHeatValue_hasSecondSpatialDerivAt_of_l2
        (t := t) (x := x) ht (a := cosineCoeffs f) hl2)
  have hEqOn : Set.EqOn H G (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    exact
      intervalFullSemigroupOperator_eq_cosineHeatValue_of_continuous
        (t := t) ht (f := f) hf hy
  have hderivEqOn : Set.EqOn (deriv H) (deriv G) (Set.Ioo (0 : ℝ) 1) := by
    intro y hy
    exact Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hy) hEqOn)
  have hsem :
      HasDerivAt (fun y : ℝ => deriv H y)
        (Chemotaxis.RegularityBootstrap.unitIntervalCosineHeatLaplacianValue
          t (cosineCoeffs f) x) x := by
    refine hcos.congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx] with y hy
    exact hderivEqOn hy
  simpa [H] using hsem.deriv
 theorem intervalFullSemigroupOperator_shift_heat_eq
    {τ s x : ℝ} (hτs : 0 < τ + s) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K)
    (hl2 : Summable fun n : ℕ => (cosineCoeffs f n) ^ 2)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun r : ℝ => intervalFullSemigroupOperator (τ + r) f x) s =
      deriv (fun y : ℝ =>
        deriv (fun z : ℝ => intervalFullSemigroupOperator (τ + s) f z) y) x := by
  have htime :=
    intervalFullSemigroupOperator_time_shift_hasDerivAt_laplacian
      (τ := τ) (s := s) (x := x) hτs hf hK hl2
      (Set.Ioo_subset_Icc_self hx)
  have hspace :=
    intervalFullSemigroupOperator_secondDeriv_eq_laplacian_Ioo
      (t := τ + s) (x := x) hτs hf hK hl2 hx
  rw [htime.deriv, hspace]
 theorem squareHeatRestart_semigroup_continuousOn
    {L τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K) :
    ContinuousOn
      (fun p : ℝ × ℝ => intervalFullSemigroupOperator (τ + p.1) f p.2)
      (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) 1) := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (τ + p.1, p.2)
  have hcos :
      ContinuousOn
        (fun q : ℝ × ℝ =>
          unitIntervalCosineHeatValue q.1 (cosineCoeffs f) q.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    Chemotaxis.IntervalSemigroupNeumann.unitIntervalCosineHeatValue_continuousOn_Ioi_prod
      hK
  have hΦ : Continuous Φ := by
    fun_prop
  have hcomp :
      ContinuousOn
        (fun p : ℝ × ℝ =>
          unitIntervalCosineHeatValue (τ + p.1) (cosineCoeffs f) p.2)
        (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine hcos.comp hΦ.continuousOn ?_
    intro p hp
    have htpos : 0 < τ + p.1 := add_pos_of_pos_of_nonneg hτ hp.1.1
    exact ⟨htpos, Set.mem_univ _⟩
  refine hcomp.congr ?_
  intro p hp
  exact
    (Chemotaxis.FullKernelCosineExpansion.intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
      (t := τ + p.1) (add_pos_of_pos_of_nonneg hτ hp.1.1)
      (f := f) hf (M := K) hK hp.2)
 theorem restartedSquareHeatBarrier_continuousOn_rect_of_semigroup
    {L τ M : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K) :
    ContinuousOn
      (fun p : ℝ × ℝ => restartedSquareHeatBarrier τ M f p.1 p.2)
      (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hS := squareHeatRestart_semigroup_continuousOn
    (L := L) (τ := τ) hτ hf hK
  have hE : ContinuousOn
      (fun p : ℝ × ℝ => Real.exp (-M * (τ + p.1)))
      (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) 1) := by
    fun_prop
  have hsq : ContinuousOn
      (fun p : ℝ × ℝ =>
        (intervalFullSemigroupOperator (τ + p.1) f p.2) ^ 2)
      (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) 1) :=
    hS.pow 2
  refine (hE.mul hsq).congr ?_
  intro p hp
  simp [restartedSquareHeatBarrier, restartTimeShift, squareHeatBarrier]
 theorem restartedSquareHeatBarrier_bounded_of_continuousOn
    {L τ M : ℝ} {f : ℝ → ℝ}
    (_hL : 0 ≤ L)
    (hcont :
      ContinuousOn
        (fun p : ℝ × ℝ => restartedSquareHeatBarrier τ M f p.1 p.2)
        (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) 1)) :
    BoundedOnIntervalStrip L (restartedSquareHeatBarrier τ M f) := by
  let Kset : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) 1
  have hKcompact : IsCompact Kset := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hKcompact.bddAbove_image hcont.norm
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro t ht x hx
  have hp : (t, x) ∈ Kset := ⟨ht, hx⟩
  have hnorm : ‖restartedSquareHeatBarrier τ M f t x‖ ≤ B :=
    hB (Set.mem_image_of_mem _ hp)
  have habs : |restartedSquareHeatBarrier τ M f t x| ≤ B := by
    simpa [Real.norm_eq_abs] using hnorm
  exact habs.trans (le_max_left B 0)
/-- Assemble the positive-time derivative package for the restarted squared heat
barrier from the spectral/time semigroup differentiability and the spatial
semigroup regularity tree. -/
theorem squareHeatRestartDerivativeData_of_semigroup
    {L τ M : ℝ} {f : ℝ → ℝ}
    (hτ : 0 < τ) (hf : Continuous f)
    {K : ℝ} (hK : ∀ n, |cosineCoeffs f n| ≤ K)
    (hl2 : Summable fun n : ℕ => (cosineCoeffs f n) ^ 2) :
    SquareHeatRestartDerivativeData L τ M f where
  continuousOn_rect :=
    restartedSquareHeatBarrier_continuousOn_rect_of_semigroup
      (L := L) (τ := τ) (M := M) hτ hf hK
  time_hasDerivAt := by
    intro s x hs0 _hsL hx
    exact
      intervalFullSemigroupOperator_time_shift_hasDerivAt_deriv
        (τ := τ) (s := s) (x := x)
        (by linarith [hτ, hs0]) hf hK hl2 hx
  space_hasDerivAt := by
    intro s x hs0 _hsL _hx
    exact
      intervalFullSemigroupOperator_space_hasDerivAt_deriv
        (t := τ + s) (x := x) (by linarith [hτ, hs0]) hf hK
  space_second_hasDerivAt := by
    intro s x hs0 _hsL _hx
    exact
      intervalFullSemigroupOperator_space_second_hasDerivAt_deriv
        (t := τ + s) (x := x) (by linarith [hτ, hs0]) hf hK
  heat_eq := by
    intro s x hs0 _hsL hx
    exact
      intervalFullSemigroupOperator_shift_heat_eq
        (τ := τ) (s := s) (x := x)
        (by linarith [hτ, hs0]) hf hK hl2 hx
  neumann := by
    intro s _hs0 _hsL
    constructor
    · exact Chemotaxis.intervalFullSemigroupOperator_deriv_at_zero_eq_zero
        (τ + s) f
    · exact Chemotaxis.intervalFullSemigroupOperator_deriv_at_one_eq_zero
        (τ + s) f
  bounded := by
    have hcont :=
      restartedSquareHeatBarrier_continuousOn_rect_of_semigroup
        (L := L) (τ := τ) (M := M) hτ hf hK
    by_cases hL : 0 ≤ L
    · exact restartedSquareHeatBarrier_bounded_of_continuousOn hL hcont
    · refine ⟨0, le_rfl, ?_⟩
      intro t ht _x _hx
      exfalso
      exact hL (le_trans ht.1 ht.2)
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


