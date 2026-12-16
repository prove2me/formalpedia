-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_classical_linearSuperSolution
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:18:44.149072+00:00
-- url     : https://prove2.me/submissions/01d4cae3-50b3-4652-b1a3-c548abc122b0

import Definitions.hex_a9.hex_eb.Def_Chemotaxis_Paper2_IntervalBFormSquareHeatT0Restart
import Definitions.hex_14.hex_c7.Def_Chemotaxis_Paper2_IntervalDomainMChemDivBoundaryLimit
import Definitions.hex_63.hex_41.Def_Chemotaxis_Paper3_IntervalClassicalClampField
import Definitions.hex_c6.hex_95.Def_Chemotaxis_Paper3_IntervalDomainMLinearCoefficients
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
 theorem clamp01_eq_zero_of_le {x : ℝ} (hx : x ≤ 0) :
    clamp01 x = 0 := by
  rw [clamp01, min_eq_right (hx.trans (by norm_num : (0 : ℝ) ≤ 1)),
    max_eq_left hx]
 theorem clamp01_eq_one_of_le {x : ℝ} (hx : 1 ≤ x) :
    clamp01 x = 1 := by
  rw [clamp01, min_eq_left hx, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
/-- Constant extension is genuinely differentiable at the left endpoint when
the physical one-sided derivative is zero. -/
theorem liftRepr_hasDerivAt_zero_of_neumann
    {w : intervalDomainPoint → ℝ}
    (hC1 : ContDiffOn ℝ 1 (intervalDomainLift w) (Set.Icc (0 : ℝ) 1))
    (h0 : derivWithin (intervalDomainLift w) (Set.Icc (0 : ℝ) 1) 0 = 0) :
    HasDerivAt (liftRepr w) 0 0 := by
  have hleft : HasDerivWithinAt (liftRepr w) 0 (Set.Iic (0 : ℝ)) 0 := by
    refine (hasDerivAt_const (x := (0 : ℝ)) (c := liftRepr w 0)).hasDerivWithinAt.congr ?_ rfl
    intro x hx
    simp only [liftRepr]
    rw [clamp01_eq_zero_of_le hx, clamp01_eq_zero_of_le le_rfl]
  have hright : HasDerivWithinAt (liftRepr w) 0
      (Set.Icc (0 : ℝ) 1) 0 := by
    have hd :=
      ((hC1.differentiableOn (by norm_num)) 0
        (Set.left_mem_Icc.mpr (by norm_num))).hasDerivWithinAt
    rw [h0] at hd
    exact hd.congr (fun x hx => liftRepr_eq_on_Icc hx) (liftRepr_eq_on_Icc
      (Set.left_mem_Icc.mpr (by norm_num)))
  have hunion := hleft.union hright
  rw [Set.Iic_union_Icc (by norm_num : min (0 : ℝ) 1 ≤ 0)] at hunion
  exact hunion.hasDerivAt
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < max 0 1))
/-- Constant extension is genuinely differentiable at the right endpoint when
the physical one-sided derivative is zero. -/
theorem liftRepr_hasDerivAt_one_of_neumann
    {w : intervalDomainPoint → ℝ}
    (hC1 : ContDiffOn ℝ 1 (intervalDomainLift w) (Set.Icc (0 : ℝ) 1))
    (h1 : derivWithin (intervalDomainLift w) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    HasDerivAt (liftRepr w) 0 1 := by
  have hleft : HasDerivWithinAt (liftRepr w) 0
      (Set.Icc (0 : ℝ) 1) 1 := by
    have hd :=
      ((hC1.differentiableOn (by norm_num)) 1
        (Set.right_mem_Icc.mpr (by norm_num))).hasDerivWithinAt
    rw [h1] at hd
    exact hd.congr (fun x hx => liftRepr_eq_on_Icc hx) (liftRepr_eq_on_Icc
      (Set.right_mem_Icc.mpr (by norm_num)))
  have hright : HasDerivWithinAt (liftRepr w) 0 (Set.Ici (1 : ℝ)) 1 := by
    refine (hasDerivAt_const (x := (1 : ℝ)) (c := liftRepr w 1)).hasDerivWithinAt.congr ?_ rfl
    intro x hx
    simp only [liftRepr]
    rw [clamp01_eq_one_of_le hx, clamp01_eq_one_of_le le_rfl]
  have hunion := hleft.union hright
  rw [Set.Icc_union_Ici (by norm_num : (1 : ℝ) ≤ max 0 1)] at hunion
  exact hunion.hasDerivAt
    (Ici_mem_nhds (by norm_num : min (0 : ℝ) 1 < 1))
/-- On the physical interval the clamp field is the original lifted slice. -/
theorem classicalClampField_eq_lift
    {u : ℝ → intervalDomainPoint → ℝ} {t x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    classicalClampField u t x = intervalDomainLift (u t) x :=
  liftRepr_eq_on_Icc hx
theorem classicalClampField_eq_solution
    {u : ℝ → intervalDomainPoint → ℝ} {t x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    classicalClampField u t x = u t ⟨x, hx⟩ := by
  rw [classicalClampField_eq_lift hx, intervalDomainLift, dif_pos hx]
/-- Genuine real-line differentiability of the clamp representative at every
closed interval point. -/
theorem classicalClampField_space_hasDerivAt
    {p : CM2Params} {T t x : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (classicalClampField u t)
      (deriv (classicalClampField u t) x) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have h := liftRepr_hasDerivAt_zero_of_neumann
      ((hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1.of_le (by norm_num))
      (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
    simpa [classicalClampField, h.deriv] using h
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · have h := liftRepr_hasDerivAt_one_of_neumann
      ((hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1.of_le (by norm_num))
      (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))
    simpa [classicalClampField, h.deriv] using h
  · have hxint : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
    have hdiff : DifferentiableAt ℝ (intervalDomainLift (u t)) x :=
      ((hsol.regularity.1 t ⟨ht0, htT⟩).1.differentiableOn (by norm_num))
        |>.differentiableAt (isOpen_Ioo.mem_nhds hxint)
    have hev : classicalClampField u t =ᶠ[𝓝 x]
        intervalDomainLift (u t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hxint] with y hy
      exact classicalClampField_eq_lift (Set.Ioo_subset_Icc_self hy)
    have h := hdiff.hasDerivAt.congr_of_eventuallyEq hev
    simpa [hev.deriv_eq] using h
theorem classicalClampField_deriv_eq_lift
    {u : ℝ → intervalDomainPoint → ℝ} {t x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (classicalClampField u t) x =
      deriv (intervalDomainLift (u t)) x := by
  have hev : classicalClampField u t =ᶠ[𝓝 x]
      intervalDomainLift (u t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact classicalClampField_eq_lift (Set.Ioo_subset_Icc_self hy)
  exact hev.deriv_eq
/-- The first derivative of the clamp representative is differentiable at
every open interior point. -/
theorem classicalClampField_space_second_hasDerivAt
    {p : CM2Params} {T t x : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => deriv (classicalClampField u t) y)
      (deriv (fun y : ℝ => deriv (classicalClampField u t) y) x) x := by
  have hpair := Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
    isOpen_Ioo (hsol.regularity.1 t ⟨ht0, htT⟩).1 hx
  have hevD : (fun y : ℝ => deriv (classicalClampField u t) y) =ᶠ[𝓝 x]
      (fun y : ℝ => deriv (intervalDomainLift (u t)) y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hev : classicalClampField u t =ᶠ[𝓝 y]
        intervalDomainLift (u t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact classicalClampField_eq_lift (Set.Ioo_subset_Icc_self hz)
    exact hev.deriv_eq
  have h := hpair.2.congr_of_eventuallyEq hevD
  simpa [hevD.deriv_eq] using h
theorem classicalClampField_secondDeriv_eq_lift
    {u : ℝ → intervalDomainPoint → ℝ} {t x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun y : ℝ => deriv (classicalClampField u t) y) x =
      deriv (fun y : ℝ => deriv (intervalDomainLift (u t)) y) x := by
  have hevD : (fun y : ℝ => deriv (classicalClampField u t) y) =ᶠ[𝓝 x]
      (fun y : ℝ => deriv (intervalDomainLift (u t)) y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact classicalClampField_deriv_eq_lift hy
  exact hevD.deriv_eq
/-- Time differentiability of the clamp representative at a fixed physical
point follows directly from the classical closed-domain time regularity. -/
theorem classicalClampField_time_hasDerivAt
    {p : CM2Params} {T t x : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun r : ℝ => classicalClampField u r x)
      (deriv (fun r : ℝ => classicalClampField u r x) t) t := by
  let X : intervalDomainPoint := ⟨x, hx⟩
  have hfun : (fun r : ℝ => classicalClampField u r x) =
      (fun r : ℝ => u r X) := by
    funext r
    exact classicalClampField_eq_solution hx
  rw [hfun]
  obtain ⟨_, hTime, _, _, _, _, _⟩ := hsol.regularity
  exact ((hTime X t ⟨ht0, htT⟩).1.1).hasDerivAt
/-- Joint continuity of the physical clamp field on the positive classical
strip. -/
theorem classicalClampField_jointContinuousOn
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v) :
    ContinuousOn (Function.uncurry (classicalClampField u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  obtain ⟨_, _, _, _, _, _, hJoint⟩ := hsol.regularity
  exact hJoint.1.congr (by
    intro q hq
    exact classicalClampField_eq_lift hq.2)
/-- A faithful classical solution gives genuine endpoint Neumann derivatives
for the globally continuous clamp representative. -/
theorem classicalClampField_neumann
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    deriv (classicalClampField u t) 0 = 0 ∧
      deriv (classicalClampField u t) 1 = 0 := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hC2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hC1 : ContDiffOn ℝ 1 (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) := hC2.of_le (by norm_num)
  have hd0 := derivWithin_left_zero hsol ht0 htT u (Or.inl rfl)
  have hd1 := derivWithin_right_zero hsol ht0 htT u (Or.inl rfl)
  exact
    ⟨(liftRepr_hasDerivAt_zero_of_neumann hC1 hd0).deriv,
      (liftRepr_hasDerivAt_one_of_neumann hC1 hd1).deriv⟩
end Chemotaxis.Paper3
end
end

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Chemotaxis.PDE.ParabolicMaxPrinciple
/-- Exact matched-coefficient expansion of the physical faithful divergence. -/
theorem intervalDomainM_physicalRep_linearized
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ} {t x : ℝ}
    (hU : 0 < intervalDomainLift (u t) x) :
    -p.χ₀ * classicalChemDivMPhysicalRep p u v t x +
        intervalDomainLift (u t) x *
          (p.a - p.b * intervalDomainLift (u t) x ^ p.α) =
      intervalDomainMLinearDrift p u v t x *
          deriv (intervalDomainLift (u t)) x +
        intervalDomainMLinearReaction p u v t x *
          intervalDomainLift (u t) x := by
  have hpow : intervalDomainLift (u t) x ^ p.m =
      intervalDomainLift (u t) x ^ (p.m - 1) *
        intervalDomainLift (u t) x := by
    calc
      intervalDomainLift (u t) x ^ p.m =
          intervalDomainLift (u t) x ^ ((p.m - 1) + 1) := by ring_nf
      _ = intervalDomainLift (u t) x ^ (p.m - 1) *
          intervalDomainLift (u t) x ^ (1 : ℝ) :=
        Real.rpow_add hU (p.m - 1) 1
      _ = intervalDomainLift (u t) x ^ (p.m - 1) *
          intervalDomainLift (u t) x := by rw [Real.rpow_one]
  simp only [classicalChemDivMPhysicalRep]
  unfold intervalDomainMLinearDrift
    intervalDomainMLinearReaction intervalDomainMFluxFactor
    intervalDomainMFluxFactorDerivPhysical
  rw [hpow]
  ring
end Chemotaxis.Paper3
end
end

open Set Filter Topology
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Chemotaxis.PDE.ParabolicMaxPrinciple

theorem solution
    {p : CM2Params} {T s L M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs : 0 < s) (_hL : 0 ≤ L) (hsLT : s + L < T) (hM : 0 ≤ M)
    (hu_le : ∀ r ∈ Set.Icc (0 : ℝ) L,
      ∀ x : intervalDomainPoint, u (s + r) x ≤ M) :
    IsClassicalNeumannLinearDriftSuperSolution L
      (restartTimeShift s (intervalDomainMLinearDrift p u v))
      (restartTimeShift s (intervalDomainMLinearReaction p u v))
      (restartTimeShift s (classicalClampField u)) := by
  obtain ⟨_, hTime, _, _, _, _, _⟩ := hsol.regularity
  have hmap : Set.MapsTo
      (fun q : ℝ × ℝ => (s + q.1, q.2))
      (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro q hq
    exact ⟨⟨lt_of_lt_of_le hs (le_add_of_nonneg_right hq.1.1),
      by linarith [hq.1.2]⟩, hq.2⟩
  refine
    { continuousOn_rect := ?_
      time_hasDerivAt := ?_
      space_hasDerivAt := ?_
      space_second_hasDerivAt := ?_
      pde_ge := ?_
      neumann := ?_
      bounded := ?_ }
  · have hc := classicalClampField_jointContinuousOn hsol
    have hcomp := hc.comp
      (by fun_prop : Continuous (fun q : ℝ × ℝ => (s + q.1, q.2))).continuousOn
      hmap
    exact hcomp
  · intro r x hr0 hrL hx
    have ht0 : 0 < s + r := by linarith
    have htT : s + r < T := by linarith
    have hbase := classicalClampField_time_hasDerivAt hsol ht0 htT hx
    have hshift : HasDerivAt (fun q : ℝ => s + q) 1 r := by
      have hsimpa := (hasDerivAt_const (x := r) (c := s)).add (hasDerivAt_id r);
      simp only [zero_add] at hsimpa ⊢; exact hsimpa
    have h := hbase.comp r hshift
    have hdiff : DifferentiableAt ℝ
        (fun q : ℝ => restartTimeShift s (classicalClampField u) q x) r := by
      simpa [restartTimeShift, Function.comp_def] using h.differentiableAt
    simpa [dt] using hdiff.hasDerivAt
  · intro r x hr0 hrL hx
    have ht0 : 0 < s + r := by linarith
    have htT : s + r < T := by linarith
    have h := classicalClampField_space_hasDerivAt hsol ht0 htT hx
    simpa [restartTimeShift, dx, h.deriv] using h
  · intro r x hr0 hrL hx
    have ht0 : 0 < s + r := by linarith
    have htT : s + r < T := by linarith
    have h := classicalClampField_space_second_hasDerivAt hsol ht0 htT hx
    simpa [restartTimeShift, dx, dxx, h.deriv] using h
  · intro r x hr0 hrL hx
    have ht0 : 0 < s + r := by linarith
    have htT : s + r < T := by linarith
    let X : intervalDomainPoint := ⟨x, Set.Ioo_subset_Icc_self hx⟩
    have htime_base := ((hTime X (s + r) ⟨ht0, htT⟩).1.1).hasDerivAt
    have hshift : HasDerivAt (fun q : ℝ => s + q) 1 r := by
      have hsimpa := (hasDerivAt_const (x := r) (c := s)).add (hasDerivAt_id r);
      simp only [zero_add] at hsimpa ⊢; exact hsimpa
    have htime_shift := htime_base.comp r hshift
    have htime_fun :
        (fun q : ℝ => restartTimeShift s (classicalClampField u) q x) =
          (fun q : ℝ => u (s + q) X) := by
      funext q
      simpa [restartTimeShift, X] using
        classicalClampField_eq_solution
          (u := u) (t := s + q) (x := x) (Set.Ioo_subset_Icc_self hx)
    have hdt :
        deriv (fun q : ℝ => restartTimeShift s (classicalClampField u) q x) r =
          deriv (fun q : ℝ => u q X) (s + r) := by
      rw [htime_fun]
      simpa [Function.comp_def] using htime_shift.deriv
    have hdx :
        deriv (fun y : ℝ => restartTimeShift s (classicalClampField u) r y) x =
          deriv (intervalDomainLift (u (s + r))) x := by
      simpa [restartTimeShift] using
        classicalClampField_deriv_eq_lift (u := u) (t := s + r) hx
    have hdxx :
        deriv (fun y : ℝ =>
          deriv (fun z : ℝ => restartTimeShift s (classicalClampField u) r z) y) x =
          deriv (fun y : ℝ => deriv (intervalDomainLift (u (s + r))) y) x := by
      simpa [restartTimeShift] using
        classicalClampField_secondDeriv_eq_lift (u := u) (t := s + r) hx
    have hval : restartTimeShift s (classicalClampField u) r x =
        intervalDomainLift (u (s + r)) x := by
      simpa [restartTimeShift] using
        classicalClampField_eq_lift (u := u) (t := s + r)
          (Set.Ioo_subset_Icc_self hx)
    have hpde := hsol.pde_u ht0 htT (x := X) hx
    change deriv (fun q : ℝ => u q X) (s + r) =
      deriv (fun y : ℝ => deriv (intervalDomainLift (u (s + r))) y) x -
        p.χ₀ * intervalDomainChemotaxisDivM p (u (s + r)) (v (s + r)) X +
        u (s + r) X * (p.a - p.b * (u (s + r) X) ^ p.α) at hpde
    have hchem := intervalDomainMChemotaxisDiv_eq_physicalRep_interior
      hsol ht0 htT hx
    have hUpos : 0 < intervalDomainLift (u (s + r)) x := by
      simpa [intervalDomainLift, Set.Ioo_subset_Icc_self hx] using
        hsol.u_pos_prime (x := X) ht0 htT
    have halg := intervalDomainM_physicalRep_linearized
      (p := p) (u := u) (v := v) (t := s + r) (x := x) hUpos
    have hXU : u (s + r) X = intervalDomainLift (u (s + r)) x := by
      rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hx)]
    rw [hchem, hXU] at hpde
    rw [neumannLinearDriftResidual, hdt, hdxx, hdx, hval]
    simp only [restartTimeShift]
    linarith [hpde, halg]
  · intro r hr0 hrL
    have ht0 : 0 < s + r := by linarith
    have htT : s + r < T := by linarith
    have hneu := classicalClampField_neumann hsol ht0 htT
    simpa [restartTimeShift, dx] using hneu
  · refine ⟨M, hM, ?_⟩
    intro r hr x hx
    have ht0 : 0 < s + r := lt_of_lt_of_le hs (le_add_of_nonneg_right hr.1)
    have htT : s + r < T := by linarith [hr.2]
    have hpos : 0 < restartTimeShift s (classicalClampField u) r x := by
      rw [restartTimeShift, classicalClampField_eq_solution hx]
      exact
        hsol.u_pos_prime (x := (⟨x, hx⟩ : intervalDomainPoint)) ht0 htT
    rw [abs_of_pos hpos]
    rw [restartTimeShift, classicalClampField_eq_solution hx]
    exact hu_le r hr ⟨x, hx⟩
