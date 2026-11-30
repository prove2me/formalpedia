-- Prove2me | solution 1 for SpherePackingLattice.lattice_density_at_least_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:24:11.267066+00:00
-- url     : https://prove2.me/submissions/3e9a22ee-aeb8-4e39-828b-487cf1f105f3

import Mathlib
import Definitions.hex_e7.hex_0f.Def_TenChallenges_SpherePacking
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open scoped BigOperators ENNReal
open Module MeasureTheory Metric Filter Topology

set_option autoImplicit false

theorem solution
    (n : ℕ) (hn : 0 < n) (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hP : IsUnitPacking (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n)))) :
    ENNReal.ofReal (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) /
      ZLattice.covolume (Submodule.span ℤ (Set.range b))) ≤ latticePackingConstant n := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let L : Submodule ℤ E := Submodule.span ℤ (Set.range b)
  let V : ℝ≥0∞ := volume (ball (0 : E) 1)
  let d : ℝ := volume.real (closedBall (0 : E) 1) / ZLattice.covolume L
  let K (c : ℝ) : ℕ := Nat.card ({x ∈ (Set.univ : Set E) | ‖x‖ ^ n ≤ c} ∩ L : Set E)
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have set_eq (r : ℝ) (hr : 0 ≤ r) :
      {x ∈ (Set.univ : Set E) | ‖x‖ ^ n ≤ r ^ n} = closedBall (0 : E) r := by
    ext x
    simp [pow_le_pow_iff_left₀ (norm_nonneg x) hr hn0]
  have one_set : {x ∈ (Set.univ : Set E) | ‖x‖ ^ n ≤ 1} = closedBall (0 : E) 1 := by
    simpa using set_eq 1 zero_le_one
  have hK : Tendsto (fun c : ℝ => (K c : ℝ) / c) atTop (𝓝 d) := by
    have hk := ZLattice.covolume.tendsto_card_le_div' L (X := Set.univ)
      (F := fun x : E => ‖x‖ ^ n) (fun _ _ _ _ => Set.mem_univ _)
      (fun x r hr => by
        dsimp [E]
        simp only [finrank_euclideanSpace_fin, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow])
      (by rw [one_set]; exact isBounded_closedBall)
      (by rw [one_set]; exact measurableSet_closedBall)
      (by rw [one_set, frontier_closedBall _ one_ne_zero]; exact Measure.addHaar_sphere _ _ _)
    simpa only [one_set] using hk
  have hshift : Tendsto (fun R : ℝ => (R - 1) ^ n) atTop atTop :=
    (tendsto_pow_atTop hn0).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hrel : Tendsto (fun R : ℝ => (1 - R⁻¹) ^ n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).pow n
  have hlimit : Tendsto (fun R : ℝ => (K ((R - 1) ^ n) : ℝ) / R ^ n) atTop (𝓝 d) := by
    have hprod := (hK.comp hshift).mul hrel
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have h₁ : R ≠ 0 := by linarith
    have h₂ : R - 1 ≠ 0 := by linarith
    simp only [Function.comp_apply]
    have hh : 1 - R⁻¹ = (R - 1) / R := by field_simp
    rw [hh, div_pow]
    field_simp

  have packing_bound : ∀ᶠ R : ℝ in atTop,
      ENNReal.ofReal ((K ((R - 1) ^ n) : ℝ) / R ^ n)
        ≤ volume ((⋃ x ∈ (L : Set E), ball x 1) ∩ ball 0 R) / volume (ball (0 : E) R) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hr : 0 ≤ R - 1 := by linarith
    have hRpos : 0 < R := by linarith
    have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
    have hVfin : V ≠ ⊤ := measure_ball_lt_top.ne
    have hfin : (closedBall (0 : E) (R - 1) ∩ L).Finite :=
      ZSpan.setFinite_inter b isBounded_closedBall
    let S := hfin.toFinset
    have hcard : K ((R - 1) ^ n) = S.card := by
      change Nat.card ({x ∈ (Set.univ : Set E) | ‖x‖ ^ n ≤ (R - 1) ^ n} ∩ L : Set E) = S.card
      rw [set_eq _ hr, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
    have hsub : (⋃ x ∈ S, ball x 1) ⊆ (⋃ x ∈ (L : Set E), ball x 1) ∩ ball 0 R := by
      intro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      have hx' := hfin.mem_toFinset.mp hx
      refine ⟨Set.mem_biUnion hx'.2 hyx, ?_⟩
      rw [mem_ball_zero_iff]
      have hxR : ‖x‖ ≤ R - 1 := mem_closedBall_zero_iff.mp hx'.1
      have hxy : ‖y - x‖ < 1 := (dist_eq_norm y x) ▸ (show dist y x < 1 from hyx)
      linarith [norm_le_norm_sub_add y x]
    have hdisj : (S : Set E).PairwiseDisjoint (fun x => ball x 1) := by
      intro x hx y hy hxy
      apply ball_disjoint_ball
      have hx' := (hfin.mem_toFinset.mp (Finset.mem_coe.mp hx)).2
      have hy' := (hfin.mem_toFinset.mp (Finset.mem_coe.mp hy)).2
      linarith [hP hx' hy' hxy]
    have hμ : (K ((R - 1) ^ n) : ℝ≥0∞) * V ≤
        volume ((⋃ x ∈ (L : Set E), ball x 1) ∩ ball 0 R) := by
      rw [hcard]
      calc
        (S.card : ℝ≥0∞) * V = ∑ x ∈ S, volume (ball x 1) := by
          simp [Measure.addHaar_ball_center volume _ (1 : ℝ), V]
        _ = volume (⋃ x ∈ S, ball x 1) :=
          (measure_biUnion_finset hdisj fun _ _ => measurableSet_ball).symm
        _ ≤ _ := measure_mono hsub
    calc
      ENNReal.ofReal ((K ((R - 1) ^ n) : ℝ) / R ^ n)
          = ((K ((R - 1) ^ n) : ℝ≥0∞) * V) / volume (ball (0 : E) R) := by
        symm
        rw [Measure.addHaar_ball_of_pos volume _ hRpos, finrank_euclideanSpace_fin]
        change ((K ((R - 1) ^ n) : ℝ≥0∞) * V) / (ENNReal.ofReal (R ^ n) * V) = _
        rw [ENNReal.mul_div_mul_right _ _ hV0 hVfin,
          ENNReal.ofReal_div_of_pos (pow_pos hRpos _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.div_le_div_right hμ _

  have hlim : ENNReal.ofReal d ≤ upperDensity (L : Set E) := by
    unfold upperDensity
    rw [← (ENNReal.tendsto_ofReal hlimit).limsup_eq]
    exact limsup_le_limsup packing_bound
  let G : AddSubgroup E := L.toAddSubgroup
  have hspan : Submodule.span ℝ (G : Set E) = ⊤ := ZSpan.span_top b
  exact hlim.trans (le_iSup_of_le G (le_iSup_of_le hP (le_iSup_of_le hspan le_rfl)))

