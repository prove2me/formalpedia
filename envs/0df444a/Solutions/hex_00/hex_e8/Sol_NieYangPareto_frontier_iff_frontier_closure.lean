-- Prove2me | solution 1 for NieYangPareto.frontier_iff_frontier_closure
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T17:26:15.052248+00:00
-- url     : https://prove2.me/submissions/4312ea2b-8cf9-4b33-940b-7d07f0555dfc

import Mathlib
import Definitions.hex_7c.hex_48.Def_NieYangPareto_MOP
import Definitions.hex_51.hex_b0.Def_NieYangPareto_MOP_U
import Definitions.hex_39.hex_15.Def_NieYangPareto_MOP_V
import Theorems.hex_bf.hex_68.Thm_NieYangPareto_strong_duality
import Theorems.hex_d5.hex_06.Thm_NieYangPareto_exists_neg_feasible_iff_mem_V
import Theorems.hex_e3.hex_be.Thm_NieYangPareto_mem_interior_iff_omega_neg

open NieYangPareto MeasureTheory

namespace NieYangParetoM11

private lemma monomialVector_mem_momentCone {n : ℕ} {K : Set (Fin n → ℝ)} {d : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ K) :
    monomialVector d x ∈ momentCone K d := by
  refine ⟨Measure.dirac x, ?_, fun α => ?_⟩
  · have hsub : (Measure.dirac x).support ⊆ {x} :=
      Measure.support_subset_of_isClosed isClosed_singleton (by
        rw [mem_ae_iff, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
        simp)
    exact hsub.trans (Set.singleton_subset_iff.mpr hx)
  · have hmeas : Measurable (fun z : Fin n → ℝ => monomialValue z α.1) := by
      unfold monomialValue
      exact Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac' _ _ hmeas.stronglyMeasurable]
    rfl

private lemma interior_convexHull_U_eq_V {n m : ℕ} {E I : Type*} [Finite E] [Finite I]
    (P : MOP n m E I) (hK : (interior P.K).Nonempty) :
    interior (convexHull ℝ P.U) = P.V := by
  by_cases hm : m = 0
  · subst hm
    obtain ⟨x₀, hx₀_int⟩ := hK
    have hx₀ : x₀ ∈ P.K := interior_subset hx₀_int
    have hU : P.U = Set.univ := by
      ext u
      simp only [MOP.U, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨x₀, hx₀, fun i => Fin.elim0 i⟩
    have hV : P.V = Set.univ := by
      ext u
      simp only [MOP.V, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨monomialVector P.d x₀, monomialVector_mem_momentCone hx₀, ?_, fun i => Fin.elim0 i⟩
      simp [monomialVector, monomialValue, TmsIndex.zero]
    rw [hU, convexHull_univ, interior_univ, hV]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    ext u
    rw [mem_interior_iff_omega_neg P hK hm_pos u, strong_duality P hK hm_pos u,
      ← exists_neg_feasible_iff_mem_V P hm_pos u]
    unfold MOP.tStar
    rw [sInf_lt_iff]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hlt⟩
      exact ⟨q, hq, EReal.coe_lt_coe_iff.mp hlt⟩
    · rintro ⟨q, hq, hlt⟩
      exact ⟨(q.1 : EReal), ⟨q, hq, rfl⟩, EReal.coe_lt_coe_iff.mpr hlt⟩

private lemma combo_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x y : E} (hx : x ∈ S) (hy : y ∈ interior S)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ interior S := by
  let φ : E ≃ₜ E := (Homeomorph.smulOfNeZero t (ne_of_gt ht0)).trans (Homeomorph.addLeft ((1 - t) • x))
  have hopen : IsOpen (φ '' interior S) := φ.isOpenMap _ isOpen_interior
  have hsub : φ '' interior S ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    change (1 - t) • x + t • z ∈ S
    exact hS hx (interior_subset hz) (sub_nonneg.mpr ht1) (le_of_lt ht0) (by ring)
  exact interior_maximal hsub hopen ⟨y, hy, rfl⟩

private lemma closure_interior_eq_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hne : (interior S).Nonempty) :
    closure (interior S) = closure S := by
  apply Set.Subset.antisymm (closure_mono interior_subset)
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  obtain ⟨y, hy⟩ := hne
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min 1 (ε / (2 * (‖x - y‖ + 1)))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht_le : t ≤ ε / (2 * (‖x - y‖ + 1)) := min_le_right _ _
  refine ⟨(1 - t) • x + t • y, combo_mem_interior hS hx hy ht0 ht1, ?_⟩
  rw [dist_eq_norm]
  have hdiff : x - ((1 - t) • x + t • y) = t • (x - y) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt ht0)]
  have h1 : t * ‖x - y‖ ≤ ε / (2 * (‖x - y‖ + 1)) * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
  have hden : 0 < 2 * (‖x - y‖ + 1) := by positivity
  have h2 : ε / (2 * (‖x - y‖ + 1)) * ‖x - y‖ < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [norm_nonneg (x - y)]
  linarith

private lemma interior_closure_eq_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hne : (interior S).Nonempty) :
    interior (closure S) = interior S := by
  apply Set.Subset.antisymm ?_ (interior_mono subset_closure)
  intro u hu
  obtain ⟨u₀, hu₀⟩ := hne
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hu
  rcases hu with ⟨r, hr, hball_u⟩
  have hu₀' := hu₀
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hu₀'
  rcases hu₀' with ⟨ρ, hρ, hball_u₀⟩
  let s : ℝ := r / (2 * (‖u - u₀‖ + 1))
  have hs_pos : 0 < s := div_pos hr (by positivity)
  let y : E := u + s • (u - u₀)
  have hy_cl : y ∈ closure S := by
    apply hball_u
    rw [Metric.mem_ball, dist_eq_norm]
    have : y - u = s • (u - u₀) := by dsimp [y]; abel
    rw [this, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
    dsimp [s]
    have hden : 0 < 2 * (‖u - u₀‖ + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [norm_nonneg (u - u₀)]
  rw [Metric.mem_closure_iff] at hy_cl
  obtain ⟨y', hy'_S, hy'_dist⟩ := hy_cl (s * ρ) (mul_pos hs_pos hρ)
  let u₀' : E := u₀ + s⁻¹ • (y - y')
  have hu₀'_int : u₀' ∈ interior S := by
    refine interior_maximal hball_u₀ Metric.isOpen_ball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have : u₀' - u₀ = s⁻¹ • (y - y') := by dsimp [u₀']; abel
    rw [this, norm_smul, Real.norm_of_nonneg (le_of_lt (inv_pos.mpr hs_pos))]
    rw [dist_eq_norm] at hy'_dist
    have hmul := mul_lt_mul_of_pos_left hy'_dist (inv_pos.mpr hs_pos)
    have hinv : s⁻¹ * (s * ρ) = ρ := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs_pos), one_mul]
    linarith
  let t : ℝ := s / (1 + s)
  have ht0 : 0 < t := div_pos hs_pos (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hu_eq : (1 - t) • y' + t • u₀' = u := by
    have h1s : (1 : ℝ) + s ≠ 0 := by linarith
    have hsne : s ≠ 0 := ne_of_gt hs_pos
    have h1t : 1 - t = 1 / (1 + s) := by dsimp [t]; field_simp [h1s]; ring
    have ht_inv : t * s⁻¹ = 1 / (1 + s) := by dsimp [t]; field_simp [h1s, hsne]
    rw [h1t]
    dsimp [u₀', y]
    rw [smul_add, smul_smul, ht_inv, smul_sub, smul_add, smul_smul]
    have hcoeff : (1 / (1 + s)) * s = t := by dsimp [t]; ring
    rw [hcoeff]
    have hcomb : (1 / (1 + s)) • u + t • u = u := by
      rw [← add_smul]
      have : 1 / (1 + s) + t = 1 := by dsimp [t]; field_simp [h1s]
      rw [this, one_smul]
    calc (1 / (1 + s)) • y' + (t • u₀ + ((1 / (1 + s)) • u + t • (u - u₀) - (1 / (1 + s)) • y'))
        = (1 / (1 + s)) • u + t • u := by rw [smul_sub]; abel
      _ = u := hcomb
  rw [← hu_eq]
  exact combo_mem_interior hS hy'_S hu₀'_int ht0 ht1

end NieYangParetoM11

open NieYangParetoM11 in
theorem solution {n m : ℕ} {E I : Type*} [Finite E] [Finite I]
    (P : MOP n m E I)
    (hK : (interior P.K).Nonempty) (hU : Convex ℝ P.U)
    (v : Fin m → ℝ) (hv : v ∈ P.obj '' P.K) :
    v ∈ frontier P.U ↔ v ∈ frontier (closure P.V) := by
  let _ := hv
  have hV : interior P.U = P.V := by
    have h := interior_convexHull_U_eq_V P hK
    rwa [hU.convexHull_eq] at h
  have hne : (interior P.U).Nonempty := by
    obtain ⟨x₀, hx₀_int⟩ := hK
    have hx₀ : x₀ ∈ P.K := interior_subset hx₀_int
    let W : Set (Fin m → ℝ) := {u | ∀ i, P.obj x₀ i < u i}
    have hW_open : IsOpen W := by
      have : W = ⋂ i : Fin m, {u : Fin m → ℝ | P.obj x₀ i < u i} := by ext u; simp [W]
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have hW_sub : W ⊆ P.U := fun u hu => ⟨x₀, hx₀, fun i => le_of_lt (hu i)⟩
    exact ⟨fun i => P.obj x₀ i + 1, interior_maximal hW_sub hW_open (fun i => by linarith)⟩
  have hclV : closure P.V = closure P.U := by
    rw [← hV]
    exact closure_interior_eq_closure hU hne
  have hfr : frontier (closure P.V) = frontier P.U := by
    rw [hclV]
    unfold frontier
    rw [closure_closure, interior_closure_eq_interior hU hne]
  rw [hfr]
