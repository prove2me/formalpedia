-- Prove2me | solution 1 for HlawkaSchatten.SchattenSharpness.hilbert_sum_cyclic_bound
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T23:20:13.844884+00:00
-- url     : https://prove2.me/submissions/989322c5-5f5c-4f6b-bd18-0072006a68c4

import Theorems.hex_7f.hex_e6.Thm_HlawkaSchatten_DiagonalConstruction_campaign_cutoff2
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false

namespace HlawkaSchatten.SchattenSharpness

open Set MeasureTheory Metric
open scoped RealInnerProductSpace

noncomputable section

/-- Carathéodory bounds the number of points in a convex combination uniformly,
so the convex hull of a compact set in finite dimension is compact. -/
private theorem compact_hull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  let C (n : ℕ) := (fun a : (Fin n → ℝ) × (Fin n → E) => ∑ j, a.1 j • a.2 j) ''
    ((stdSimplex ℝ (Fin n)) ×ˢ (Set.univ.pi (fun _ : Fin n => s)))
  have hC (n : ℕ) : IsCompact (C n) :=
    ((isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_univ_pi (fun _ : Fin n => hs))).image
      (by fun_prop)
  have eq : convexHull ℝ s = ⋃ n ∈ Finset.range (Module.finrank ℝ E + 2), C n := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro hx
      obtain ⟨ι, hι, z, w, hz, ha, hw, hsum, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      have hcard := ha.card_le_finrank_succ
      have hdim := (vectorSpan ℝ (Set.range z)).finrank_le
      refine ⟨Fintype.card ι, by omega, (w ∘ e, z ∘ e), ⟨?_, ?_⟩, ?_⟩
      · exact ⟨fun j => (hw (e j)).le, (Equiv.sum_comp e w).trans hsum⟩
      · exact fun j _ => hz (Set.mem_range_self (e j))
      · exact (Equiv.sum_comp e (fun i => w i • z i)).trans hx
    · rintro ⟨n, _, ⟨w,z⟩, ⟨hw,hz⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i (mem_univ i)) rfl
  rw [eq]
  exact Finset.isCompact_biUnion _ (fun n _ => hC n)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

section Average

variable [MeasurableSpace H] [BorelSpace H]

/-- The power moment on the radius-two ball is positive in any unit direction. -/
private lemma projection_moment_pos {p : ℝ} (hp : 0 < p) {e : H} (he : ‖e‖ = 1) :
    0 < ∫ y in closedBall (0 : H) 2, |⟪y, e⟫| ^ p := by
  have hf : Continuous (fun y : H => |⟪y, e⟫| ^ p) :=
    (continuous_id.inner continuous_const).abs.rpow_const (fun _ => .inr hp.le)
  have hi := hf.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : H) 2)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) hi]
  refine lt_of_lt_of_le ((hf.isOpen_support.inter (isOpen_ball (x := (0 : H)) (ε := 2))).measure_pos
    volume ⟨e, ?_, ?_⟩) (measure_mono (inter_subset_inter_right _ ball_subset_closedBall))
  · simp [Function.mem_support, he]
  · simp [mem_ball, he]

/-- Orthogonal invariance makes the moment depend only on the length. -/
private lemma projection_moment (p : ℝ) {e : H} (he : ‖e‖ = 1) (v : H) :
    (∫ y in closedBall (0 : H) 2, |⟪y, v⟫| ^ p) =
      ‖v‖ ^ p * ∫ y in closedBall (0 : H) 2, |⟪y, e⟫| ^ p := by
  let R := (ℝ ∙ (v - ‖v‖ • e))ᗮ.reflection
  have hv : R v = ‖v‖ • e :=
    Submodule.reflection_sub (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), he, mul_one])
  have eq := R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
    (fun y : H => |⟪y, ‖v‖ • e⟫| ^ p) (closedBall (0 : H) 2)
  rw [R.preimage_closedBall, map_zero] at eq
  have aux (y : H) : ⟪R y, ‖v‖ • e⟫ = ⟪y, v⟫ := by rw [← hv, R.inner_map_map]
  simp_rw [aux, real_inner_smul_right, abs_mul, abs_norm,
    Real.mul_rpow (norm_nonneg _) (abs_nonneg _)] at eq
  exact eq.trans (integral_const_mul _ _)
end Average

/-- Exact simultaneous power moments for a finite family of vectors. This is
a quadrature formula only for the selected vectors, not for the whole space. -/
theorem finite_norm_quadrature_bounded {β : Type} [Fintype β] {p : ℝ} (hp : 0 < p)
    (X : β → H) :
    ∃ n : ℕ, n ≤ Fintype.card β + 1 ∧ ∃ f : Fin n → H →ₗ[ℝ] ℝ, ∀ i,
      (∑ k, |f k (X i)| ^ p) = ‖X i‖ ^ p := by
  classical
  rcases subsingleton_or_nontrivial H with hH | hH
  · refine ⟨0, Nat.zero_le _, fun _ => 0, fun i => ?_⟩
    simp [Subsingleton.elim (X i) 0, Real.zero_rpow hp.ne']
  borelize H
  obtain ⟨e,he⟩ := exists_norm_eq H (show (0 : ℝ) ≤ 1 by norm_num)
  let D := closedBall (0 : H) 2
  let F (y : H) (i : β) := |⟪y, X i⟫| ^ p
  have hc : Continuous F := continuous_pi fun i =>
    (continuous_id.inner continuous_const).abs.rpow_const (fun _ => .inr hp.le)
  have hD : IsCompact D := isCompact_closedBall _ _
  have h₀ : volume D ≠ 0 := (measure_closedBall_pos volume _ (by norm_num : (0 : ℝ) < 2)).ne'
  have h₁ : volume D ≠ ⊤ := hD.measure_lt_top.ne
  have hi : IntegrableOn F D volume := hc.continuousOn.integrableOn_compact hD
  let C := (volume.real D)⁻¹ * ∫ y in D, |⟪y, e⟫| ^ p
  have hC : 0 < C := mul_pos (inv_pos.mpr (ENNReal.toReal_pos h₀ h₁))
    (projection_moment_pos hp he)
  have hmem : (fun i => C * ‖X i‖ ^ p) ∈ convexHull ℝ (F '' D) := by
    have hmeas : ∀ᵐ y ∂volume.restrict D, F y ∈ convexHull ℝ (F '' D) := by
      filter_upwards [ae_restrict_mem (μ := volume) hD.measurableSet] with y hy
      exact subset_convexHull ℝ _ (mem_image_of_mem F hy)
    have mem := (convex_convexHull ℝ _).set_average_mem
      (compact_hull (hD.image hc)).isClosed h₀ h₁ hmeas hi
    rw [setAverage_eq] at mem
    convert mem using 1
    ext i
    have ev := (ContinuousLinearMap.proj i : (β → ℝ) →L[ℝ] ℝ).integral_comp_comm hi
    change (∫ y in D, |⟪y, X i⟫| ^ p) = (∫ y in D, F y) i at ev
    simp only [Pi.smul_apply, smul_eq_mul, ← ev]
    rw [show (∫ y in D, |⟪y, X i⟫| ^ p) = ‖X i‖ ^ p * ∫ y in D, |⟪y, e⟫| ^ p from
      projection_moment p he (X i)]
    unfold C
    ring
  obtain ⟨ι, hι, z, w, hz, ha, hw, _, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hcard : Fintype.card ι ≤ Fintype.card β + 1 := by
    have h := ha.card_le_finrank_succ.trans
      (Nat.add_le_add_right (vectorSpan ℝ (Set.range z)).finrank_le 1)
    simpa using h
  have pre (j : ι) : ∃ y, F y = z j := by
    obtain ⟨y,_,hy⟩ := hz (mem_range_self j)
    exact ⟨y,hy⟩
  choose y hy using pre
  let g (j : ι) := ((w j / C) ^ (p⁻¹)) • innerₗ H (y j)
  have eval (j : ι) (i : β) : |g j (X i)| ^ p = (w j * z j i) / C := by
    have hj := div_pos (hw j) hC
    rw [← hy]
    change |(w j / C) ^ p⁻¹ * ⟪y j, X i⟫| ^ p = w j * |⟪y j, X i⟫| ^ p / C
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hj _),
      Real.mul_rpow (Real.rpow_nonneg hj.le _) (abs_nonneg _), Real.rpow_inv_rpow hj.le hp.ne']
    ring
  let equiv := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, hcard, g ∘ equiv, fun i => ?_⟩
  change ∑ k, |g (equiv k) (X i)| ^ p = _
  rw [Equiv.sum_comp equiv (fun j => |g j (X i)| ^ p)]
  simp_rw [eval]
  have eq := congrFun hsum i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at eq
  rw [← Finset.sum_div, eq, mul_div_cancel_left₀ _ hC.ne']

theorem finite_norm_quadrature {β : Type} [Fintype β] {p : ℝ} (hp : 2 ≤ p)
    (X : β → H) :
    ∃ n : ℕ, ∃ f : Fin n → H →ₗ[ℝ] ℝ, ∀ i,
      (∑ k, |f k (X i)| ^ p) = ‖X i‖ ^ p := by
  obtain ⟨n, _, f, hf⟩ := finite_norm_quadrature_bounded (show 0 < p by linarith) X
  exact ⟨n, f, hf⟩

end

end HlawkaSchatten.SchattenSharpness

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- The sharp cyclic bound for finite sequences of real Hilbert vectors.
The scalar coordinates depend on the triple under consideration. -/
theorem solution (p : ℝ) (hp : 2 ≤ p) (n : ℕ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    HasHlawkaConstant (lpNorm p : (Fin n → H) → ℝ) (cyclicConstant p) := by
  classical
  intro x y z
  let V : Fin 7 → Fin n → H := ![x, y, z, x + y, x + z, y + z, x + y + z]
  -- Use the same real projections for every coordinate of all seven vectors.
  obtain ⟨m, f, hf⟩ := SchattenSharpness.finite_norm_quadrature hp
    (fun ij : Fin 7 × Fin n => V ij.1 ij.2)
  let d := Fintype.card (Fin n × Fin m)
  let e : Fin d ≃ Fin n × Fin m := (Fintype.equivFin _).symm
  let T (v : Fin n → H) (k : Fin d) : ℂ := f (e k).2 (v (e k).1)
  have add (v w : Fin n → H) : T (v + w) = T v + T w := by
    ext k
    simp [T]
  have norm_eq (i : Fin 7) : lpNorm p (T (V i)) = lpNorm p (V i) := by
    unfold lpNorm
    congr 1
    calc
      _ = ∑ jk : Fin n × Fin m, ‖(f jk.2 (V i jk.1) : ℂ)‖ ^ p :=
        e.sum_comp (fun jk : Fin n × Fin m => ‖(f jk.2 (V i jk.1) : ℂ)‖ ^ p)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Complex.norm_real, Real.norm_eq_abs]
        exact Finset.sum_congr rfl (fun j _ => hf (i, j))
  have h : HasHlawkaConstant (lpNorm p : (Fin d → ℂ) → ℝ) (cyclicConstant p) :=
    (campaign_cutoff2 p hp).1 d
  have result := h (T x) (T y) (T z)
  unfold tripleGap pairGapSum pairGap at result ⊢
  simp only [← add] at result
  simpa only [show lpNorm p (T x) = lpNorm p x from norm_eq 0,
    show lpNorm p (T y) = lpNorm p y from norm_eq 1,
    show lpNorm p (T z) = lpNorm p z from norm_eq 2,
    show lpNorm p (T (x + y)) = lpNorm p (x + y) from norm_eq 3,
    show lpNorm p (T (x + z)) = lpNorm p (x + z) from norm_eq 4,
    show lpNorm p (T (y + z)) = lpNorm p (y + z) from norm_eq 5,
    show lpNorm p (T (x + y + z)) = lpNorm p (x + y + z) from norm_eq 6] using result
