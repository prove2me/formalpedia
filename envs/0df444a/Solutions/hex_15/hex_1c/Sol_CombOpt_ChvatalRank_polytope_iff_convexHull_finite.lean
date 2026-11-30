-- Prove2me | solution 1 for CombOpt.ChvatalRank.polytope_iff_convexHull_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:02:59.88628+00:00
-- url     : https://prove2.me/submissions/89030bc8-a84b-4203-8041-d23f3065cc9e

import Mathlib
import Definitions.hex_e6.hex_95.Def_CombOpt_ChvatalRank_IsPolytope
import Theorems.hex_e4.hex_c9.Thm_LinearOptimization_convex_hull_finite_is_polyhedron

open Matrix

namespace CombOpt.ChvatalRank

lemma pt_extreme_inj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x y : Fin n → ℝ}
    (hx : x ∈ (RobustToDynamics.polyhedron A b).extremePoints ℝ)
    (hy : y ∈ RobustToDynamics.polyhedron A b)
    (hT : ∀ i, (A *ᵥ x) i = b i → (A *ᵥ y) i = b i) : x = y := by
  by_contra hne
  set d := x - y with hd
  have hx1 : A *ᵥ x ≤ b := hx.1
  have hev : ∀ i, ∀ᶠ ε in nhds (0 : ℝ),
      (A *ᵥ x) i + ε * (A *ᵥ d) i ≤ b i ∧ (A *ᵥ x) i - ε * (A *ᵥ d) i ≤ b i := by
    intro i
    by_cases hti : (A *ᵥ x) i = b i
    · have h0 : (A *ᵥ d) i = 0 := by
        rw [hd, mulVec_sub, Pi.sub_apply, hti, hT i hti, sub_self]
      exact Filter.Eventually.of_forall fun ε => by rw [h0]; constructor <;> linarith
    · have hlt : (A *ᵥ x) i < b i := lt_of_le_of_ne (hx1 i) hti
      have hc1 : Continuous fun ε : ℝ => (A *ᵥ x) i + ε * (A *ᵥ d) i := by fun_prop
      have hc2 : Continuous fun ε : ℝ => (A *ᵥ x) i - ε * (A *ᵥ d) i := by fun_prop
      have e1 : ∀ᶠ ε in nhds (0 : ℝ), (A *ᵥ x) i + ε * (A *ᵥ d) i < b i :=
        hc1.continuousAt.eventually_lt (g := fun _ => b i) continuousAt_const (by simpa using hlt)
      have e2 : ∀ᶠ ε in nhds (0 : ℝ), (A *ᵥ x) i - ε * (A *ᵥ d) i < b i :=
        hc2.continuousAt.eventually_lt (g := fun _ => b i) continuousAt_const (by simpa using hlt)
      exact (e1.and e2).mono fun ε h => ⟨h.1.le, h.2.le⟩
  have hall := Filter.eventually_all.mpr hev
  obtain ⟨ε, hε, hεpos⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  have hp : x + ε • d ∈ RobustToDynamics.polyhedron A b := by
    show A *ᵥ (x + ε • d) ≤ b
    intro i; rw [mulVec_add, mulVec_smul]; simpa using (hε i).1
  have hm : x - ε • d ∈ RobustToDynamics.polyhedron A b := by
    show A *ᵥ (x - ε • d) ≤ b
    intro i; rw [mulVec_sub, mulVec_smul]; simpa using (hε i).2
  have hseg : x ∈ openSegment ℝ (x - ε • d) (x + ε • d) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have := hx.2 hm hp hseg
  have h2 : ε • d = 0 := by
    have h3 : x - ε • d = x - 0 := by rw [this, sub_zero]
    exact sub_right_injective h3
  rcases smul_eq_zero.mp h2 with h | h
  · exact (ne_of_gt hεpos) h
  · exact hne (sub_eq_zero.mp h)

lemma pt_extreme_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ((RobustToDynamics.polyhedron A b).extremePoints ℝ).Finite := by
  classical
  let T : (Fin n → ℝ) → Finset (Fin m) := fun x => Finset.univ.filter (fun i => (A *ᵥ x) i = b i)
  refine Set.Finite.of_finite_image (f := T) (Set.toFinite _) ?_
  intro x hx y hy hxy
  apply pt_extreme_inj A b hx hy.1
  intro i hi
  have : i ∈ T x := by simp [T, hi]
  rw [hxy] at this
  simpa [T] using this

theorem pt_polytope_iff {n : ℕ} (P : Set (Fin n → ℝ)) :
    IsPolytope P ↔ ∃ V : Set (Fin n → ℝ), V.Finite ∧ P = convexHull ℝ V := by
  constructor
  · rintro ⟨⟨m, A, b, rfl⟩, lo, up, hlu⟩
    have hconv : Convex ℝ (RobustToDynamics.polyhedron A b) := by
      intro x hx y hy a c ha hc hac
      show A *ᵥ (a • x + c • y) ≤ b
      have hx' : A *ᵥ x ≤ b := hx
      have hy' : A *ᵥ y ≤ b := hy
      rw [mulVec_add, mulVec_smul, mulVec_smul]
      intro i
      have h1 := hx' i
      have h2 := hy' i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h3 := mul_le_mul_of_nonneg_left h1 ha
      have h4 := mul_le_mul_of_nonneg_left h2 hc
      have h5 : a * b i + c * b i = b i := by rw [← add_mul, hac, one_mul]
      linarith
    have hclosed : IsClosed (RobustToDynamics.polyhedron A b) :=
      isClosed_le (continuous_const.matrix_mulVec continuous_id) continuous_const
    have hcomp : IsCompact (RobustToDynamics.polyhedron A b) :=
      (isCompact_Icc (a := lo) (b := up)).of_isClosed_subset hclosed (fun x hx => hlu x hx)
    refine ⟨_, pt_extreme_finite A b, ?_⟩
    have hKM := closure_convexHull_extremePoints hcomp hconv
    rw [(Set.Finite.isCompact_convexHull ℝ (pt_extreme_finite A b)).isClosed.closure_eq] at hKM
    exact hKM.symm
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨k, v, hv⟩ : ∃ (k : ℕ) (v : Fin k → Fin n → ℝ), Set.range v = V := by
      obtain ⟨k, f, hf⟩ := hV.fin_embedding
      exact ⟨k, f, hf⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨m', A', b', h⟩ := LinearOptimization.convex_hull_finite_is_polyhedron v
      refine ⟨m', -A', -b', ?_⟩
      rw [← hv, h]
      ext x
      simp only [LinearOptimization.polyhedron, RobustToDynamics.polyhedron, Set.mem_ofPred_eq,
        neg_mulVec, neg_le_neg_iff]
    · rcases V.eq_empty_or_nonempty with he | hne
      · exact ⟨0, 0, by simp [he]⟩
      obtain ⟨u, hu⟩ := hV.bddAbove
      obtain ⟨l, hl⟩ := hV.bddBelow
      refine ⟨l, u, fun x hx => ?_⟩
      have : convexHull ℝ V ⊆ Set.Icc l u :=
        convexHull_min (fun z hz => ⟨hl hz, hu hz⟩) (convex_Icc l u)
      exact this hx

end CombOpt.ChvatalRank

theorem solution {n : ℕ} (P : Set (Fin n → ℝ)) :
    CombOpt.ChvatalRank.IsPolytope P ↔ ∃ V : Set (Fin n → ℝ), V.Finite ∧ P = convexHull ℝ V :=
  CombOpt.ChvatalRank.pt_polytope_iff P
