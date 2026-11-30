-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.policyValue_vertices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:57:40.779277+00:00
-- url     : https://prove2.me/submissions/7067f60c-833e-41a0-af01-8083e02c3cd5

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RDPPVert
open RobustOpt2009.RobustMDP

lemma bdd_hull {n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    ∀ x ∈ convexHull ℝ S, ∑ j, x j * v j ≤ ∑ j, |v j| := by
  intro x hx
  have hx' : x ∈ stdSimplex ℝ (Fin n) :=
    (convexHull_min hS (convex_stdSimplex ℝ (Fin n))) hx
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := hx'.1 j
  have h1 : x j ≤ 1 := by
    rw [← hx'.2]; exact Finset.single_le_sum (fun i _ => hx'.1 i) (Finset.mem_univ j)
  calc x j * v j ≤ x j * |v j| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ 1 * |v j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |v j| := one_mul _

lemma sSup_hull {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hS : S ⊆ stdSimplex ℝ (Fin n))
    (v : Fin n → ℝ) :
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' convexHull ℝ S) =
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) := by
  set f : (Fin n → ℝ) → ℝ := fun p => ∑ j, p j * v j with hf
  have hbS : BddAbove (f '' S) := by
    refine ⟨∑ j, |v j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_hull S hS v p (subset_convexHull ℝ S hp)
  have hbH : BddAbove (f '' convexHull ℝ S) := by
    refine ⟨∑ j, |v j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bdd_hull S hS v p hp
  have hconv : ConvexOn ℝ (convexHull ℝ S) f := by
    have hlin : f = (∑ j, (v j) • (LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ)) := by
      funext p; simp [hf, LinearMap.sum_apply, mul_comm]
    rw [hlin]
    exact LinearMap.convexOn _ (convex_convexHull ℝ S)
  apply le_antisymm
  · apply csSup_le ((hne.mono (subset_convexHull ℝ S)).image f)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hconv.exists_ge_of_mem_convexHull (subset_convexHull ℝ S) hx
    exact le_trans hxy (le_csSup hbS ⟨y, hy, rfl⟩)
  · apply csSup_le (hne.image f)
    rintro _ ⟨x, hx, rfl⟩
    exact le_csSup hbH ⟨x, subset_convexHull ℝ S hx, rfl⟩

lemma pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

end RDPPVert

open RobustOpt2009.RobustMDP RDPPVert in
theorem solution {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N)
    (F : Fin N → Fin n → Fin m → Finset (Fin n → ℝ)) (hF : ∀ t i a, (F t i a).Nonempty)
    (hrows : ∀ t i a, M.rows t i a = convexHull ℝ (↑(F t i a) : Set (Fin n → ℝ)))
    (t : ℕ) (h : t < N) (i : Fin n) :
    Robust.policyValue M u t i =
      M.cost ⟨t, h⟩ i (u ⟨t, h⟩ i) +
        (F ⟨t, h⟩ i (u ⟨t, h⟩ i)).sup' (hF ⟨t, h⟩ i (u ⟨t, h⟩ i))
          (fun p => ∑ j, p j * Robust.policyValue M u (t + 1) j) := by
  rw [pv_lt M u t h]
  unfold Robust.actionValue
  beta_reduce
  congr 1
  have hsub : (↑(F ⟨t, h⟩ i (u ⟨t, h⟩ i)) : Set (Fin n → ℝ)) ⊆ stdSimplex ℝ (Fin n) := by
    intro p hp
    exact M.rows_simplex ⟨t, h⟩ i _ (by rw [hrows]; exact subset_convexHull ℝ _ hp)
  rw [hrows, sSup_hull _ (by exact_mod_cast hF ⟨t, h⟩ i _) hsub, Finset.sup'_eq_csSup_image]
