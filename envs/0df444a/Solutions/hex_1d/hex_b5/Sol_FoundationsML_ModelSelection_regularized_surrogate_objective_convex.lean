-- Prove2me | solution 1 for FoundationsML.ModelSelection.regularized_surrogate_objective_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:10:25.680963+00:00
-- url     : https://prove2.me/submissions/c2d2c13c-7390-4e33-a598-0a66bedc4f85

import Mathlib

namespace FoundationsML.ModelSelection.REGAux

lemma norm_rpow_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ) (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun w : E => ‖w‖ ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h2 : ‖a • x + b • y‖ ^ p ≤ (a * ‖x‖ + b * ‖y‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)
  have h3 := (convexOn_rpow hp).2 (Set.mem_Ici.2 (norm_nonneg x)) (Set.mem_Ici.2 (norm_nonneg y))
    ha hb hab
  simp only [smul_eq_mul] at h3
  linarith

lemma finset_sum_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} (s : Finset ι)
    (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end FoundationsML.ModelSelection.REGAux

open FoundationsML.ModelSelection.REGAux in
theorem solution {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ψ : X → E) (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (m : ℕ) (x : Fin m → X)
    (y : Fin m → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (p : ℝ) (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun w : E =>
      (1 / (m : ℝ)) * ∑ i, Φ (-(y i * inner ℝ w (Ψ (x i)))) + lam * ‖w‖ ^ p) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ConvexOn ℝ Set.univ (fun w : E => Φ (-(y i * inner ℝ w (Ψ (x i))))) := by
    intro i _
    let g : E →ₗ[ℝ] ℝ := (-(y i)) • (innerSL ℝ (Ψ (x i))).toLinearMap
    have hg : ∀ w, g w = -(y i * inner ℝ w (Ψ (x i))) := by
      intro w
      simp [g, innerSL_apply_apply, real_inner_comm]
    have := hΦ.comp_linearMap g
    simp only [Set.preimage_univ] at this
    refine this.congr (fun w _ => ?_)
    simp [Function.comp, hg]
  have hsum := finset_sum_convex Finset.univ _ hterm
  have h1 := hsum.smul (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
  have h2 := (norm_rpow_convex (E := E) p hp).smul hlam
  exact (h1.add h2).congr (fun w _ => by simp [smul_eq_mul])
