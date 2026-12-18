-- Prove2me | solution 1 for CalibMechDesign.finiteExperimentDevice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:12:45.453068+00:00
-- url     : https://prove2.me/submissions/a6b22a0b-4c55-4b40-a2fa-e844ede652ce

import Definitions.hex_38.hex_e0.Def_CalibMechDesign_MultiAgent

open CalibMechDesign Finset

private theorem productMarginal {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (g : (i : ι) → A i → ℝ) (hg : ∀ i, g i ∈ stdSimplex ℝ (A i)) :
    (fun a : (∀ i,A i) => ∏ i, g i (a i)) ∈ stdSimplex ℝ (∀ i,A i) ∧
    ∀ i (v : A i), (∑ a : (∀ j,A j), if a i = v then ∏ j, g j (a j) else 0) = g i v := by
  classical
  have dist (k : (i : ι) → A i → ℝ) : (∑ a : (∀ j,A j), ∏ j, k j (a j)) = ∏ j, ∑ x, k j x := by
    simpa using (prod_univ_sum (fun j => (univ : Finset (A j))) k).symm
  refine ⟨⟨fun a => prod_nonneg fun j _ => (hg j).1 _, ?_⟩,?_⟩
  · simp [dist, fun j => (hg j).2]
  intro i v
  let k (j : ι) (x : A j) : ℝ :=
    if h : j = i then (if h ▸ x = v then g j x else 0) else g j x
  have heq (a : ∀ j,A j) : (if a i = v then ∏ j, g j (a j) else 0) = ∏ j, k j (a j) := by
    rw [← mul_prod_erase univ (fun j => k j (a j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => g j (a j)) (mem_univ i)]
    have he : ∏ j ∈ univ.erase i, k j (a j) = ∏ j ∈ univ.erase i, g j (a j) :=
      prod_congr rfl fun j hj => by simp [k,(mem_erase.mp hj).1]
    rw [he]; by_cases h : a i = v <;> simp [h,k]
  simp_rw [heq]
  rw [dist, ← mul_prod_erase univ _ (mem_univ i)]
  have hone : ∏ j ∈ univ.erase i, ∑ x, k j x = 1 := prod_eq_one fun j hj => by
    simpa [k,(mem_erase.mp hj).1] using (hg j).2
  rw [hone]; simp [k]


theorem solution {Ω K : Type*} [Fintype Ω] [Fintype K] [DecidableEq K] (β : Ω → K → ℝ)
    (hβ : ∀ ω, β ω ∈ stdSimplex ℝ K) :
    ∃ (n : ℕ) (η : Fin n → ℝ) (π : Ω → Fin n → K), η ∈ stdSimplex ℝ (Fin n) ∧
      ∀ ω k, (∑ e, if π ω e = k then η e else 0) = β ω k := by
  classical
  let e := Fintype.equivFin (Ω → K)
  let η (j : Fin (Fintype.card (Ω → K))) := ∏ ω, β ω (e.symm j ω)
  have h := productMarginal β hβ
  refine ⟨_,η,fun ω j => e.symm j ω, ⟨fun j => h.1.1 _, ?_⟩,?_⟩
  · exact (e.symm.sum_comp (fun a => ∏ ω, β ω (a ω))).trans h.1.2
  · intro ω k
    exact (e.symm.sum_comp (fun a => if a ω = k then ∏ i, β i (a i) else 0)).trans (h.2 ω k)
