-- Prove2me | solution 1 for OverlapRouting.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-02T06:31:53.81126+00:00
-- url     : https://prove2.me/submissions/868cde35-c5a7-4a4a-ae07-9d4ad14ca72a

import Mathlib
import Definitions.hex_74.hex_13.Def_OverlapRouting_vrpOpt
import Definitions.hex_02.hex_29.Def_OverlapRouting_DemandLaw
import Definitions.hex_90.hex_83.Def_OverlapRouting_costAO
import Definitions.hex_0b.hex_97.Def_OverlapRouting_ZAO

open OverlapRouting

namespace OverlapRoutingLemma1Aux

/-- Splitting a walk at an interior point. -/
lemma walkLength_append_cons (l : List Point) (b : Point) (l2 : List Point) :
    walkLength (l ++ b :: l2) = walkLength (l ++ [b]) + walkLength (b :: l2) := by
  induction l with
  | nil => simp [walkLength]
  | cons a l ih =>
    cases l with
    | nil => simp [walkLength]
    | cons c l =>
      simp only [List.cons_append] at ih ⊢
      simp only [walkLength]
      rw [ih]; ring

/-- A walk is at least as long as the straight segment between its endpoints. -/
lemma dist_le_walkLength (a : Point) (l : List Point) (b : Point) :
    dist a b ≤ walkLength (a :: l ++ [b]) := by
  induction l generalizing a with
  | nil => simp [walkLength]
  | cons c l ih =>
    have h := ih c
    simp only [List.cons_append] at h ⊢
    simp only [walkLength]
    calc dist a b ≤ dist a c + dist c b := dist_triangle a c b
      _ ≤ dist a c + walkLength (c :: (l ++ [b])) := by linarith

lemma walkLength_nonneg (l : List Point) : 0 ≤ walkLength l := by
  induction l with
  | nil => simp [walkLength]
  | cons a l ih =>
    cases l with
    | nil => simp [walkLength]
    | cons c l =>
      simp only [walkLength] at ih ⊢
      have := dist_nonneg (x := a) (y := c)
      linarith

/-- Every visited point is within half the closed-walk length of the depot. -/
lemma two_dist_le_walk (x₀ : Point) (l : List Point) (p : Point) (hp : p ∈ l) :
    2 * dist x₀ p ≤ walkLength (x₀ :: l ++ [x₀]) := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hp
  have hsplit : x₀ :: (l1 ++ p :: l2) ++ [x₀] = (x₀ :: l1) ++ p :: (l2 ++ [x₀]) := by simp
  rw [hsplit, walkLength_append_cons]
  have h1 := dist_le_walkLength x₀ l1 p
  have h2 := dist_le_walkLength p l2 x₀
  simp only [List.cons_append] at h1 h2 ⊢
  rw [dist_comm p x₀] at h2
  linarith

lemma tripLength_nonneg {N : ℕ} (x₀ : Point) (x : Fin N → Point) (t : List (Fin N × ℝ)) :
    0 ≤ tripLength x₀ x t := walkLength_nonneg _

/-- Per-trip radial bound: `∑ amount · dist ≤ (Q/2) · trip length`. -/
lemma trip_bound {N : ℕ} (Q : ℕ) (x₀ : Point) (x : Fin N → Point) (t : List (Fin N × ℝ))
    (hnn : ∀ s ∈ t, 0 ≤ s.2) (hcap : (t.map Prod.snd).sum ≤ (Q : ℝ)) :
    2 * (t.map fun s => s.2 * dist x₀ (x s.1)).sum ≤ (Q : ℝ) * tripLength x₀ x t := by
  have hd : ∀ s ∈ t, 2 * dist x₀ (x s.1) ≤ tripLength x₀ x t := by
    intro s hs
    unfold tripLength
    exact two_dist_le_walk x₀ _ _ (List.mem_map.2 ⟨s, hs, rfl⟩)
  have hL := tripLength_nonneg x₀ x t
  have key : 2 * (t.map fun s => s.2 * dist x₀ (x s.1)).sum ≤
      (t.map Prod.snd).sum * tripLength x₀ x t := by
    rw [← List.sum_map_mul_right, ← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro s hs
    have := hd s hs
    have := hnn s hs
    nlinarith
  calc _ ≤ (t.map Prod.snd).sum * tripLength x₀ x t := key
    _ ≤ (Q : ℝ) * tripLength x₀ x t := mul_le_mul_of_nonneg_right hcap hL

/-- Regrouping a trip's weighted sum by customer. -/
lemma trip_regroup {N : ℕ} (c : Fin N → ℝ) (t : List (Fin N × ℝ)) :
    ∑ i, ((t.filter fun s => s.1 = i).map Prod.snd).sum * c i =
      (t.map fun s => s.2 * c s.1).sum := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    have : ∀ i, ((if decide (a.1 = i) = true then a :: t.filter (fun s => decide (s.1 = i))
        else t.filter (fun s => decide (s.1 = i))).map Prod.snd).sum * c i =
        (if a.1 = i then a.2 * c i else 0) +
          ((t.filter fun s => decide (s.1 = i)).map Prod.snd).sum * c i := by
      intro i
      by_cases h : a.1 = i <;> simp [h, add_mul]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma finset_sum_list_sum {N : ℕ} {α : Type} (L : List α) (f : α → Fin N → ℝ) :
    ∑ i, (L.map fun t => f t i).sum = (L.map fun t => ∑ i, f t i).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Finset.sum_add_distrib, ih]

lemma sum_map_flatMap {α β : Type} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map fun a => ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The per-realization radial bound on any split-delivery solution. -/
lemma solution_bound {N : ℕ} (Q : ℕ) (hQ : 1 ≤ Q) (x₀ : Point) (x : Fin N → Point)
    (dem : Fin N → ℝ) (sol : List (List (Fin N × ℝ)))
    (hsol : IsSplitDeliverySolution Q dem sol) :
    2 / Q * ∑ i, dem i * dist x₀ (x i) ≤ solutionLength x₀ x sol := by
  obtain ⟨hnn, hcap, hdem⟩ := hsol
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  set c : Fin N → ℝ := fun i => dist x₀ (x i)
  have hsum : ∑ i, dem i * c i =
      (sol.map fun t => (t.map fun s => s.2 * c s.1).sum).sum := by
    simp_rw [← hdem]
    have : ∀ i, (sol.map fun t => ((t.filter fun s => s.1 = i).map Prod.snd).sum).sum * c i =
        (sol.map fun t => ((t.filter fun s => s.1 = i).map Prod.snd).sum * c i).sum := by
      intro i; rw [← List.sum_map_mul_right]
    simp_rw [this]
    rw [finset_sum_list_sum sol (fun t i => ((t.filter fun s => s.1 = i).map Prod.snd).sum * c i)]
    congr 1
    apply List.map_congr_left
    intro t _
    exact trip_regroup c t
  rw [hsum, solutionLength, div_mul_eq_mul_div, div_le_iff₀ hQpos, ← List.sum_map_mul_left,
    ← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro t ht
  have := trip_bound Q x₀ x t (hnn t ht) (hcap t ht)
  linarith

/-- One trip per customer delivering its whole (natural) demand in unit-capacity pieces. -/
lemma exists_solution {N : ℕ} (Q : ℕ) (hQ : 1 ≤ Q) (dem : Fin N → ℕ) :
    ∃ sol, IsSplitDeliverySolution Q (fun i => (dem i : ℝ)) sol := by
  refine ⟨(List.finRange N).flatMap fun j => List.replicate (dem j) [(j, (1 : ℝ))], ?_, ?_, ?_⟩
  · intro t ht s hs
    simp only [List.mem_flatMap, List.mem_replicate] at ht
    obtain ⟨j, _, _, rfl⟩ := ht
    simp at hs; rw [hs]; norm_num
  · intro t ht
    simp only [List.mem_flatMap, List.mem_replicate] at ht
    obtain ⟨j, _, _, rfl⟩ := ht
    simp; exact_mod_cast hQ
  · intro i
    rw [sum_map_flatMap, ← Fin.sum_univ_def]
    have : ∀ j : Fin N, ((List.replicate (dem j) [(j, (1:ℝ))]).map
        (fun t => ((t.filter fun s => decide (s.1 = i)).map Prod.snd).sum)).sum =
        if j = i then (dem i : ℝ) else 0 := by
      intro j; by_cases h : j = i <;> simp [h, List.map_replicate, List.sum_replicate]
    simp only [this]
    simp

end OverlapRoutingLemma1Aux

open OverlapRoutingLemma1Aux in
theorem solution (Q : ℕ) (hQ : 1 ≤ Q) (D : DemandLaw) (x₀ : Point) {N : ℕ} (x : Fin N → Point) :
    2 * D.mean / Q * ∑ i, dist x₀ (x i) ≤ Zstar Q D x₀ x := by
  -- pointwise bound on the realized VRP optimum
  have hpt : ∀ d : Fin N → Fin (D.u + 1),
      2 / Q * ∑ i, ((d i : ℕ) : ℝ) * dist x₀ (x i) ≤
        vrpOpt x₀ x Q fun i => (((d i : Fin (D.u + 1)) : ℕ) : ℝ) := by
    intro d
    obtain ⟨sol, hsol⟩ := exists_solution Q hQ (fun i => ((d i : Fin (D.u + 1)) : ℕ))
    have hne : ({c : ℝ | ∃ sol, IsSplitDeliverySolution Q (fun i => (((d i : Fin (D.u + 1)) : ℕ) : ℝ)) sol ∧
        solutionLength x₀ x sol = c}).Nonempty := ⟨solutionLength x₀ x sol, sol, hsol, rfl⟩
    refine le_csInf hne ?_
    rintro c ⟨s, hs, rfl⟩
    exact solution_bound Q hQ x₀ x _ s hs
  -- the expectation of the demand of customer `i` is the mean
  have hmean : ∀ i : Fin N,
      ∑ d : Fin N → Fin (D.u + 1), D.prob d * ((d i : ℕ) : ℝ) = D.mean := by
    intro i
    have : ∀ d : Fin N → Fin (D.u + 1), D.prob d * ((d i : ℕ) : ℝ) =
        ∏ j, (D.p (d j) * (if j = i then ((d j : ℕ) : ℝ) else 1)) := by
      intro d
      rw [Finset.prod_mul_distrib, DemandLaw.prob]
      congr 1
      rw [Finset.prod_ite_eq' Finset.univ i]; simp
    simp_rw [this]
    rw [← Fintype.prod_sum (fun j (k : Fin (D.u + 1)) =>
      D.p k * (if j = i then ((k : ℕ) : ℝ) else 1))]
    rw [Finset.prod_eq_single i]
    · simp [DemandLaw.mean, mul_comm]
    · intro j _ hj; simp [hj, D.sum_eq_one]
    · simp
  have hprob : ∀ d : Fin N → Fin (D.u + 1), 0 ≤ D.prob d := fun d =>
    Finset.prod_nonneg fun j _ => D.nonneg _
  unfold Zstar DemandLaw.expect
  calc 2 * D.mean / Q * ∑ i, dist x₀ (x i)
      = ∑ d : Fin N → Fin (D.u + 1),
          D.prob d * (2 / Q * ∑ i, ((d i : ℕ) : ℝ) * dist x₀ (x i)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hmean i, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        ring
    _ ≤ _ := Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hpt d) (hprob d)
