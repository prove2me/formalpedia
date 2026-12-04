-- Prove2me | solution 1 for PrefixVR.query_cap
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:01:30.224616+00:00
-- url     : https://prove2.me/submissions/8f1aa1f2-2950-47e3-a903-6ab68c9204c1

import Mathlib
import Definitions.hex_86.hex_96.Def_PrefixVR_step
import Definitions.hex_e3.hex_59.Def_PrefixVR_Sample
import Definitions.hex_fc.hex_ca.Def_PrefixVR_run

open PrefixVR

namespace PrefixVRAux

noncomputable def S {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (τ : ℕ) (D : ℕ → ℕ × Fin n) (k : ℕ) :
    State d × List (Fin n × EuclideanSpace ℝ (Fin d)) :=
  (runUpTo (logOracle g) η x₁ τ D k).run []

theorem S_succ {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (τ : ℕ) (D : ℕ → ℕ × Fin n) (k : ℕ) :
    S g η x₁ τ D (k + 1) =
      (step (logOracle g) η (k + 1) τ (D k).1 (D k).2 (S g η x₁ τ D k).1).run
        (S g η x₁ τ D k).2 := rfl

theorem fold_log {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (L : List (Fin n)) :
    ∀ (acc : EuclideanSpace ℝ (Fin d)) (l : List (Fin n × EuclideanSpace ℝ (Fin d))),
      ((L.foldlM (fun acc i => do
        let a ← logOracle g i x
        pure (acc + a)) acc : QueryM n d _).run l).2 = l ++ L.map (fun i => (i, x)) := by
  induction L with
  | nil => intro acc l; simp; rfl
  | cons a L ih =>
    intro acc l
    rw [List.foldlM_cons]
    have e : ∀ (m : QueryM n d (EuclideanSpace ℝ (Fin d)))
        (f : EuclideanSpace ℝ (Fin d) → QueryM n d (EuclideanSpace ℝ (Fin d))),
        ((m >>= f).run l) = (f (m.run l).1).run (m.run l).2 := fun m f => rfl
    rw [e, ih]
    simp only [List.map_cons]
    have e2 : ((do
        let a_1 ← logOracle g a x
        pure (acc + a_1) : QueryM n d _).run l).2 = l ++ [(a, x)] := rfl
    rw [e2]
    simp

theorem step_x {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (t τ j : ℕ) (i : Fin n) (st : State d)
    (l : List (Fin n × EuclideanSpace ℝ (Fin d))) :
    ((step (logOracle g) η t τ j i st).run l).1.x = st.x - η • st.v := by
  unfold step
  dsimp only
  by_cases h1 : cyclePos n t = 1 <;> by_cases h2 : cyclePos n t < n <;>
    (first | simp only [eq_true h1, ↓reduceIte] | simp only [eq_false h1, ↓reduceIte]) <;>
    (first | simp only [eq_true h2, ↓reduceIte] | simp only [eq_false h2, ↓reduceIte]) <;>
    rfl

theorem step_log {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (t τ j : ℕ) (i : Fin n) (st : State d) :
    ((step (logOracle g) η t τ j i st).run []).2.length ≤ 5 ∧
      ∀ q ∈ ((step (logOracle g) η t τ j i st).run []).2,
        q.2 = st.x ∨ q.2 = st.x - η • st.v := by
  unfold step
  dsimp only
  by_cases h1 : cyclePos n t = 1 <;> by_cases h2 : cyclePos n t < n <;>
    (first | simp only [eq_true h1, ↓reduceIte] | simp only [eq_false h1, ↓reduceIte]) <;>
    (first | simp only [eq_true h2, ↓reduceIte] | simp only [eq_false h2, ↓reduceIte])
  · refine ⟨show ([(_, _), (_, _), (_, _)] : List (Fin n × EuclideanSpace ℝ (Fin d))).length ≤ 5
      by simp, ?_⟩
    show ∀ q ∈ ([(_, _), (_, _), (_, _)] : List (Fin n × EuclideanSpace ℝ (Fin d))), _
    simp
  · refine ⟨show ([(_, _)] : List (Fin n × EuclideanSpace ℝ (Fin d))).length ≤ 5 by simp, ?_⟩
    show ∀ q ∈ ([(_, _)] : List (Fin n × EuclideanSpace ℝ (Fin d))), _
    simp
  · refine ⟨show ([(_, _), (_, _), (_, _), (_, _), (_, _)] :
      List (Fin n × EuclideanSpace ℝ (Fin d))).length ≤ 5 by simp, ?_⟩
    show ∀ q ∈ ([(_, _), (_, _), (_, _), (_, _), (_, _)] :
      List (Fin n × EuclideanSpace ℝ (Fin d))), _
    simp
  · refine ⟨show ([(_, _), (_, _), (_, _)] : List (Fin n × EuclideanSpace ℝ (Fin d))).length ≤ 5
      by simp, ?_⟩
    show ∀ q ∈ ([(_, _), (_, _), (_, _)] : List (Fin n × EuclideanSpace ℝ (Fin d))), _
    simp

end PrefixVRAux

theorem solution {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    (initLog g x₁).length = n ∧ (∀ q ∈ initLog g x₁, q.2 = x₁) ∧
      ∀ ω : Sample n T, ∀ t : ℕ, 1 ≤ t → t ≤ T →
        (updateLog g η x₁ ω t).length ≤ 5 ∧
          ∀ q ∈ updateLog g η x₁ ω t,
            q.2 = xIter g η x₁ ω t ∨ q.2 = xIter g η x₁ ω (t + 1) := by
  open PrefixVRAux in
  have hinit : initLog g x₁ = (List.finRange n).map (fun i => (i, x₁)) := by
    have h := fold_log g x₁ (List.finRange n) 0 []
    rw [List.nil_append] at h
    rw [← h]
    rfl
  refine ⟨by rw [hinit]; simp, ?_, ?_⟩
  · rw [hinit]
    intro q hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
    rfl
  · intro ω t ht _
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have hnext : xIter g η x₁ ω (k + 1 + 1) =
        (stateAt g η x₁ ω (k + 1)).x - η • (stateAt g η x₁ ω (k + 1)).v := by
      show (S g η x₁ (tau ω) (drawSeq ω) (k + 1)).1.x = _
      rw [S_succ, step_x]
      rfl
    rw [hnext]
    exact step_log g η (k + 1) (tau ω) (drawSeq ω k).1 (drawSeq ω k).2 (stateAt g η x₁ ω (k + 1))
