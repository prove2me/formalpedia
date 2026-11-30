-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mh_hamming_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:14:51.573482+00:00
-- url     : https://prove2.me/submissions/47203716-91af-4242-a239-97921e4b754f

import Theorems.hex_fb.hex_b0.Thm_FoundationsML_Boosting_adaboost_empirical_error_bound_v2
import Definitions.hex_9d.hex_3d.Def_FoundationsML_MultiClass_AdaBoostMH

open FoundationsML.Boosting FoundationsML.MultiClass

theorem solution {X : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (S : Fin m → X) (Y : Fin m → Fin k → ℝ) (hY : ∀ i l, Y i l = 1 ∨ Y i l = -1)
    (T : ℕ) (h : ℕ → X × Fin k → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hne : ∀ t < T, MHEpsilon S Y h t ≠ 0 ∧ MHEpsilon S Y h t ≠ 1) :
    HammingError S Y (MHEnsemble S Y h T) ≤
        Real.exp (-2 * ∑ t ∈ Finset.range T, (1 / 2 - MHEpsilon S Y h t) ^ 2) ∧
      (∀ γ : ℝ, 0 ≤ γ → (∀ t < T, γ ≤ 1 / 2 - MHEpsilon S Y h t) →
        HammingError S Y (MHEnsemble S Y h T) ≤ Real.exp (-2 * γ ^ 2 * T)) := by
  set e : Fin m × Fin k ≃ Fin (m * k) := finProdFinEquiv with he
  set S' : Fin (m * k) → X × Fin k := fun j => (S (e.symm j).1, (e.symm j).2) with hS'
  set y' : Fin (m * k) → ℝ := fun j => Y (e.symm j).1 (e.symm j).2 with hy'
  have hD : ∀ t, ∀ j, AdaBoostDist S' y' h t j = MHDist S Y h t (e.symm j) := by
    intro t
    induction t with
    | zero => intro j; simp [AdaBoostDist, MHDist, Nat.cast_mul]
    | succ t ih =>
      intro j
      have hε : WeightedError (AdaBoostDist S' y' h t) S' y' (h t) =
          ∑ q : Fin m × Fin k, MHDist S Y h t q *
            (if h t (S q.1, q.2) = Y q.1 q.2 then 0 else 1) := by
        unfold WeightedError
        simp only [ih]
        simp only [hS', hy']
        exact Equiv.sum_comp e.symm (fun q : Fin m × Fin k => MHDist S Y h t q *
            (if h t (S q.1, q.2) = Y q.1 q.2 then 0 else 1))
      simp only [AdaBoostDist, MHDist]
      rw [hε, ih]
  have hE : ∀ t, AdaBoostEpsilon S' y' h t = MHEpsilon S Y h t := by
    intro t
    unfold AdaBoostEpsilon WeightedError MHEpsilon
    simp only [hD]
    simp only [hS', hy']
    exact Equiv.sum_comp e.symm (fun q : Fin m × Fin k => MHDist S Y h t q *
        (if h t (S q.1, q.2) = Y q.1 q.2 then 0 else 1))
  have hEns : AdaBoostEnsemble S' y' h T = MHEnsemble S Y h T := by
    funext z
    simp only [AdaBoostEnsemble, MHEnsemble, hE]
  have hErr : EmpiricalError S' y' (MHEnsemble S Y h T) = HammingError S Y (MHEnsemble S Y h T) := by
    unfold EmpiricalError HammingError
    rw [Nat.cast_mul]
    congr 1
    exact Equiv.sum_comp e.symm (fun q : Fin m × Fin k =>
      (if Y q.1 q.2 * MHEnsemble S Y h T (S q.1, q.2) ≤ 0 then (1 : ℝ) else 0))
  have hmk : 0 < m * k := Nat.mul_pos hm hk
  have hy'' : ∀ j, y' j = 1 ∨ y' j = -1 := fun j => hY _ _
  have hne' : ∀ t < T, AdaBoostEpsilon S' y' h t ≠ 0 ∧ AdaBoostEpsilon S' y' h t ≠ 1 := by
    intro t ht; rw [hE]; exact hne t ht
  have hh' : ∀ t < T, ∀ x, h t x = 1 ∨ h t x = -1 := hh
  have main := adaboost_empirical_error_bound_v2 hmk S' y' hy'' T h hh' hne'
  rw [hEns, hErr] at main
  simp only [hE] at main
  exact main
