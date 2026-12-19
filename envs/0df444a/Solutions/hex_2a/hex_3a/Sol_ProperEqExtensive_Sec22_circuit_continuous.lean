-- Prove2me | solution 1 for ProperEqExtensive.Sec22.circuit_continuous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:07:15.958805+00:00
-- url     : https://prove2.me/submissions/93546419-7d92-49fe-bc48-ebaf8355ace6

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

lemma extend_cont {n : ℕ} (k : ℕ) : Continuous (fun x : Fin n → ℝ => Circuit.extend x k) := by
  unfold Circuit.extend
  by_cases h : k < n
  · simp only [h, dite_true]; exact continuous_apply _
  · simp only [h, dite_false]; exact continuous_const

lemma eval_cont {n : ℕ} (g : Gate) (F : (Fin n → ℝ) → List ℝ)
    (hF : ∀ i, Continuous fun x => (F x).getD i 0) :
    Continuous fun x => g.eval (Circuit.extend x) (F x) := by
  cases g with
  | input k => exact extend_cont k
  | const q => exact continuous_const
  | add a b => exact (hF a).add (hF b)
  | sub a b => exact (hF a).sub (hF b)
  | mul a b => exact (hF a).mul (hF b)
  | max a b => exact (hF a).max (hF b)
  | min a b => exact (hF a).min (hF b)

lemma snoc_cont {n : ℕ} (F : (Fin n → ℝ) → List ℝ) (e : (Fin n → ℝ) → ℝ) (L : ℕ)
    (hL : ∀ x, (F x).length = L) (hF : ∀ i, Continuous fun x => (F x).getD i 0)
    (he : Continuous e) : ∀ i, Continuous fun x => (F x ++ [e x]).getD i 0 := by
  intro i
  by_cases h1 : i < L
  · have : (fun x => (F x ++ [e x]).getD i 0) = fun x => (F x).getD i 0 :=
      funext fun x => List.getD_append _ _ _ _ (by rw [hL]; exact h1)
    rw [this]; exact hF i
  · have h2 : ∀ x, (F x ++ [e x]).getD i 0 = [e x].getD (i - L) 0 := fun x => by
      rw [List.getD_append_right _ _ _ _ (by rw [hL]; omega), hL]
    simp only [h2]
    rcases Nat.eq_zero_or_pos (i - L) with h | h
    · simp only [h, List.getD_cons_zero]; exact he
    · obtain ⟨k, hk⟩ : ∃ k, i - L = k + 1 := ⟨i - L - 1, by omega⟩
      simp only [hk, List.getD_cons_succ, List.getD_nil]; exact continuous_const

lemma foldl_cont {n : ℕ} (gs : List Gate) : ∀ (F : (Fin n → ℝ) → List ℝ) (L : ℕ),
    (∀ x, (F x).length = L) → (∀ i, Continuous fun x => (F x).getD i 0) →
    ∀ i, Continuous fun x =>
      (gs.foldl (fun vals g => vals ++ [g.eval (Circuit.extend x) vals]) (F x)).getD i 0 := by
  induction gs with
  | nil => intro F L _ hF; simpa using hF
  | cons g gs ih =>
    intro F L hL hF
    simp only [List.foldl_cons]
    exact ih (fun x => F x ++ [g.eval (Circuit.extend x) (F x)]) (L + 1)
      (fun x => by simp [hL]) (snoc_cont F _ L hL hF (eval_cont g F hF))

theorem circuit_continuous' (C : Circuit) (n p : ℕ) :
    Continuous (fun x : Fin n → ℝ => C.toFun p x) := by
  refine continuous_pi fun o => ?_
  have := foldl_cont (n := n) C.gates (fun _ => []) 0 (fun _ => rfl)
    (fun i => by simp only [List.getD_nil]; exact continuous_const) (C.outs.getD o 0)
  simpa [Circuit.toFun, Circuit.outVal, Circuit.values] using this

end ProperEqExtensive.Sec22

open ProperEqExtensive in
theorem solution (C : Circuit) (n p : ℕ) :
    Continuous (fun x : Fin n → ℝ => C.toFun p x) :=
  ProperEqExtensive.Sec22.circuit_continuous' C n p
