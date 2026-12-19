-- Prove2me | solution 1 for ProperEqExtensive.Sec22.pl_value_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:27:56.512373+00:00
-- url     : https://prove2.me/submissions/5bb82803-2385-4fab-9bbd-dd469427ca9a

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

theorem ml_foldl_len {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α) :
    (l.foldl (fun vals g => vals ++ [f vals g]) acc).length = acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons g l ih => simp [List.foldl_cons, ih]; omega

theorem ml_foldl_prefix {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α) :
    ∃ r, l.foldl (fun vals g => vals ++ [f vals g]) acc = acc ++ r := by
  induction l generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons g l ih =>
    obtain ⟨r, hr⟩ := ih (acc ++ [f acc g])
    exact ⟨[f acc g] ++ r, by simp [List.foldl_cons, hr]⟩

theorem ml_foldl_get {α : Type} (f : List α → Gate → α) (l : List Gate) (acc : List α)
    (j : ℕ) (hj : j < l.length) :
    (l.foldl (fun vals g => vals ++ [f vals g]) acc)[acc.length + j]? =
      some (f ((l.foldl (fun vals g => vals ++ [f vals g]) acc).take (acc.length + j)) l[j]) := by
  induction l generalizing acc j with
  | nil => simp at hj
  | cons g l ih =>
    cases j with
    | zero =>
      obtain ⟨r, hr⟩ := ml_foldl_prefix f l (acc ++ [f acc g])
      rw [List.foldl_cons, hr]
      simp
    | succ j =>
      have := ih (acc ++ [f acc g]) j (by simpa using hj)
      simp only [List.length_append, List.length_singleton] at this
      have e : acc.length + (j + 1) = acc.length + 1 + j := by omega
      rw [List.foldl_cons, e, this]
      simp

theorem ml_values_get (C : Circuit) (inp : ℕ → ℝ) (j : ℕ) (hj : j < C.gates.length) :
    (C.values inp)[j]? = some (C.gates[j].eval inp ((C.values inp).take j)) := by
  have := ml_foldl_get (fun vals g => Gate.eval inp vals g) C.gates [] j hj
  simpa [Circuit.values] using this

theorem ml_supports_get (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    C.supports[j]? = some (C.gates[j].supp (C.supports.take j)) := by
  have := ml_foldl_get (fun acc g => Gate.supp acc g) C.gates [] j hj
  simpa [Circuit.supports] using this

theorem ml_vstep (C : Circuit) (inp : ℕ → ℝ) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (ha : ∀ a ∈ g.args, a < j) :
    (C.values inp).getD j 0 = g.eval inp (C.values inp) := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  rw [List.getD_eq_getElem?_getD, ml_values_get C inp j hj, hgj]
  cases g <;> simp_all [Gate.eval, Gate.args, List.getD_eq_getElem?_getD]

theorem ml_sstep (C : Circuit) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (ha : ∀ a ∈ g.args, a < j) :
    C.supports.getD j ∅ = g.supp C.supports := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  rw [List.getD_eq_getElem?_getD, ml_supports_get C j hj, hgj]
  cases g <;> simp_all [Gate.supp, Gate.args, List.getD_eq_getElem?_getD, List.getElem?_take]


theorem ml_len (C : Circuit) (inp : ℕ → ℝ) : (C.values inp).length = C.gates.length := by
  have := ml_foldl_len (fun vals g => Gate.eval inp vals g) C.gates []
  simpa [Circuit.values] using this

theorem pl_value_bound' (C : Circuit) (hW : C.WellFormed) (hPL : C.IsPL) (Q : ℝ) (hQ1 : 1 ≤ Q)
    (hQ : ∀ q : ℚ, Gate.const q ∈ C.gates → |(q : ℝ)| ≤ Q) (inp : ℕ → ℝ)
    (hinp : ∀ k, |inp k| ≤ 1) (j : ℕ) :
    |(C.values inp).getD j 0| ≤ (2 * Q) ^ (j + 1) := by
  have h2Q : (1 : ℝ) ≤ 2 * Q := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → (2 * Q) ^ a ≤ (2 * Q) ^ b := fun a b h => pow_le_pow_right₀ h2Q h
  have hpos : ∀ a : ℕ, 0 ≤ (2 * Q) ^ a := fun a => by positivity
  have hstep : ∀ j : ℕ, 2 * (2 * Q) ^ j ≤ (2 * Q) ^ (j + 1) := fun j => by
    rw [pow_succ]; nlinarith [hpos j]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j < C.gates.length
  · have hargs := (hW.1 j hj).2
    have hg : C.gates[j]? = some C.gates[j] := List.getElem?_eq_getElem hj
    rw [ml_vstep C _ j _ hg hargs]
    have hbin : ∀ a, a < j → |(C.values inp).getD a 0| ≤ (2 * Q) ^ j := fun a ha =>
      (ih a ha).trans (hmono _ _ (by omega))
    generalize hgj : C.gates[j] = g at hargs
    cases g with
    | input k =>
      simp only [Gate.eval]
      exact (hinp k).trans (one_le_pow₀ h2Q)
    | const q =>
      simp only [Gate.eval]
      have hm : Gate.const q ∈ C.gates := hgj ▸ List.getElem_mem hj
      calc |(q : ℝ)| ≤ Q := hQ q hm
        _ ≤ 2 * Q := by linarith
        _ = (2 * Q) ^ 1 := (pow_one _).symm
        _ ≤ (2 * Q) ^ (j + 1) := hmono _ _ (by omega)
    | add a b =>
      have ha := hbin a (hargs a (by simp [Gate.args]))
      have hb := hbin b (hargs b (by simp [Gate.args]))
      simp only [Gate.eval]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ 2 * (2 * Q) ^ j := by linarith
        _ ≤ _ := hstep j
    | sub a b =>
      have ha := hbin a (hargs a (by simp [Gate.args]))
      have hb := hbin b (hargs b (by simp [Gate.args]))
      simp only [Gate.eval]
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 2 * (2 * Q) ^ j := by linarith
        _ ≤ _ := hstep j
    | max a b =>
      have ha := hbin a (hargs a (by simp [Gate.args]))
      have hb := hbin b (hargs b (by simp [Gate.args]))
      simp only [Gate.eval]
      calc _ ≤ max |(C.values inp).getD a 0| |(C.values inp).getD b 0| := abs_max_le_max_abs_abs
        _ ≤ (2 * Q) ^ j := max_le ha hb
        _ ≤ _ := hmono _ _ (by omega)
    | min a b =>
      have ha := hbin a (hargs a (by simp [Gate.args]))
      have hb := hbin b (hargs b (by simp [Gate.args]))
      simp only [Gate.eval]
      calc _ ≤ max |(C.values inp).getD a 0| |(C.values inp).getD b 0| := abs_min_le_max_abs_abs
        _ ≤ (2 * Q) ^ j := max_le ha hb
        _ ≤ _ := hmono _ _ (by omega)
    | mul a b =>
      have haj := hargs a (by simp [Gate.args])
      have hbj := hargs b (by simp [Gate.args])
      have ha := hbin a haj
      have hb := hbin b hbj
      simp only [Gate.eval, abs_mul]
      have hconst : ∀ c, c < j → ∀ q : ℚ, C.gates[c]? = some (Gate.const q) →
          |(C.values inp).getD c 0| ≤ Q := by
        intro c _ q hq
        rw [ml_vstep C _ c _ hq (by simp [Gate.args])]
        simp only [Gate.eval]
        exact hQ q (List.mem_of_getElem? hq)
      rcases hPL j hj a b hgj with ⟨q, hq⟩ | ⟨q, hq⟩
      · have h1 := hconst a haj q hq
        calc _ ≤ Q * (2 * Q) ^ j := mul_le_mul h1 hb (abs_nonneg _) (by linarith)
          _ ≤ 2 * Q * (2 * Q) ^ j := by nlinarith [hpos j]
          _ = _ := by ring
      · have h1 := hconst b hbj q hq
        calc _ ≤ (2 * Q) ^ j * Q := mul_le_mul ha h1 (abs_nonneg _) (hpos j)
          _ ≤ 2 * Q * (2 * Q) ^ j := by nlinarith [hpos j]
          _ = _ := by ring
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [ml_len]; omega)]
    simp only [Option.getD_none, abs_zero]
    exact hpos _

end ProperEqExtensive.Sec22

open ProperEqExtensive in
theorem solution (C : Circuit) (hW : C.WellFormed) (hPL : C.IsPL) (Q : ℝ) (hQ1 : 1 ≤ Q)
    (hQ : ∀ q : ℚ, Gate.const q ∈ C.gates → |(q : ℝ)| ≤ Q) (inp : ℕ → ℝ)
    (hinp : ∀ k, |inp k| ≤ 1) (j : ℕ) :
    |(C.values inp).getD j 0| ≤ (2 * Q) ^ (j + 1) :=
  ProperEqExtensive.Sec22.pl_value_bound' C hW hPL Q hQ1 hQ inp hinp j
