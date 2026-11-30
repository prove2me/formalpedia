-- Prove2me | solution 1 for FoundationsML.MultiClass.ddag_list_evaluation_path
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:15:26.833248+00:00
-- url     : https://prove2.me/submissions/bf58b596-41cb-4f70-b64f-ff303d7cdcdf

import Mathlib

theorem solution (N : ℕ) (hN : 1 ≤ N) (g : ℕ → ℕ → Bool) :
    -- list state `[i, k]`; `g i k = true` means the `ik`-node eliminates class `i`,
    -- `g i k = false` means it eliminates class `k`
    let step : ℕ × ℕ → ℕ × ℕ := fun s => if g s.1 s.2 then (s.1 + 1, s.2) else (s.1, s.2 - 1)
    let st : ℕ → ℕ × ℕ := fun t => step^[t] (0, N - 1)
    -- (1) after `t ≤ N - 1` evaluations the list is the contiguous block `[i, k]` of `N - t` classes
    (∀ t ≤ N - 1, (st t).1 ≤ (st t).2 ∧ (st t).2 < N ∧ (st t).2 - (st t).1 = N - 1 - t) ∧
    -- (2) after `N - 1` evaluations a single class remains
    (st (N - 1)).1 = (st (N - 1)).2 ∧
    -- (3) the output is `y` iff every `y`-node on the evaluation path prefers `y`
    (∀ y < N, (st (N - 1)).1 = y ↔
      ∀ t < N - 1, ((st t).1 = y → g (st t).1 (st t).2 = false) ∧
        ((st t).2 = y → g (st t).1 (st t).2 = true)) := by
  intro step st
  have hsucc : ∀ t, st (t + 1) = step (st t) := fun t => by
    simp only [st]; rw [Function.iterate_succ_apply']
  have h1 : ∀ t ≤ N - 1, (st t).1 ≤ (st t).2 ∧ (st t).2 < N ∧ (st t).2 - (st t).1 = N - 1 - t := by
    intro t
    induction t with
    | zero => intro _; simp [st]; omega
    | succ t ih =>
      intro ht
      obtain ⟨a, b, c⟩ := ih (by omega)
      rw [hsucc]
      simp only [step]
      split_ifs <;> simp <;> omega
  refine ⟨h1, ?_, fun y hy => ?_⟩
  · obtain ⟨a, _, c⟩ := h1 (N - 1) le_rfl
    omega
  · -- invariant: `y` is in the list at time `t` iff all earlier `y`-nodes preferred `y`
    have inv : ∀ t ≤ N - 1, ((st t).1 ≤ y ∧ y ≤ (st t).2) ↔
        ∀ s < t, ((st s).1 = y → g (st s).1 (st s).2 = false) ∧
          ((st s).2 = y → g (st s).1 (st s).2 = true) := by
      intro t
      induction t with
      | zero => intro _; simp [st]; omega
      | succ t ih =>
        intro ht
        have iht := ih (by omega)
        obtain ⟨a, _, c⟩ := h1 t (by omega)
        have hlt : (st t).1 < (st t).2 := by omega
        rw [hsucc]
        constructor
        · intro hy'
          have hin : (st t).1 ≤ y ∧ y ≤ (st t).2 := by
            simp only [step] at hy'
            split_ifs at hy' <;> simp at hy' <;> omega
          intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | hs
          · exact iht.1 hin s hs
          · subst hs
            simp only [step] at hy'
            constructor
            · intro he
              cases hg : g (st s).1 (st s).2
              · rfl
              · rw [hg] at hy'; simp at hy'; omega
            · intro he
              cases hg : g (st s).1 (st s).2
              · rw [hg] at hy'; simp at hy'; omega
              · rfl
        · intro hall
          have hin := iht.2 fun s hs => hall s (by omega)
          obtain ⟨g1, g2⟩ := hall t (by omega)
          simp only [step]
          cases hg : g (st t).1 (st t).2
          · simp
            have : (st t).2 ≠ y := fun he => by rw [g2 he] at hg; exact absurd hg (by simp)
            omega
          · simp
            have : (st t).1 ≠ y := fun he => by rw [g1 he] at hg; exact absurd hg (by simp)
            omega
    obtain ⟨a, _, c⟩ := h1 (N - 1) le_rfl
    rw [← inv (N - 1) le_rfl]
    constructor
    · intro h; omega
    · intro h; omega
