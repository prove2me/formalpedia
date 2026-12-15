-- Prove2me | solution 1 for MindUpload.SharedOffsetAuc.exactPooledRankingCheckUnderSharedOffset
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-15T02:09:37.511596+00:00
-- url     : https://prove2.me/submissions/e1fe433e-5968-46d3-af19-afa70ccb5fe3

import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega


theorem solution
    (inc dec : List ℤ) (lo hi : ℤ) (target : ℕ) :
    let tally : ℤ → ℕ := fun t =>
      (inc.map (fun b => if b < t then 2 else if t = b then 1 else 0)).sum +
      (dec.map (fun b => if t < b then 2 else if t = b then 1 else 0)).sum
    let C := lo :: (inc ++ dec).flatMap (fun b => [b, b+1])
    (∀ t, lo ≤ t → t ≤ hi → target ≤ tally t) ↔
    (∀ t ∈ C, lo ≤ t → t ≤ hi → target ≤ tally t) := by

  dsimp only
  constructor
  · intro h t _ hlo hhi
    exact h t hlo hhi
  · intro h t hlo hhi
    have step : ∀ (xs : List ℤ) (f : ℤ → ℕ) (g : ℤ → ℕ),
        (∀ b ∈ xs, f b = g b) → (xs.map f).sum = (xs.map g).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons b xs ih =>
        intro f g he
        simp only [List.map_cons, List.sum_cons]
        rw [he b (by simp), ih f g (fun x hx => he x (by simp [hx]))]
    have go : ∀ (n : ℕ) (u : ℤ), (u - lo).toNat = n → lo ≤ u → u ≤ hi →
       target ≤ (inc.map (fun b => if b < u then 2 else if u = b then 1 else 0)).sum +
                (dec.map (fun b => if u < b then 2 else if u = b then 1 else 0)).sum := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro u hn hu hu'
        by_cases hc : u ∈ lo :: (inc ++ dec).flatMap (fun b => [b, b+1])
        · exact h u hc hu hu'
        have hlu : lo < u := by
          have hne : u ≠ lo := by intro e; subst u; exact hc (by simp)
          omega
        have avoid (b : ℤ) (hb : b ∈ inc ++ dec) : u ≠ b ∧ u ≠ b+1 := by
          constructor <;> intro he <;> apply hc <;>
            exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b,hb,by simp [he]⟩)
        have hi' := ih (u - 1 - lo).toNat (by omega) (u-1) rfl (by omega) (by omega)
        have he₁ : (inc.map (fun b => if b < u-1 then 2 else if u-1 = b then 1 else 0)).sum =
                   (inc.map (fun b => if b < u then 2 else if u = b then 1 else 0)).sum := by
          apply step
          intro b hb
          obtain ⟨h1,h2⟩ := avoid b (List.mem_append_left dec hb)
          by_cases hlt : b < u
          · have hlt' : b < u-1 := by omega
            simp [hlt,hlt']
          · have hlt' : ¬ b < u-1 := by omega
            have hne : u-1 ≠ b := by omega
            simp [hlt,hlt',h1,hne]
        have he₂ : (dec.map (fun b => if u-1 < b then 2 else if u-1 = b then 1 else 0)).sum =
                   (dec.map (fun b => if u < b then 2 else if u = b then 1 else 0)).sum := by
          apply step
          intro b hb
          obtain ⟨h1,h2⟩ := avoid b (List.mem_append_right inc hb)
          by_cases hlt : u < b
          · have hlt' : u-1 < b := by omega
            simp [hlt,hlt']
          · have hlt' : ¬ u-1 < b := by omega
            have hne : u-1 ≠ b := by omega
            simp [hlt,hlt',h1,hne]
        simpa only [he₁, he₂] using hi'
    exact go (t-lo).toNat t rfl hlo hhi
