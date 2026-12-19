-- Prove2me | solution 1 for P04_QueryTraceNecessity
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:25:38.984621+00:00
-- url     : https://prove2.me/submissions/c1366f5d-8cc5-4e93-a7b3-8eeb3c5e5cbf

import Definitions.hex_e2.hex_1a.Def_P04_QueryTraceNecessityModel

open TraceNecessity

theorem solution : TraceNecessity.Statement := by
  have agreement (t : Tree) (s u : Nat → Bool)
      (h : ∀ a, a ∈ trace s t → s a = u a) : eval s t = eval u t := by
    induction t with
    | leaf b => rfl
    | query a y n iy ino =>
      have ha : s a = u a := h a (by simp [trace])
      cases hs : s a with
      | false =>
        have hu : u a = false := ha.symm.trans hs
        simp only [eval, hs, hu, Bool.false_eq_true, ↓reduceIte]
        exact ino (fun k hk => h k (by simp [trace, hs, hk]))
      | true =>
        have hu : u a = true := ha.symm.trans hs
        simp only [eval, hs, hu, ↓reduceIte]
        exact iy (fun k hk => h k (by simp [trace, hs, hk]))
  have necessary (t : Tree) (s u : Nat → Bool) (a : Nat)
      (hoff : ∀ b, b ≠ a → s b = u b) (hdiff : eval s t ≠ eval u t) :
      a ∈ trace s t := by
    by_cases hin : a ∈ trace s t
    · exact hin
    · exfalso
      apply hdiff
      apply agreement
      intro b hb
      apply hoff
      intro e
      subst b
      exact hin hb
  refine ⟨agreement, necessary, ?_⟩
  intro t s as hs a ha
  obtain ⟨u, hoff, hdiff⟩ := hs a ha
  exact necessary t s u a hoff hdiff

#print axioms solution
