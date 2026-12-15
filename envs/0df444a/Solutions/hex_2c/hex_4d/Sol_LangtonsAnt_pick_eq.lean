-- Prove2me | solution 1 for LangtonsAnt.pick_eq
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:05.622155+00:00
-- url     : https://prove2.me/submissions/5d507a9e-f9a1-4983-a981-f5124ae4d39f

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany

open LangtonsAnt in
theorem solution : ∀ (k : Nat) (cs : List Spec) {bs : List Spec} {x : Spec} {rest : List Spec},
    pick k cs = some (bs, x, rest) → cs = bs ++ x :: rest
| _, [], _, _, _, h => by simp [pick] at h
  | 0, a :: cs, bs, x, rest, h => by
    simp only [pick, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [← h1, ← h2, ← h3]
    rfl
  | k + 1, a :: cs, bs, x, rest, h => by
    cases hp : pick k cs with
    | none => simp [pick, hp] at h
    | some t =>
      obtain ⟨bs', x', rest'⟩ := t
      simp only [pick, hp, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [← h1, ← h2, ← h3, solution k cs hp]
      rfl
