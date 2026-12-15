-- Prove2me | solution 1 for LangtonsAnt.GuardedT.steps_high
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:53.211401+00:00
-- url     : https://prove2.me/submissions/86ff437d-76d6-4537-b512-e12617f20527

import Definitions.hex_dd.hex_db.Def_LangtonsAnt_Timed

/-
Guards with explicit times (`proofs/langtons_ant/two_black_cells.md`, Sections 4 and 6).

The covering argument needs to know *when* the ant of a stretched run stands *where*: "from the
time `t₁ + 104 n` on, the ant of the member `n` stands on cells of the following lists only".
`GuardedV` of `Stretch.lean` records the cells; here the number of steps of the base run is
recorded as well, so that the times of the stretched run are explicit.

* `GuardedT L P n σ s k τ s' m V` : the run of `σ`, started with the seam `s`, reaches `τ` after
  exactly `k` steps, with the seam `s'` and `m` crossings; `V` contains every cell on which the
  ant of the run of `stretchN L s n σ` stands before the time `k + P n m`.
* `insertionT` : Theorem 3.6 (1) and (2) with these times.
* `insertionT_from` : the same for a guard that is cut in two (formula (4.1) of the note).
* `GuardedT.steps_low`, `GuardedT.steps_high` : steps on one side of the seam.
-/

namespace LangtonsAnt

theorem run_succ_end : ∀ (n : Nat) (σ : State), run (n + 1) σ = step (run n σ)
  | 0, _ => rfl
  | n + 1, σ => by
    show run (n + 1) (step σ) = step (run n (step σ))
    exact run_succ_end n (step σ)

end LangtonsAnt

open LangtonsAnt in
theorem solution {L : Leveling} {P n : Nat} {σ : State} {s₀ : Int} {k : Nat} {τ : State}
    {s : Int} {m : Nat} {V : Cell → Prop} (hg : GuardedT L P n σ s₀ k τ s m V) :
    ∀ (j : Nat), (∀ i, i ≤ j → s ≤ L.lev (run i τ).pos) →
      GuardedT L P n σ s₀ (k + j) (run j τ) s m
        (fun z => V z ∨ ∃ i, i < j ∧ z = (run i τ).pos + Cell.nsmul n L.u)
| 0, _ => GuardedT.weaken hg (fun _ hz => Or.inl hz)
  | j + 1, hc => by
    have h1 := solution hg j (fun i hi => hc i (by omega))
    have h3 : s ≤ L.lev (step (run j τ)).pos := by
      have := hc (j + 1) (Nat.le_refl _)
      rw [run_succ_end] at this
      exact this
    have h2 := GuardedT.high h1 (hc j (by omega)) h3
    rw [run_succ_end]
    exact GuardedT.weaken h2 (fun z hz => by
      rcases hz with (hz | ⟨i, hi, e⟩) | e
      · exact Or.inl hz
      · exact Or.inr ⟨i, by omega, e⟩
      · exact Or.inr ⟨j, by omega, e⟩)
