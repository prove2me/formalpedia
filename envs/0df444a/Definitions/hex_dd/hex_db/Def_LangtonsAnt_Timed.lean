-- Prove2me | Definitions.hex_dd.hex_db.Def_LangtonsAnt_Timed
-- name    : LangtonsAnt_Timed
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:12:43.625808+00:00
-- url     : https://prove2.me/theorems/dddbadde-73d5-5b73-8bd9-5859a7baad0a
-- title:
--   Langton's ant — Timed definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/Timed.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Timed corridor guards and explicit entry/exit time bookkeeping along stretched highways.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_Timed`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Timed.lean

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch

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

/-- A guard with the number of steps of the base run and a set of cells that contains the cells
of the ant of the stretched run. The rules are those of `GuardedV`; `weaken` enlarges the set. -/
inductive GuardedT (L : Leveling) (P n : Nat) (σ : State) (s : Int) :
    Nat → State → Int → Nat → (Cell → Prop) → Prop
  | start : GuardedT L P n σ s 0 σ s 0 (fun _ => False)
  | low {k : Nat} {τ : State} {s' : Int} {m : Nat} {V : Cell → Prop} :
      GuardedT L P n σ s k τ s' m V →
      L.lev τ.pos < s' - 4 → L.lev (step τ).pos < s' →
      GuardedT L P n σ s (k + 1) (step τ) s' m (fun z => V z ∨ z = τ.pos)
  | high {k : Nat} {τ : State} {s' : Int} {m : Nat} {V : Cell → Prop} :
      GuardedT L P n σ s k τ s' m V →
      s' ≤ L.lev τ.pos → s' ≤ L.lev (step τ).pos →
      GuardedT L P n σ s (k + 1) (step τ) s' m (fun z => V z ∨ z = τ.pos + Cell.nsmul n L.u)
  | seamUp {k : Nat} {τ : State} {s' s'' : Int} {m : Nat} {V : Cell → Prop} :
      GuardedT L P n σ s k τ s' m V →
      s' ≤ s'' → (∀ z, s' ≤ L.lev z → L.lev z < s'' → τ.col z = τ.col (z - L.u)) →
      (L.lev τ.pos < s' ∨ s'' ≤ L.lev τ.pos) → GuardedT L P n σ s k τ s'' m V
  | seamDown {k : Nat} {τ : State} {s' s'' : Int} {m : Nat} {V : Cell → Prop} :
      GuardedT L P n σ s k τ s' m V →
      s'' ≤ s' → (∀ z, s'' ≤ L.lev z → L.lev z < s' → τ.col z = τ.col (z - L.u)) →
      (L.lev τ.pos < s'' ∨ s' ≤ L.lev τ.pos) → GuardedT L P n σ s k τ s'' m V
  | forward {k : Nat} {τ : State} {s' s'' : Int} {m : Nat} {V : Cell → Prop} :
      GuardedT L P n σ s k τ s' m V →
      CrossForward L P τ s'' s' →
      GuardedT L P n σ s k τ s'' (m + 1)
        (fun z => V z ∨ ∃ j i, j < n ∧ i < P ∧ z = (run i τ).pos + Cell.nsmul j L.u)
  | backward {k : Nat} {τ : State} {s' s'' : Int} {m : Nat} {V : Cell → Prop} :
      GuardedT L P n σ s k τ s' m V →
      CrossBackward L P τ s' s'' →
      GuardedT L P n σ s k τ s'' (m + 1)
        (fun z => V z ∨ ∃ j i, j < n ∧ i < P ∧ z = (run i τ).pos + Cell.nsmul (n - j) L.u)
  | weaken {k : Nat} {τ : State} {s' : Int} {m : Nat} {V V' : Cell → Prop} :
      GuardedT L P n σ s k τ s' m V → (∀ z, V z → V' z) → GuardedT L P n σ s k τ s' m V'

end LangtonsAnt


