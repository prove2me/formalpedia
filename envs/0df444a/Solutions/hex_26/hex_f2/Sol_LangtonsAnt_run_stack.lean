-- Prove2me | solution 1 for LangtonsAnt.run_stack
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:18.8394+00:00
-- url     : https://prove2.me/submissions/0f2e3083-0a5e-4b04-918e-62a7b18ccd39

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
import Theorems.hex_f0.hex_77.Thm_LangtonsAnt_Safe_mono
import Theorems.hex_38.hex_a2.Thm_LangtonsAnt_mvs_ge
import Theorems.hex_ce.hex_4f.Thm_LangtonsAnt_mvs_lt
import Theorems.hex_11.hex_f5.Thm_LangtonsAnt_run_stretchN_safe
import Theorems.hex_7f.hex_6e.Thm_LangtonsAnt_stack_pos

/-
The Insertion Theorem for any number of stretches.

`Stretch.lean` proves the Insertion Theorem for one stretch and for two stretches that are
perpendicular or lie along the same leveling. Here the number of stretches is arbitrary, and two
of them may also have opposite directions.

A *layer* is a stretch: a leveling, a seam and a number of periods. A *stack* is a list of layers;
`stack As σ` applies them to the state `σ`, the last layer of the list first, so that the first
layer of the list is the outermost one.

The three mutual positions of two stretches (perpendicular, the same direction, opposite
directions) enter through one notion. A layer `A` is *transparent* for the levels `[lo, hi)` of a
leveling `L` (`Transp L lo hi A`) if, as far as these levels are concerned, the stretch `A` does
nothing: it keeps the `L`-levels of the cells there, commutes there with the translation by the
vector of `L`, and moves no cell across the two ends of the interval. A stack is `Stacked` if
every layer is transparent, on the four levels under the seam of every layer outside it.

Formalized here:

* `Transp.perp`, `Transp.above`, `Transp.below` : a layer is transparent for a perpendicular
  leveling on all levels, for its own leveling below its seam, and for the opposite leveling
  beyond its seam;
* `run_stack` : a run that crosses no seam commutes with a stacked stack (Lemma 3.2 for stacks);
* `seam_stack`, `CrossForward.through`, `CrossBackward.through` : the hypotheses of Lemmas 3.3 and 3.4
  for one layer survive the layers inside it;
* `GuardedL`, `insertionL` : a guard for a stack, with all hypotheses on the base run, and the
  Insertion Theorem: the run of the stretched state is the base run with the periods of every
  crossing inserted;
* `stack_agree`, `insertionL_pos`, `insertionL_highway` : if the guard ends in a state with a
  certificate of the Highway Lemma on a region that lies on one side of every seam, the stretched
  state is on the same highway, moved by the layers whose seams lie below the region;
* `stack_black_iff` : if the fill periods are white, the black cells of the stretched state are
  the black cells of the state, moved by the layers (the members of a family);
* `GuardedPerp.guardedL`, `GuardedPar.guardedL` : the guards of Theorem 3.8 are guards in the
  present sense, so that theorem is a special case.

As in `Stretch.lean`, nothing depends on the rule of the ant beyond `step`, or on the number 104.

A checker for these guards is in `CheckerMany.lean`, and families with three, four and five
stretches whose guards it has checked are in `FamiliesMany.lean`. The text that goes with this
file is Section 3.8 of `proofs/langtons_ant/two_black_cells.md`.
-/

namespace LangtonsAnt

/-! ### Layers and stacks -/

/-! ### Transparency -/

section Lists

variable {L : Leveling} {lo hi : Int}

end Lists

/-! ### Stacks that commute with the run -/

/-- A run that stays on one side of a seam does so in the state with the inner layers applied. -/
theorem Safe.through {L : Leveling} {s : Int} {k : Nat} {σ : State} {As : List Layer}
    (ht : All (Transp L (s - 4) s) As)
    (hrun : ∀ i, i ≤ k → run i (stack As σ) = stack As (run i σ))
    (h : Safe L s k σ) : Safe L s k (stack As σ) := by
  have hpos : ∀ i, i ≤ k → (run i (stack As σ)).pos = mvs As (run i σ).pos :=
    fun i hi => by rw [hrun i hi, stack_pos]
  rcases h with ⟨h1, h2⟩ | h1
  · left
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hpos i (by omega)]
      exact mvs_lt ht (Int.le_refl _) (by omega) _ (h1 i hi)
    · rw [hpos k (Nat.le_refl k)]
      exact mvs_lt ht (by omega) (Int.le_refl _) _ h2
  · right
    intro i hi
    rw [hpos i hi]
    exact mvs_ge ht (by omega) (Int.le_refl _) _ (h1 i hi)

/-! ### The rules of one layer, seen through the layers inside it -/

/-! ### The outer layers during the inserted periods -/

/-! ### The guard and the Insertion Theorem -/

/-! ### The cells of the ant of the stretched run -/

/-! ### The highway -/

/-! ### The members of a family are the stretched states -/

/-! ### The three mutual positions of two stretches -/

/-! ### Stacks of the three kinds -/

/-! ### Theorem 3.8 as a special case -/

end LangtonsAnt

open LangtonsAnt in
theorem solution : ∀ {As : List Layer} (k : Nat) {σ : State}, Stacked As →
    All (fun A => Safe A.L A.s k σ) As → run k (stack As σ) = stack As (run k σ)
| [], _, _, _, _ => rfl
  | A :: As, k, σ, hst, hs => by
    have hrun : ∀ i, i ≤ k → run i (stack As σ) = stack As (run i σ) :=
      fun i hi => solution i hst.2 (hs.2.imp (fun _ hB => hB.mono hi))
    have hA : Safe A.L A.s k (stack As σ) := Safe.through hst.1 hrun hs.1
    show run k (stretchN A.L A.s A.n (stack As σ)) = stretchN A.L A.s A.n (stack As (run k σ))
    rw [run_stretchN_safe hA A.n, hrun k (Nat.le_refl k)]
