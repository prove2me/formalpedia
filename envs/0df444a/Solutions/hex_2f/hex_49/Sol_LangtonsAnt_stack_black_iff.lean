-- Prove2me | solution 1 for LangtonsAnt.stack_black_iff
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:58.736+00:00
-- url     : https://prove2.me/submissions/db700b8e-ef1c-4c70-a315-425053f992d2

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
import Theorems.hex_9a.hex_ad.Thm_LangtonsAnt_stretchN_black_iff
import Theorems.hex_72.hex_58.Thm_LangtonsAnt_stretchN_col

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

theorem Layer.app_col (A : Layer) (σ : State) (y : Cell) : (A.app σ).col y = σ.col (A.pl y) :=
  stretchN_col A.L A.s A.n σ y

theorem stack_col : ∀ (As : List Layer) (σ : State) (y : Cell), (stack As σ).col y = σ.col (pls As y)
  | [], _, _ => rfl
  | A :: As, σ, y => by
    show (A.app (stack As σ)).col y = σ.col (pls As (A.pl y))
    rw [A.app_col, stack_col As σ]

/-! ### Transparency -/

section Lists

variable {L : Leveling} {lo hi : Int}

theorem pls_lev : ∀ {As : List Layer}, All (Transp L lo hi) As →
    ∀ z, lo ≤ L.lev z → L.lev z < hi → L.lev (pls As z) = L.lev z
  | [], _, _, _, _ => rfl
  | A :: As, h, z, h1, h2 => by
    have e := h.1.pl_lev z h1 h2
    show L.lev (pls As (A.pl z)) = L.lev z
    rw [pls_lev h.2 (A.pl z) (by omega) (by omega), e]

end Lists

/-! ### Stacks that commute with the run -/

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
theorem solution : ∀ {As : List Layer} {σ : State}, Stacked As →
    All (fun A => ∀ z, A.s - 4 ≤ A.L.lev z → A.L.lev z < A.s → σ.col z = false) As →
    ∀ y, (stack As σ).col y = true ↔ ∃ z, σ.col z = true ∧ mvs As z = y
| [], σ, _, _, y => ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, e⟩ => by rw [← e]; exact hz⟩
  | A :: As, σ, hst, hw, y => by
    have hfill : ∀ z, A.s - 4 ≤ A.L.lev z → A.L.lev z < A.s → (stack As σ).col z = false := by
      intro z h1 h2
      have e := pls_lev hst.1 z h1 h2
      rw [stack_col]
      exact hw.1 (pls As z) (by omega) (by omega)
    show (stretchN A.L A.s A.n (stack As σ)).col y = true ↔ ∃ z, σ.col z = true ∧ A.mv (mvs As z) = y
    rw [stretchN_black_iff A.L A.s A.n _ hfill y]
    constructor
    · rintro ⟨z', hz', e⟩
      obtain ⟨z, hz, e'⟩ := (solution hst.2 hw.2 z').mp hz'
      exact ⟨z, hz, by rw [e']; exact e⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨mvs As z, (solution hst.2 hw.2 _).mpr ⟨z, hz, rfl⟩, e⟩
