-- Prove2me | Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
-- name    : LangtonsAnt_StretchMany
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:12:43.835414+00:00
-- url     : https://prove2.me/theorems/cb57fa64-9079-55eb-9f2d-cdbb4b4ad64e
-- title:
--   Langton's ant — StretchMany definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/StretchMany.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Stacked multi-corridor leveling, transparency and perpendicularity conditions, and the multi-corridor Insertion Theorem (`insertionL`).
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_StretchMany`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch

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

/-- A stretch: a leveling, a seam, and the number of inserted periods. -/
structure Layer where
  L : Leveling
  s : Int
  n : Nat

/-- The same stretch with another seam. -/
def Layer.withSeam (A : Layer) (s' : Int) : Layer := ⟨A.L, s', A.n⟩

/-- The stretch, applied to a state. -/
def Layer.app (A : Layer) (σ : State) : State := stretchN A.L A.s A.n σ

/-- What the stretch does to a cell (the map `S` of Definition 3.1). -/
def Layer.mv (A : Layer) (z : Cell) : Cell := moveCell A.L A.s A.n z

/-- The cell whose color a cell of the stretched state has. -/
def Layer.pl (A : Layer) (y : Cell) : Cell := y - Cell.nsmul (shiftCount A.s A.n (A.L.lev y)) A.L.u

theorem Layer.mv_low (A : Layer) {z : Cell} (h : A.L.lev z < A.s) : A.mv z = z := by
  show (if A.L.lev z < A.s then z else z + Cell.nsmul A.n A.L.u) = z
  rw [if_pos h]

/-- The stack: the layers of the list, the last one applied first. -/
def stack : List Layer → State → State
  | [], σ => σ
  | A :: As, σ => A.app (stack As σ)

/-- What the stack does to a cell. -/
def mvs : List Layer → Cell → Cell
  | [], z => z
  | A :: As, z => A.mv (mvs As z)

/-- The cell whose color a cell of the stacked state has. -/
def pls : List Layer → Cell → Cell
  | [], y => y
  | A :: As, y => pls As (A.pl y)

theorem stack_append : ∀ (Bs Cs : List Layer) (σ : State), stack (Bs ++ Cs) σ = stack Bs (stack Cs σ)
  | [], _, _ => rfl
  | B :: Bs, Cs, σ => by
    show B.app (stack (Bs ++ Cs) σ) = B.app (stack Bs (stack Cs σ))
    rw [stack_append Bs Cs σ]

/-- Every layer of the list has the property. -/
def All (p : Layer → Prop) : List Layer → Prop
  | [] => True
  | A :: As => p A ∧ All p As

theorem All.imp {p q : Layer → Prop} (h : ∀ A, p A → q A) : ∀ {As : List Layer}, All p As → All q As
  | [], _ => trivial
  | _ :: _, hp => ⟨h _ hp.1, All.imp h hp.2⟩

theorem All.right {p : Layer → Prop} : ∀ {Bs Cs : List Layer}, All p (Bs ++ Cs) → All p Cs
  | [], _, h => h
  | _ :: _, _, h => All.right h.2

/-! ### Transparency -/

/-- The layer `A` is transparent for the levels `[lo, hi)` of the leveling `L`: on these levels it
keeps the `L`-levels and commutes with the translation by the vector of `L`, and it moves no cell
from below the interval into it or beyond, or from above it into it or below. -/
structure Transp (L : Leveling) (lo hi : Int) (A : Layer) : Prop where
  pl_lev : ∀ z, lo ≤ L.lev z → L.lev z < hi → L.lev (A.pl z) = L.lev z
  pl_sub : ∀ z, lo + 4 ≤ L.lev z → L.lev z < hi → A.pl (z - L.u) = A.pl z - L.u
  mv_lev : ∀ p, lo ≤ L.lev p → L.lev p < hi → L.lev (A.mv p) = L.lev p
  mv_add : ∀ p, lo ≤ L.lev p → L.lev p + 4 < hi → A.mv (p + L.u) = A.mv p + L.u
  mv_lo : ∀ p, L.lev p < lo → L.lev (A.mv p) < lo
  mv_hi : ∀ p, hi ≤ L.lev p → hi ≤ L.lev (A.mv p)

section Lists

variable {L : Leveling} {lo hi : Int}

end Lists

/-! ### Stacks that commute with the run -/

/-- Every layer is transparent, on the four levels under the seam, for the layers inside it. -/
def Stacked : List Layer → Prop
  | [] => True
  | A :: As => All (Transp A.L (A.s - 4) A.s) As ∧ Stacked As

theorem Stacked.right : ∀ {Bs Cs : List Layer}, Stacked (Bs ++ Cs) → Stacked Cs
  | [], _, h => h
  | _ :: _, _, h => Stacked.right h.2

/-! ### The rules of one layer, seen through the layers inside it -/

/-! ### The outer layers during the inserted periods -/

/-- During a block of `P` steps the ant is on one side of the seam `b` of the leveling `LB`, clear
of the four levels under it, and the translation by `u` does not lead from this side to the
other. This is what a layer outside a crossing has to satisfy. -/
def Side (LB : Leveling) (b : Int) (u : Cell) (P : Nat) (τ : State) : Prop :=
  ((∀ i, i ≤ P → LB.lev (run i τ).pos < b - 4) ∧ ∀ p, LB.lev p < b - 4 → LB.lev (p + u) < b - 4) ∨
  ((∀ i, i ≤ P → b ≤ LB.lev (run i τ).pos) ∧ ∀ p, b ≤ LB.lev p → b ≤ LB.lev (p + u))

/-! ### The guard and the Insertion Theorem -/

/-- A guard for a stack, as a derivation. `GuardedL P σ As₀ τ As K` says that the run of `σ`,
started with the seams of `As₀`, has reached the state `τ` with the seams of `As`, and that `K`
steps are inserted by the crossings so far (`P n` for a crossing of a layer with `n` periods).

A rule moves one layer `A` of the stack `Bs ++ A :: Cs`; the layers `Bs` are outside it and the
layers `Cs` inside. All hypotheses are about the base run and about the seams:

* a step crosses no seam;
* a seam is moved through levels on which the coloring is periodic and on which the inner layers
  are transparent;
* during the block of a crossing the ant crosses no inner seam, the inner layers are transparent
  on the levels of the crossing, and the ant is on one side of every outer seam, a side that the
  vector of the crossing does not leave;
* after every change of a seam the stack is `Stacked` again. -/
inductive GuardedL (P : Nat) (σ : State) (As₀ : List Layer) : State → List Layer → Nat → Prop
  | start : Stacked As₀ → GuardedL P σ As₀ σ As₀ 0
  | step {τ : State} {As : List Layer} {K : Nat} : GuardedL P σ As₀ τ As K →
      All (fun A => Safe A.L A.s 1 τ) As → GuardedL P σ As₀ (step τ) As K
  | seamUp {τ : State} {Bs Cs : List Layer} {A : Layer} {K : Nat} (s' : Int) :
      GuardedL P σ As₀ τ (Bs ++ A :: Cs) K → A.s ≤ s' →
      (∀ z, A.s ≤ A.L.lev z → A.L.lev z < s' → τ.col z = τ.col (z - A.L.u)) →
      (A.L.lev τ.pos < A.s ∨ s' ≤ A.L.lev τ.pos) →
      All (Transp A.L (A.s - 4) s') Cs →
      Stacked (Bs ++ A.withSeam s' :: Cs) →
      GuardedL P σ As₀ τ (Bs ++ A.withSeam s' :: Cs) K
  | seamDown {τ : State} {Bs Cs : List Layer} {A : Layer} {K : Nat} (s' : Int) :
      GuardedL P σ As₀ τ (Bs ++ A :: Cs) K → s' ≤ A.s →
      (∀ z, s' ≤ A.L.lev z → A.L.lev z < A.s → τ.col z = τ.col (z - A.L.u)) →
      (A.L.lev τ.pos < s' ∨ A.s ≤ A.L.lev τ.pos) →
      All (Transp A.L (s' - 4) A.s) Cs →
      Stacked (Bs ++ A.withSeam s' :: Cs) →
      GuardedL P σ As₀ τ (Bs ++ A.withSeam s' :: Cs) K
  | forward {τ : State} {Bs Cs : List Layer} {A : Layer} {K : Nat} (s' : Int) :
      GuardedL P σ As₀ τ (Bs ++ A :: Cs) K →
      CrossForward A.L P τ s' A.s →
      All (fun C => Safe C.L C.s P τ) Cs →
      All (Transp A.L (s' - 4) A.s) Cs →
      All (fun B => Side B.L B.s A.L.u P τ) Bs →
      Stacked (Bs ++ A.withSeam s' :: Cs) →
      GuardedL P σ As₀ τ (Bs ++ A.withSeam s' :: Cs) (K + P * A.n)
  | backward {τ : State} {Bs Cs : List Layer} {A : Layer} {K : Nat} (s' : Int) :
      GuardedL P σ As₀ τ (Bs ++ A :: Cs) K →
      CrossBackward A.L P τ A.s s' →
      All (fun C => Safe C.L C.s P τ) Cs →
      All (Transp A.L (A.s - 4) s') Cs →
      All (fun B => Side B.L B.s A.L.u P τ) Bs →
      Stacked (Bs ++ A.withSeam s' :: Cs) →
      GuardedL P σ As₀ τ (Bs ++ A.withSeam s' :: Cs) (K + P * A.n)

/-! ### The cells of the ant of the stretched run -/

/-! ### The highway -/

theorem Cell.add_assoc (a b c : Cell) : a + b + c = a + (b + c) := by
  apply Cell.ext <;> simp <;> omega

/-- The region `R` lies on one side of every seam of the stack. -/
def Sided (R : Cell → Prop) (As : List Layer) : Prop :=
  All (fun A => (∀ z, R z → A.L.lev z < A.s) ∨ (∀ z, R z → A.s ≤ A.L.lev z)) As

/-! ### The members of a family are the stretched states -/

/-! ### The three mutual positions of two stretches -/

/-- Two levelings with opposite levels, as those of the drifts `v` and `-v`. -/
structure Opp (L L' : Leveling) : Prop where
  lev : ∀ z, L'.lev z = - L.lev z

/-- The side condition of a crossing for an outer layer with a perpendicular leveling. -/
theorem Side.perp {LB L : Leveling} (h : Perp LB L) {b : Int} {P : Nat} {τ : State} (hc : Clear LB b P τ) :
    Side LB b L.u P τ := by
  rcases hc with hc | hc
  · exact Or.inl ⟨hc, fun p hp => by rw [h.lev₁]; exact hp⟩
  · exact Or.inr ⟨hc, fun p hp => by rw [h.lev₁]; exact hp⟩

/-- The side condition for an outer layer with the same leveling: the block is at or above its seam. -/
theorem Side.same {L : Leveling} {b : Int} {P : Nat} {τ : State}
    (hc : ∀ i, i ≤ P → b ≤ L.lev (run i τ).pos) : Side L b L.u P τ :=
  Or.inr ⟨hc, fun p hp => by rw [L.lev_add]; omega⟩

/-! ### Stacks of the three kinds -/

/-! ### Theorem 3.8 as a special case -/

end LangtonsAnt


