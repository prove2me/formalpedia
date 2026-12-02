-- Prove2me | Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
-- name    : SquareMaximality_Boundary_Windows2D
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:08:18.967232+00:00
-- url     : https://prove2.me/theorems/a905a424-8205-5072-a4e8-4708bf0e31df
-- title:
--   Windows2 D
-- statement:
--   Definitions and structural lemmas for Windows2 D, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open Windows
abbrev LatticePoint := ℕ × ℕ
def grid (R S : ℕ) : Finset LatticePoint := line R ×ˢ line S
def row (R : ℕ) (V : Finset LatticePoint) (y : ℕ) : Finset ℕ :=
  (line R).filter fun x => (x, y) ∈ V
def column (S : ℕ) (V : Finset LatticePoint) (x : ℕ) : Finset ℕ :=
  (line S).filter fun y => (x, y) ∈ V
def horizontalInternalRunCount (R S : ℕ) (V : Finset LatticePoint) : ℕ :=
  ∑ y ∈ line S, (internalRunStarts R (row R V y)).card
def verticalInternalRunCount (R S : ℕ) (V : Finset LatticePoint) : ℕ :=
  ∑ x ∈ line R, (internalRunStarts S (column S V x)).card
def rectangleWindow (x y p q : ℕ) : Finset LatticePoint :=
  window x p ×ˢ window y q
def horizontalWindowStarts (R S p : ℕ) (V : Finset LatticePoint) :
    Finset (Σ _y : ℕ, ℕ) :=
  (line S).sigma fun y => meetingWindowStarts R p (row R V y)
def horizontalSection (R S p : ℕ) (V : Finset LatticePoint) (x : ℕ) : Finset ℕ :=
  (line S).filter fun y => x ∈ meetingWindowStarts R p (row R V y)
def horizontalWindowStartsByColumn (R S p : ℕ) (V : Finset LatticePoint) :
    Finset (Σ _x : ℕ, ℕ) :=
  (validWindowStarts R p).sigma fun x => horizontalSection R S p V x
def vacancyByRows (R S : ℕ) (V : Finset LatticePoint) :
    Finset (Σ _y : ℕ, ℕ) :=
  (line S).sigma fun y => row R V y
def runStarts (L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (line L).filter fun a => a ∈ B ∧ (a = 0 ∨ a - 1 ∉ B)
def runMarked (L : ℕ) (B : Finset ℕ) (a : ℕ) : Prop :=
  a = 0 ∨ L ∈ intervalComponent L B a
def verticalRuns (R S : ℕ) (V : Finset LatticePoint) : Finset (Σ _x : ℕ, ℕ) :=
  (line R).sigma fun x => runStarts S (column S V x)
noncomputable def unmarkedVerticalRuns (R S : ℕ) (V : Finset LatticePoint) :
    Finset (Σ _x : ℕ, ℕ) := by
  classical
  exact (verticalRuns R S V).filter fun z =>
    ¬ runMarked S (column S V z.1) z.2
def verticalRunRelation (R S : ℕ) (V : Finset LatticePoint)
    (u v : ↑(verticalRuns R S V)) : Prop :=
  Nat.dist u.1.1 v.1.1 = 1 ∧
    ∃ yu ∈ intervalComponent S (column S V u.1.1) u.1.2,
      ∃ yv ∈ intervalComponent S (column S V v.1.1) v.1.2,
        Nat.dist yu yv ≤ 1
def fullVerticalRunGraph (R S : ℕ) (V : Finset LatticePoint) :
    SimpleGraph (↑(verticalRuns R S V)) :=
  SimpleGraph.fromRel (verticalRunRelation R S V)
def internalVerticalRuns (R S : ℕ) (V : Finset LatticePoint) :
    Finset (Σ _x : ℕ, ℕ) :=
  (line R).sigma fun x => internalRunStarts S (column S V x)
def windowInternalComponents (R S p : ℕ) (V : Finset LatticePoint) :
    Finset (Σ _x : ℕ, ℕ) :=
  (validWindowStarts R p).sigma fun x =>
    internalRunStarts S (horizontalSection R S p V x)
def SlidingWindowInjection (R S p : ℕ) (V : Finset LatticePoint) : Prop :=
  Nonempty
    (↑(windowInternalComponents R S p V) ↪
      ↑(unmarkedVerticalRuns R S V))
def meetingRectangleWindowStarts (R S p q : ℕ) (V : Finset LatticePoint) :
    Finset (Σ _x : ℕ, ℕ) :=
  (validWindowStarts R p).sigma fun x =>
    meetingWindowStarts S q (horizontalSection R S p V x)
end Boundary
end SquareMaximality


