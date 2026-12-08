-- Prove2me | Definitions.hex_29.hex_6b.Def_TCS500_Target_5682
-- name    : TCS500_Target_5682
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T18:00:49.61946+00:00
-- url     : https://prove2.me/theorems/296beb8f-02bc-5444-b334-42d6075c53b8
-- title:
--   Exact point reachability of rational piecewise-affine maps · formal model (TCS-5682)
-- statement:
--   Formal definitions for the TCS-5682 problem on Exact point reachability of rational piecewise-affine maps. The named proposition is the target of the corresponding public TCS500 theorem.
-- source:
--   TCS-5682. TCS500 Atlas. https://vaclavrozhon.github.io/atlas/#TCS-5682

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

set_option autoImplicit true

namespace AtlasA.AffineReachability

/-- A rational linear guard αx < β or αx ≤ β, with signed numerators
and positive denominators on valid instances. -/
structure Guard where
  coefficient : RawQ
  bound : RawQ
  strict : Bool

structure Piece where
  guards : List Guard
  slope : RawQ
  intercept : RawQ

def Guard.code (guard : Guard) : Bits :=
  tuple [[guard.strict], rawQCode guard.coefficient, rawQCode guard.bound]

def Piece.code (piece : Piece) : Bits :=
  tuple [tuple (piece.guards.map Guard.code), rawQCode piece.slope, rawQCode piece.intercept]

def instanceCode (pieces : List Piece) (start target : RawQ) : Bits :=
  tuple [tuple (pieces.map Piece.code), rawQCode start, rawQCode target]

def rationalValue (q : RawQ) : ℚ := (q.1 : ℚ) / q.2

/-- The same guards are evaluated over ℝ for global input validity and over
ℚ when tracing the orbit. A true strictness bit excludes the endpoint. -/
def Piece.applies {α : Type} [Mul α] [LT α] [LE α] [DecidableLT α] [DecidableLE α]
    (decode : RawQ → α) (piece : Piece) (x : α) : Bool :=
  piece.guards.all fun guard =>
    if guard.strict then decide (decode guard.coefficient * x < decode guard.bound)
    else decide (decode guard.coefficient * x ≤ decode guard.bound)

def Piece.image {α : Type} [Mul α] [Add α] (decode : RawQ → α)
    (piece : Piece) (x : α) : α := decode piece.slope * x + decode piece.intercept

def Piece.positiveDenominators (piece : Piece) : Prop :=
  0 < piece.slope.2 ∧ 0 < piece.intercept.2 ∧
    ∀ guard ∈ piece.guards, 0 < guard.coefficient.2 ∧ 0 < guard.bound.2

/-- Joint coverage, agreement on overlaps and the self-map condition hold
on the entire real unit interval, including both endpoints. -/
def valid (pieces : List Piece) (start target : RawQ) : Prop :=
  0 < start.2 ∧ 0 < target.2 ∧
  0 ≤ rationalValue start ∧ rationalValue start ≤ 1 ∧
  0 ≤ rationalValue target ∧ rationalValue target ≤ 1 ∧
  (∀ piece ∈ pieces, piece.positiveDenominators) ∧
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    (∃ piece ∈ pieces, piece.applies rawQVal x = true) ∧
    (∀ piece ∈ pieces, piece.applies rawQVal x = true →
      0 ≤ piece.image rawQVal x ∧ piece.image rawQVal x ≤ 1) ∧
    ∀ first ∈ pieces, ∀ second ∈ pieces,
      first.applies rawQVal x = true → second.applies rawQVal x = true →
      first.image rawQVal x = second.image rawQVal x

/-- Exact rational arithmetic computes the next point. On valid descriptions
the guards cover every orbit point and all applicable pieces agree. -/
def step (pieces : List Piece) (x : ℚ) : ℚ :=
  match pieces.find? (fun piece => piece.applies rationalValue x) with
  | some piece => piece.image rationalValue x
  | none => 0

def reachability : Lang := fun input =>
  ∃ (pieces : List Piece) (start target : RawQ),
    input = instanceCode pieces start target ∧ valid pieces start target ∧
      ∃ n : ℕ, (step pieces)^[n] (rationalValue start) = rationalValue target

end AtlasA.AffineReachability

namespace AtlasA

/-- TCS-5682. A single total deterministic machine must decide whether the
orbit of the specified rational point ever hits the target, including time zero. -/
def tcs5682 : Prop := Recursive AffineReachability.reachability

end AtlasA

noncomputable def TCS500_Target_5682 : Prop := AtlasA.tcs5682


