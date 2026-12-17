-- Prove2me | Definitions.hex_87.hex_3e.Def_P07PureResult
-- name    : P07PureResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T01:26:35.129614+00:00
-- url     : https://prove2.me/theorems/873e002c-4c43-5a6d-aa62-e097af31215d
-- title:
--   A 36-bit coefficient and four-grid rank model over F₂
-- statement:
--   Two 18-bit words specify a 6 by 6 coefficient grid and three derived grids. Grid rank is the dimension of the row span over F₂, and a numerical expression combines the four ranks.
-- source:
--   P07 rank-five submodel research record, 2026-12-05; this finite classification also treats coefficient ranks other than five.

module
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Range
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
namespace PlaneProof

open Module
abbrev K := ZMod 2
abbrev V := ℕ → K
abbrev Grid := List (List ℕ)
abbrev Vec := List ℕ
def lanes : ℕ := 2^18

def bv (b : Bool) : K := if b then 1 else 0

def coeff (p s : ℕ) (i : ℕ) : K :=
  if i < 18 then bv (p.testBit i) else if i < 36 then bv (s.testBit (i-18)) else 0

/-- 01,02,03,12,13,23. The diagonal has no exterior coefficient. -/
def pairCode (i j : ℕ) :=
  ([[6,0,1,2],[0,6,3,4],[1,3,6,5],[2,4,5,6]].getD i []).getD j 6

def wire (i j : ℕ) := if i < 6 ∧ j < 6 then 6*i+j else 36

def rectangle (n m : ℕ) (f : ℕ → ℕ → ℕ) : Grid :=
  (List.range n).map fun i => (List.range m).map (f i)

/-- Grid codes are in complementary-pair coordinates, i.e. the coefficient
    in position (ij,kl) multiplies the monomial on the two complementary
    pairs. Thus a product pairing with a repeated index is zero. -/
def C : Grid := rectangle 6 6 wire
def X : Grid := rectangle 24 4 fun r i => wire (pairCode i (r/6)) (r%6)
def Y : Grid := rectangle 24 4 fun r j => wire (r/4) (pairCode (r%4) j)
def M : Grid := rectangle 16 16 fun r c => wire (pairCode (c/4) (r/4)) (pairCode (c%4) (r%4))

def entry (t : Grid) (i j : ℕ) := (t.getD i []).getD j 36
def table (t : Grid) (p s : ℕ) (i : ℕ) : V := fun j => coeff p s (entry t i j)
noncomputable def dim (a : ℕ → V) := finrank K (Submodule.span K (Set.range a))
noncomputable def rk (t : Grid) (p s : ℕ) := dim (table t p s)

def total (c x y m : ℕ) := 2*((if c=0 then 0 else 1)+c+x+y)+m

/-- Multiplication rank by the nine disjoint bidegree blocks: two
    extreme one-column blocks, the coefficient matrix and its transpose,
    the two side flattenings and their transposes, and the middle block. -/
noncomputable def ranks (p s : ℕ) :=
  (rk C p s, total (rk C p s) (rk X p s) (rk Y p s) (rk M p s))

def spectrum : List (ℕ × ℕ) := [(0, 0), (1, 16), (1, 24), (1, 36), (2, 24), (2, 28), (2, 30), (2, 34), (2, 38), (3, 28), (3, 30), (3, 32), (3, 34), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 38), (5, 40), (5, 42), (5, 44), (6, 36), (6, 38), (6, 40), (6, 42), (6, 44), (6, 46)]

def Classification : Prop := ∀ z : ℕ × ℕ,
  (∃ p < lanes, ∃ s < lanes, ranks p s = z) ↔ z ∈ spectrum
end PlaneProof


