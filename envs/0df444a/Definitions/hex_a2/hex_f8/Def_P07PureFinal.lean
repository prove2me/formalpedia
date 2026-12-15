-- Prove2me | Definitions.hex_a2.hex_f8.Def_P07PureFinal
-- name    : P07PureFinal
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T01:08:25.475771+00:00
-- url     : https://prove2.me/theorems/a2f8685c-600b-5961-8f42-685f5ae2323c
-- title:
--   Actual pure (2,2) square-zero multiplication and its 29-pair spectrum
-- statement:
--   Self-contained definitions for the square-zero multiplication matrix, its coefficient blocks, and the finite spectrum list.
-- source:
--   P07 rank-five submodel research record, 2026-12-05; the accompanying proof extends the classification to all coefficient ranks.

module
public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.List.Range
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
@[expose] public section

set_option autoImplicit false

namespace P07GlobalUpper

abbrev F2 := ZMod 2
abbrev Support := Finset (Fin 8)

/-- Multiplication by a homogeneous squarefree quartic in the square-zero basis. -/
def multiplication (f : Support → F2) : Matrix Support Support F2 :=
  fun output input =>
    if input ⊆ output ∧ (output \ input).card = 4 then f (output \ input) else 0

end P07GlobalUpper

set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000


namespace P07BlockBridge

abbrev F2 := ZMod 2
abbrev Support := Finset (Fin 8)

/-- The two four-variable lanes in the eight-variable square-zero algebra. -/
def inLeftLane (i : Fin 8) : Prop := i.val < 4

instance leftLaneDecidable : DecidablePred inLeftLane :=
  fun i => inferInstanceAs (Decidable (i.val < 4))

def leftDegree (s : Support) : ℕ := (s.filter inLeftLane).card

def rightDegree (s : Support) : ℕ := (s.filter fun i => ¬ inLeftLane i).card

/-- Coefficients of a pure (2,2) quartic vanish off bidegree (2,2). -/
def Pure22 (f : Support → F2) : Prop :=
  ∀ q, f q ≠ 0 → leftDegree q = 2 ∧ rightDegree q = 2

/-- The existing square-zero multiplication matrix in the squarefree basis. -/
abbrev multiplication := P07GlobalUpper.multiplication

end P07BlockBridge

namespace P07RankUpper
open P07BlockBridge
abbrev F := ZMod 2
noncomputable section
/-- Supports with exactly the specified two lane degrees. -/
def grade (a b : ℕ) : Finset Support :=
  Finset.univ.filter (fun s => leftDegree s = a ∧ rightDegree s = b)

/-- A block selects columns at one input bidegree. The quartic support condition
then automatically restricts the output bidegree. -/
def block (f : Support → F) (g : Fin 3 × Fin 3) : Matrix Support Support F :=
  fun out input =>
    if leftDegree input = g.1.val ∧ rightDegree input = g.2.val
    then multiplication f out input else 0


end
end P07RankUpper

namespace P07SupportRank
open P07BlockBridge P07RankUpper
abbrev F := ZMod 2
noncomputable section
/-- Actual pure-(2,2) multiplication, restricted to a single pair of
compatible input and output bidegrees. -/
def compressedBlock (f : Support → F) (g : Fin 3 × Fin 3) :=
  (block f g).submatrix
    (fun o : {s // s ∈ grade (g.1.val + 2) (g.2.val + 2)} => o.val)
    (fun i : {s // s ∈ grade g.1.val g.2.val} => i.val)


end
end P07SupportRank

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

namespace P07CoefficientBridge
open P07BlockBridge

def leftPair : Fin 6 → Support := ![{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]
def rightPair : Fin 6 → Support := ![{4,5}, {4,6}, {4,7}, {5,6}, {5,7}, {6,7}]
def allLeft : Support := {0,1,2,3}
def allRight : Support := {4,5,6,7}
def codedQuartic (i j : Fin 6) : Support :=
  (allLeft \ leftPair i) ∪ (allRight \ rightPair j)
end P07CoefficientBridge

namespace P07SideXBridge
open P07BlockBridge

def leftOne : Fin 4 → Support := ![{0}, {1}, {2}, {3}]
def pairIx (i j : Fin 4) (hne : i ≠ j) : Fin 6 :=
  ⟨PlaneProof.pairCode i.val j.val, by
    fin_cases i <;> fin_cases j <;> simp_all [PlaneProof.pairCode]⟩
end P07SideXBridge

namespace P07SideYBridge
open P07BlockBridge

def rightOne : Fin 4 → Support := ![{4}, {5}, {6}, {7}]
end P07SideYBridge


