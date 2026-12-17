-- Prove2me | Definitions.hex_46.hex_1c.Def_P07BlockCore
-- name    : P07BlockCore
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T01:44:25.056034+00:00
-- url     : https://prove2.me/theorems/461c6399-4565-50ef-a221-c2f0ce5fb6b8
-- title:
--   Bigraded multiplication in an eight-variable square-zero algebra over F₂
-- statement:
--   The model defines square-zero monomial supports, a pure bidegree (2,2) quartic, its multiplication matrix, its nine input-bidegree blocks, and the corresponding compressed matrices.
-- source:
--   https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T132030Z.jsonl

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


