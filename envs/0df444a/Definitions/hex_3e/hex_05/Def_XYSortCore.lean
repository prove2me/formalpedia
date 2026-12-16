-- Prove2me | Definitions.hex_3e.hex_05.Def_XYSortCore
-- name    : XYSortCore
-- status  : Definition
-- author  : @orz
-- created : 2026-12-16T09:43:52.611073+00:00
-- url     : https://prove2.me/theorems/3e057d79-5410-5e08-8ddb-3dc97d7e5338
-- title:
--   Sampling, block systems and word-RAM specifications for sorting $X+Y$
-- statement:
--   Common mathematical objects and word-RAM interfaces for the proof of Theorem 1.1 of Sorting $X+Y$.
--
--   The definitions specify three stages.
--
--   1. A sample of the $n^2$ indexed sums yields matchings of comparisons. A ranking of those cells determines the violated rows and the lengths of the subsequent searches.
--   2. A comparison forest, pivot rows and ordered blocks of gaps specify the sampled systems of linear inequalities and the precision of their solutions.
--   3. Signed integers, packed matrices and the working-memory layouts specify what the machine commands must read, write and preserve.
--
--   In the execution relation $\operatorname{Exec}(P,X,Y,\tau,c,s,t,z)$, the program $P$ fixes the word length. The command $c$ reads input lists $X,Y$ and a tape $\tau$, starts in state $s$ and finishes in state $z$ after $t$ instructions. The common runtime budget is
--
--   $$
--   b(n)=n^2(1+\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor).
--   $$
--
--   These interfaces let the numerical trial, the construction of the integer model and the comparison-based completion be verified separately while retaining the same machine semantics.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 1–22, Theorem 1.1, Sections 3–6 and Appendix A. The program interfaces express the implementation invariants of the formal proof.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.Order.Fin.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_20.hex_9f.Def_XYMatching
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Definitions.hex_77.hex_ad.Def_XYSample
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Definitions.hex_de.hex_53.Def_XYGaps
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Find
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Sum
import Definitions.hex_97.hex_87.Def_XYRuntime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Definitions.hex_5b.hex_2d.Def_XYRecords
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Definitions.hex_f3.hex_f5.Def_XYMachine
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_f6.hex_7f.Def_mme_omega
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace XYSort.Pivot.Project
end XYSort.Pivot.Project
namespace XYSort.DivNewton
end XYSort.DivNewton
-- Solutions.Pivots
section
namespace XYSort
open Finset Module
variable {m q : ℕ}
/-- §5.2. Pivot indices and the new variables retain their original times.
Only entries of v indexed by P are prescribed in the last condition. -/
structure PivotBasis (g : Fin m → Fin q → ℚ) (good P : Finset (Fin m))
    (α : Fin m → Fin m → ℚ) : Prop where
  subset : P ⊆ good
  independent : LinearIndepOn ℚ g ↑P
  size : P.card ≤ q
  greedy : ∀ t ∈ good, t ∈ P ↔
    g t ∉ Submodule.span ℚ (g '' ↑(P.filter fun j => j < t))
  causal : ∀ t j, j ∉ P ∨ t < j → α t j = 0
  expansion : ∀ t ∈ good, ∑ j ∈ P, α t j • g j = g t
  realize : ∀ v : Fin m → ℚ, ∃ u : Fin q → ℚ, ∀ j ∈ P, ∑ i, g j i * u i = v j

namespace PivotBasis
end PivotBasis
end XYSort
end

-- Solutions.Forest
section
namespace XYSort.Forest
open Finset
variable {V I : Type}
/-- A component name for every vertex and its formal potential. -/
structure State (V I : Type) where
  name : V → V
  pot : V → I → ℤ

/-- Equality in the equivalence relation generated by the first t edges. -/
def Connected (l r : ℕ → V) (t : ℕ) (x y : V) : Prop :=
  ∀ f : V → V, (∀ k < t, f (l k) = f (r k)) → f x = f y

variable [DecidableEq V]
def join (s : State V I) (u v : V) (e : I → ℤ) : State V I :=
  if s.name u = s.name v then s else
  ⟨fun x => if s.name x = s.name u then s.name v else s.name x,
   fun x i => if s.name x = s.name u then
    s.pot x i - s.pot u i + e i + s.pot v i else s.pot x i⟩

def scan (l r : ℕ → V) (e : ℕ → I → ℤ) : ℕ → State V I
  | 0 => ⟨id,fun _ _ => 0⟩
  | t+1 => join (scan l r e t) (l t) (r t) (e t)

variable {s : State V I} {u v x y : V} {c : I → ℤ}
variable (l r : ℕ → V) (e : ℕ → I → ℤ)
def taken (k : ℕ) : Prop := (scan l r e k).name (l k) ≠ (scan l r e k).name (r k)

variable [Fintype I]
noncomputable def eval (w : I → ℝ) (p : I → ℤ) : ℝ :=
  ∑ i, (p i : ℝ) * w i

def phi (S : State V I) (opp : V → V) (x : V) := S.pot x - S.pot (opp x)

def paired (l r : ℕ → V) (opp : V → V) (t : ℕ) (x y : V) : Prop :=
  Connected l r t x (opp y) ∧ Connected l r t y (opp x)

end XYSort.Forest
end

-- Solutions.ForestSize
section
namespace XYSort.Forest
open Finset
variable {V I : Type} [DecidableEq V] [Fintype V]
variable (l r : ℕ → V) (e : ℕ → I → ℤ)
def kept (t : ℕ) : Finset ℕ :=
  (range t).filter fun k => (scan l r e k).name (l k) ≠ (scan l r e k).name (r k)

def block (S : State V I) (x : V) := univ.filter fun y => S.name y = S.name x

variable {S : State V I} {u v x y : V} {c : I → ℤ}
variable [Fintype I]
def mass (c : I → ℤ) := ∑ i, (c i).natAbs

end XYSort.Forest
end

-- Solutions.PivotGram
section
namespace XYSort.PivotBasis
open Finset
local notation "⟪" x ", " y "⟫" => inner ℝ x y
variable {m q n : ℕ} {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)}
  {α : Fin m → Fin m → ℚ}
/-- Embed all columns, preserving rational relations and giving the
ordinary Euclidean norm. No choice of a nonsingular minor is needed. -/
noncomputable def euclid (q : ℕ) : (Fin q → ℚ) →+ EuclideanSpace ℝ (Fin q) where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℝ))
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

end XYSort.PivotBasis
end

-- Solutions.AllRanks
section
namespace XYSort
open Finset
variable {n : ℕ}
def before (A B : Fin n → ℤ) (p q : Cell n) : Prop :=
  val A B p < val A B q ∨
    (val A B p = val A B q ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

noncomputable def predecessors (A B : Fin n → ℤ) (p : Cell n) : Finset (Cell n) := by
  classical
  exact univ.filter (fun q => before A B q p)

noncomputable def sumRank (A B : Fin n → ℤ) (p : Cell n) : ℕ :=
  (predecessors A B p).card

end XYSort
end

-- Solutions.OrderSample
section
namespace XYSort
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
def CloseOrder (a r : V → ℕ) (h : ℕ) : Prop :=
  ∃ D : Finset V, D.card ≤ h ∧ ∀ x ∉ D, ∀ y ∉ D, a x < a y → r x < r y

end XYSort
end

-- Solutions.DyadicQuery
section
namespace XYSort
open Finset
abbrev Query (b : ℕ) := Fin (b+1) × Fin (2^b)

variable {s b : ℕ}
def destination (i : Fin s) (q : Query b) := i.val + q.2.val % (2^q.1.val) + 1

def violation (r : Fin s → ℕ) (i : Fin s) (q : Query b) : Bool :=
  if h : destination i q < s then decide (r ⟨destination i q, h⟩ < r i) else false

end XYSort
end

-- Solutions.Transfer
section
namespace XYSort
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {d s b : ℕ} [NeZero d]
def misses (r : V → ℕ) (e : Fin s → V) (y : Fin s → Query b) : ℕ :=
  (univ.filter (fun i => violation (r ∘ e) i (y i))).card

end XYSort
end

-- Solutions.ComparisonStage
section
namespace XYSort
open Finset
noncomputable def samples (n d : ℕ) [NeZero d] :=
  univ.filter fun x : Cell n → Fin d => sampleSize x = (n^2+1)/d

end XYSort
end

-- Solutions.OrderParameters
section
namespace XYSort
open Filter
def ell (n : ℕ) := Nat.clog 2 (2*n)

def Lpar (n : ℕ) := (ell n)^2

end XYSort
end

-- Solutions.BinCuts
section
namespace XYSort
open Finset
/-- The left-to-right counter on the first i bins, with bins numbered from zero. -/
def binScan (W : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => binScan W i + 4 * W i - 1

/-- The opposite counter, on the bins in [i,N). -/
def binReverse (N : ℕ) (W : ℕ → ℕ) (i : ℕ) : ℕ :=
  binScan (fun j => W (N-1-j)) (N-i)

/-- A cut is indexed by the bin immediately to its left. -/
def forbiddenCuts (N : ℕ) (W : ℕ → ℕ) : Finset ℕ :=
  (range (N-1)).filter fun c => 0 < binScan W (c+1) ∨ 0 < binReverse N W (c+1)

def allowedCuts (N : ℕ) (W : ℕ → ℕ) : Finset ℕ :=
  range (N-1) \ forbiddenCuts N W

end XYSort
end

-- Solutions.Residues
section
namespace XYSort
open Finset
variable {ι : Type} {H J : ℕ}
/-- Cuts are indexed by the bin immediately before the cut. -/
def cutResidue (allowed : Finset ℕ) (H r : ℕ) : Finset ℕ :=
  allowed.filter fun c => c % H = r

/-- Discard exactly the comparisons in the first J bins strictly after a cut. -/
def discarded (rows : Finset ι) (bin : ι → ℕ) (cuts : Finset ℕ) (J : ℕ) : Finset ι :=
  rows.filter fun t => ∃ c ∈ cuts, c < bin t ∧ bin t - c ≤ J

end XYSort
end

-- Solutions.BlockFeasible
section
namespace XYSort
open Finset
open scoped Classical
namespace Blocks
/-- An earlier or current bin still belonging to the block of bin b. -/
def localBin (C : Finset ℕ) (b a : ℕ) : Prop :=
  a ≤ b ∧ ¬ ∃ c ∈ C, a ≤ c ∧ c < b

variable {P G : Type} [Fintype P] [Fintype G]
variable {C : Finset ℕ} {W : ℕ → ℕ} {μ : ℕ → ℝ}
variable {n ℓ b : ℕ} {g : ℝ}
/-- Equation (3) after omitting all terms outside this row's block. -/
noncomputable def blockForm (C : Finset ℕ) (b : ℕ) (p : P → ℕ) (s : G → ℕ)
    (α : P → ℝ) (c : G → ℤ) (v : P → ℝ) (D : G → ℝ) : ℝ :=
  (∑ j with localBin C b (p j), α j * v j) +
    ∑ i with localBin C b (s i), (c i : ℝ) * D i

/-- Sum of pivot weights in one bin. -/
def binWeight {ι : Type} (S : Finset ι) (p w : ι → ℕ) (a : ℕ) : ℕ :=
  ∑ j ∈ S with p j = a, w j

/-- Gap variables are disjoint between bins even if local indices agree. -/
abbrev Listed {N : ℕ} (m : Fin N → ℕ) := Σ i : Fin N, Fin (m i)

def gapBin {N : ℕ} {m : Fin N → ℕ} (i : Listed m) : ℕ := i.1.val

/-- The linear expression D for each gap, evaluated at representative values z. -/
noncomputable def represented {N : ℕ} {m : Fin N → ℕ}
    (rep : ∀ i, ℕ → Fin (m i) → Fin (m i)) (a : ℕ)
    (z : ∀ i, ℕ → Fin (m i) → ℝ) (j : Listed m) : ℝ :=
  ∑ t ∈ range a, z j.1 t (rep j.1 t j.2)

end Blocks
end XYSort
end

-- Solutions.Blocks
section
namespace XYSort
open Finset
/-- A block is indexed by its exclusive right endpoint. -/
def blockEnds (N : ℕ) (C : Finset ℕ) : Finset ℕ :=
  (range (N+1)).filter fun b => 0 < b ∧ (b = N ∨ b-1 ∈ C)

/-- The block containing bin i is the first one ending after i. -/
def blockOf (N : ℕ) (C : Finset ℕ) (i : ℕ) : ℕ :=
  let S := (blockEnds N C).filter (i < ·)
  if h : S.Nonempty then S.min' h else N

end XYSort
end

-- Solutions.BlockPivots
section
namespace XYSort.Blocks
open Finset
variable {M q N n H k a : ℕ} {μ : ℕ → ℝ}
    {good P : Finset (Fin M)}
    {g : Fin M → Fin q → ℚ} {α : Fin M → Fin M → ℚ}
open scoped Classical
/-- Extend weights indexed by pivots to the full comparison list by zero. -/
def extendWeight (w : P → ℕ) (i : Fin M) : ℕ := if hi : i ∈ P then w ⟨i,hi⟩ else 0

end XYSort.Blocks
end

-- Solutions.BlockSystem
section
namespace XYSort.Blocks
open Finset
variable {G : Type} [Fintype G] {M q N n H k a : ℕ}
    {good P : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
/-- Integer rows viewed over the rationals for the pivot computation. -/
def ratRows (g : Fin M → Fin q → ℤ) (t : Fin M) (j : Fin q) : ℚ := g t j

/-- Data of the partition. A pivot index is an original comparison time,
and a gap index is an original gap coordinate with a new local label. -/
structure Plan (M : ℕ) (G : Type) where
  P : Finset (Fin M)
  α : Fin M → Fin M → ℚ
  N : ℕ
  bin : Fin M → ℕ
  m : Fin N → ℕ
  e : Listed m ≃ G
  w : P → ℕ
  rep : ∀ i, ℕ → Fin (m i) → Fin (m i)
  r : ℕ

namespace Plan
def W (A : Plan M G) := binWeight A.P A.bin (extendWeight A.w)

def cuts (A : Plan M G) (H : ℕ) := cutResidue (allowedCuts A.N A.W) H A.r

def lost (A : Plan M G) (n H : ℕ) (good : Finset (Fin M)) :=
  discarded good A.bin (A.cuts H) (100 * ell n)

noncomputable def form (A : Plan M G) (H a : ℕ) (c : Fin M → G → ℤ) (t : Fin M)
    (v : A.P → ℝ) (z : ∀ i, ℕ → Fin (A.m i) → ℝ) : ℝ :=
  blockForm (A.cuts H) (A.bin t) (fun j : A.P => A.bin j) gapBin
    (fun j => (A.α t j : ℝ)) (c t ∘ A.e) v (represented A.rep a z)

end Plan
/-- The properties of the partition used in later block arguments. The
parameters k and a are respectively the exponent in K = 2^k and the number
of rounds in Claim 5.1. -/
structure Valid (A : Plan M G) (n H k a : ℕ) (good : Finset (Fin M))
    (time : G → Fin M) (g : Fin M → Fin q → ℤ) (c : Fin M → G → ℤ) : Prop where
  basis : PivotBasis (ratRows g) good A.P A.α
  bins : A.N ≤ q + Fintype.card G
  mono : Monotone A.bin
  rowBin : ∀ t ∈ good, A.bin t < A.N
  gapBin_eq : ∀ i, gapBin i = A.bin (time (A.e i))
  weights : (∑ i ∈ range A.N, A.W i) ≤ q * (5*ell n + 3)
  coeff : ∀ t ∈ good, ∀ j ∈ A.P.filter (· ≤ t),
    |(A.α t j : ℝ)| ≤ 2^(∑ i ∈ Icc (A.bin j) (A.bin t), A.W i)
  repCount : ∀ i, ∀ r < a, (univ.image (A.rep i r)).card ≤ min (A.m i) (2^k)
  residue : A.r < H
  loss : (A.lost n H good).card ≤ good.card * (100 * ell n) / H
  feasible : ∃ (v : A.P → ℝ) (z : ∀ i, ℕ → Fin (A.m i) → ℝ),
    ∀ t ∈ good, t ∉ A.lost n H good → 0 < A.form H a c t v z

end XYSort.Blocks
end

-- Solutions.Shifts
section
namespace XYSort.Blocks
open Finset
open scoped Classical
variable {n ℓ N i j b : ℕ} {r V W : ℕ → ℕ} {C : Finset ℕ}
/-- Rank of the block containing a bin, i.e. the number of preceding cuts. -/
def blockNo (C : Finset ℕ) (a : ℕ) : ℕ := (C.filter (· < a)).card

end XYSort.Blocks
end

-- Solutions.BlockMatrix
section
namespace XYSort.Blocks
open Finset
open scoped Classical
variable {G : Type} {M n H k a b q : ℕ}
namespace Plan
variable (A : Plan M G)
abbrev Coord := A.P ⊕ (Σ i : Fin A.N, ℕ × Fin (A.m i))

def pivots (H b : ℕ) := univ.filter fun j : A.P => blockNo (A.cuts H) (A.bin j) = b

def bins (H b : ℕ) := univ.filter fun i : Fin A.N => blockNo (A.cuts H) i.val = b

def repCol (i : Fin A.N) (r : ℕ) (j : Fin (A.m i)) : A.Coord := .inr ⟨i,r,j⟩

def repCols (i : Fin A.N) (r : ℕ) : Finset A.Coord :=
  (univ.image (A.rep i r)).image (A.repCol i r)

def cols (H a b : ℕ) : Finset A.Coord :=
  (A.pivots H b).image Sum.inl ∪
    (A.bins H b).biUnion (fun i => (range a).biUnion (A.repCols i))

noncomputable def pivotTerms (H : ℕ) (t : Fin M) :=
  univ.filter fun j : A.P => localBin (A.cuts H) (A.bin t) (A.bin j)

noncomputable def gapTerms (H : ℕ) (t : Fin M) :=
  univ.filter fun i : Listed A.m => localBin (A.cuts H) (A.bin t) (gapBin i)

def chosen (i : Listed A.m) (r : ℕ) := A.repCol i.1 r (A.rep i.1 r i.2)

/-- The entry for a representative is the sum of the integer coefficients
of the gaps which use it. Pivot columns have rational entries. -/
noncomputable def coeff (H a : ℕ) (c : Fin M → G → ℤ) (t : Fin M) (x : A.Coord) : ℚ :=
  (∑ j ∈ A.pivotTerms H t, if Sum.inl j = x then A.α t j else 0) +
  ∑ i ∈ A.gapTerms H t, ∑ r ∈ range a, if A.chosen i r = x then (c t (A.e i) : ℚ) else 0

noncomputable def index (H a b : ℕ) :
    (A.cols H a b) ≃ Fin (A.cols H a b).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

noncomputable def matrix (H a b : ℕ) (c : Fin M → G → ℤ) (t : Fin M)
    (j : Fin (A.cols H a b).card) : ℚ :=
  A.coeff H a c t ((A.index H a b).symm j).val

end Plan
namespace Valid
end Valid
end XYSort.Blocks
namespace XYSort.Blocks.Plan
end XYSort.Blocks.Plan
end

-- Solutions.ActiveBlocks
section
namespace XYSort.Blocks
open Finset
/-- Enumerate just the blocks with retained comparisons. Each block has
its own row count, and counting any property agrees with counting on S. -/
structure RowPartition {M : ℕ} (S : Finset (Fin M)) (b : Fin M → ℕ) (k : ℕ) where
  id : Fin k → ℕ
  inj : Function.Injective id
  m : Fin k → ℕ
  pos : ∀ i, 0 < m i
  row : ∀ i, Fin (m i) → Fin M
  mem : ∀ i j, row i j ∈ S
  label : ∀ i j, b (row i j) = id i
  size : ∑ i, m i = S.card
  count : ∀ f : Fin M → Prop, ∀ [DecidablePred f],
    (S.filter f).card = ∑ i, (univ.filter fun j => f (row i j)).card

end XYSort.Blocks
end

-- Solutions.RestoreMatrix
section
namespace XYSort.Blocks
open Finset
variable {M q H n k a l : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
def Plan.block (A : Plan M G) (H : ℕ) (t : Fin M) : ℕ :=
  blockNo (A.cuts H) (A.bin t)

def Plan.kept (A : Plan M G) (n H : ℕ) (good : Finset (Fin M)) :=
  good \ A.lost n H good

end XYSort.Blocks
end

-- Solutions.HitBound
section
namespace XYSort
open Finset
abbrev SubsetTape (n d : ℕ) := (Fin n → Fin d) × (Fin n → Fin d)

end XYSort
end

-- Solutions.Light
section
namespace XYSort
open Finset
variable {M n v q r : ℕ}
abbrev IndexPair (n : ℕ) := Fin n × Fin n

end XYSort
end

-- Solutions.LightGrowth
section
namespace XYSort
open Finset
variable {M n v q r b T ℓ d : ℕ} [NeZero d]
abbrev LightTape (n d T ℓ : ℕ) := Fin T → Fin ℓ → SubsetTape n d

def fires (idx : Fin M → IndexPair n) (X : LightTape n d T ℓ) (t : Fin T) (i : Fin M) : Prop :=
  ∃ j : Fin ℓ, (X t j).1 (idx i).1 = 0 ∧ (X t j).2 (idx i).2 = 0

end XYSort
end

-- Solutions.LightChoices
section
namespace XYSort
def lightDen (n H : ℕ) := 2 ^ Nat.log 4 (n / H^4)

def lightR (n : ℕ) := Nat.sqrt (n - 1) + 1

end XYSort
end

-- Solutions.LightRoot
section
namespace XYSort
theorem root_ex (n p : ℕ) : ∃ k : ℕ, n ≤ k^(p+1) := by
  refine ⟨n+1, ?_⟩
  exact (Nat.le_succ _).trans (by simpa using
    (Nat.pow_le_pow_right (show 0 < n+1 by omega) (show 1 ≤ p+1 by omega)))

def rootCeil (n p : ℕ) := Nat.find (root_ex n (p-1))

end XYSort
end

-- Solutions.SubsetVolume
section
namespace XYSort
open Finset
variable {n d T ℓ : ℕ} [NeZero d]
def selection_size (x : Fin T → Fin ℓ → SubsetTape n d) : ℕ :=
  ∑ t, ∑ i, (sampleSize (x t i).1 + sampleSize (x t i).2)

end XYSort
end

-- Solutions.LightRounds
section
namespace XYSort
open Finset Filter
def Hpar (n : ℕ) := rootCeil n 1000

def roundCount (n : ℕ) := 2 * Nat.clog 2 (4*n) + 1

abbrev RoundTape (n : ℕ) := LightTape n (lightDen n (Hpar n)) (roundCount n) (ell n)

instance light_ne (n H : ℕ) : NeZero (lightDen n H) :=
  ⟨by unfold lightDen; positivity⟩

def groupLoss (n q : ℕ) := 120 * q * (ell n)^2 * n^2 / Hpar n

end XYSort
end

-- Solutions.Repeated
section
namespace XYSort
open Finset
variable {V : Type} {r T : ℕ}
/-- A fresh cross pair requires a new variable when none of the complementary
edges of its first r occurrences has already been connected. -/
def FreshBatch (R : Setoid V) (E : Fin r → V × V) : Prop :=
  ∀ i, ¬ R.r (E i).1 (E i).2

variable [Fintype V]
variable [DecidableEq V]
end XYSort
namespace XYSort
open Finset
variable {n T r : ℕ} {V : Type} [Fintype V] [DecidableEq V]
/-- Select one coordinate of a table entry. The opposite choice is its
complementary coordinate. -/
def pairCoord (b : Bool) (p : Fin n × Fin n) := if b then p.1 else p.2

/-- One batch consists of r comparison occurrences from a matching with
one coordinate on each side fixed. The two choices of remaining input
position are embedded in the forest vertices. Their images may overlap. -/
def complementBatch (P Q : Fin r → Fin n × Fin n) (b c : Bool)
    (left right : Fin n → V) : Fin r → V × V :=
  fun i => (left (pairCoord (!b) (P i)),right (pairCoord (!c) (Q i)))

end XYSort
end

-- Solutions.Signed
section
namespace XYSort.Signed
variable {n M : ℕ}
abbrev Input (n : ℕ) := Bool × Fin n

abbrev Vertex (n : ℕ) := Bool × Input n

abbrev Coord (n M : ℕ) := Input n ⊕ Fin M

def opp (v : Vertex n) : Vertex n := (!v.1,v.2)

end XYSort.Signed
end

-- Solutions.Claim42
section
namespace XYSort
open Finset Filter Signed
variable {n M q : ℕ}
def volumeLimit (n : ℕ) := 32*roundCount n*ell n*lightR n*(Hpar n)^2

end XYSort
end

-- Solutions.SignedLabels
section
namespace XYSort.Signed
open Finset
variable {n M d T ℓ : ℕ} [NeZero d]
def selected (X : LightTape n d T ℓ) : Finset (Input n) :=
  univ.biUnion fun t => univ.biUnion fun j =>
    ((univ.filter fun i => (X t j).1 i = 0).image fun i => (false,i)) ∪
    ((univ.filter fun i => (X t j).2 i = 0).image fun i => (true,i))

variable (P Q : Fin M → IndexPair n) (a : Input n → ℝ)
noncomputable def value (v : Vertex n) : ℝ := if v.1 then -a v.2 else a v.2

noncomputable def gap (i : Fin M) : ℝ :=
  (a (false,(P i).1) + a (true,(P i).2)) - (a (false,(Q i).1) + a (true,(Q i).2))

def basis (x : Coord n M) : Coord n M → ℤ := fun y => if y = x then 1 else 0

/-- With the larger pair sampled the label is the gap minus its two terms.
With the smaller pair sampled the label is the gap plus its two terms. -/
def label (neg : Bool) (A : Fin M → IndexPair n) (i : Fin M) : Coord n M → ℤ :=
  let u : Coord n M → ℤ :=
    basis (.inl (false,(A i).1)) + basis (.inl (true,(A i).2))
  if neg then basis (.inr i) - u else basis (.inr i) + u

end XYSort.Signed
end

-- Solutions.Compress
section
namespace XYSort.Signed
open Finset
variable {n M : ℕ} {α : Type} [Fintype α]
noncomputable def coordOf (U : Finset α) (i : Fin U.card) : α := U.equivFin.symm i

end XYSort.Signed
end

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
def sampleDenom (n : ℕ) := Lpar n ^ 4

def sampleLength (n : ℕ) := (n^2+1)/sampleDenom n

def scales (n : ℕ) := Nat.clog 2 (sampleLength n)

end XYSort
end

-- Solutions.RealOrder
section
namespace XYSort
open Finset Filter
variable {n : ℕ}
noncomputable def key (X Y : Fin n → ℝ) (p : Cell n) : ℝ ×ₗ (Fin n ×ₗ Fin n) :=
  toLex (X p.1 + Y p.2, toLex p)

noncomputable def trueRank (X Y : Fin n → ℝ) (p : Cell n) : ℕ :=
  (univ.filter (fun q => key X Y q < key X Y p)).card

theorem trueRank_order (X Y : Fin n → ℝ) (p q : Cell n) :
    trueRank X Y p < trueRank X Y q ↔ key X Y p < key X Y q := by
  constructor
  · intro h
    by_contra! he
    exact (not_le.mpr h) (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ i,lt_of_lt_of_le (mem_filter.mp hi).2 he⟩))
  · intro h
    apply card_lt_card
    refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ i,lt_trans (mem_filter.mp hi).2 h⟩,?_⟩
    intro hsub
    exact lt_irrefl _ (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ p,h⟩))).2

theorem trueRank_inj (X Y : Fin n → ℝ) : Function.Injective (trueRank X Y) := by
  intro p q eq
  have he : key X Y p = key X Y q := by
    rcases lt_trichotomy (key X Y p) (key X Y q) with h|h|h
    · exact ((trueRank_order X Y p q).mpr h).ne eq |>.elim
    · exact h
    · exact ((trueRank_order X Y q p).mpr h).ne eq.symm |>.elim
  exact toLex.injective (congrArg Prod.snd (toLex.injective he))

end XYSort
end

-- Solutions.Coloring
section
namespace XYSort
open Finset
variable {s b : ℕ}
def queryEdges (x : Fin s → Query b) : Finset (Fin s × Fin s) :=
  univ.filter (fun p => destination p.1 (x p.1) = p.2.val)

end XYSort
end

-- Solutions.ColoredStage
section
namespace XYSort
open Finset Filter
variable {n s b q : ℕ}
/-- The query tape, partitioned into disjoint matchings on the original sum
indices. An inverted comparison is counted exactly once across all colors. -/
structure QueryPartition (a : Cell n → ℕ) (E : Fin s → Cell n) (y : Fin s → Query b)
    (M : Fin q → Finset (Cell n × Cell n)) : Prop where
  matching : ∀ t, IsMatching (M t)
  disjoint : (↑(univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint M
  cover : univ.biUnion M = (queryEdges y).image (Prod.map E E)
  oriented : ∀ t, ∀ e ∈ M t, a e.1 < a e.2
  size : ∑ t, (M t).card ≤ s
  count : ∀ r : Cell n → ℕ,
    misses r E y = ∑ t, ((M t).filter fun e => r e.2 < r e.1).card

end XYSort
end

-- Solutions.LossBudget
section
namespace XYSort
open Filter Finset
def matchingCount (n : ℕ) := 28*ell n+1

def lossLimit (n M : ℕ) :=
  2*groupLoss n (matchingCount n) + M*(100*ell n)/Hpar n + M/Hpar n

end XYSort
end

-- Solutions.LightSystems
section
namespace XYSort
open Filter Finset Signed Blocks
def digitDepth (n : ℕ) := Nat.clog 2 ((Hpar n)^2)

def digitRounds : ℕ := 2500

end XYSort
end

-- Solutions.Subsample
section
namespace XYSort
open Finset Filter
def sampleErrors {m s : ℕ} (D : Finset (Fin m)) (x : Fin s → Fin m) : ℕ :=
  (univ.filter (fun i => x i ∈ D)).card

end XYSort
end

-- Solutions.SignCount
section
namespace XYSort
open Finset
variable {m q : ℕ}
noncomputable def violations (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) (x : Fin q → ℝ) :=
  univ.filter (fun i => (∑ j, A i j * x j) < b i)

end XYSort
end

-- Solutions.BlockSamples
section
namespace XYSort
open Finset Filter
def blockSampleCount (n q H : ℕ) := q * H * (ell n)^2

end XYSort
end

-- Solutions.BlockReduction
section
namespace XYSort
open Finset Filter Signed Blocks
/-- All nonempty sampled systems of one instance. Rows store comparison times. -/
structure Family (M : ℕ) where
  ℓ : ℕ
  m : Fin ℓ → ℕ
  q : Fin ℓ → ℕ
  row : ∀ i, Fin (m i) → Fin M
  F : ∀ i, Fin (m i) → Fin (q i) → ℚ

namespace Family
variable {M n : ℕ} (D : Family M)
abbrev Assignment := ∀ i, Fin (D.q i) → ℤ

abbrev Tape (n : ℕ) := ∀ i, Fin (blockSampleCount n (D.q i) (Hpar n)) → Fin (D.m i)

noncomputable def mat (i : Fin D.ℓ) (j : Fin (D.m i)) (r : Fin (D.q i)) : ℝ := D.F i j r

noncomputable def errors (x : D.Assignment) (i : Fin D.ℓ) :=
  violations (D.mat i) 1 (fun j => (x i j : ℝ))

def meets (n : ℕ) (x : D.Assignment) (y : D.Tape n) :=
  ∀ i, 2*Hpar n * sampleErrors (D.errors x i) (y i) ≤ blockSampleCount n (D.q i) (Hpar n)

structure Reduces (P Q : Fin M → IndexPair n) : Prop where
  number : D.ℓ ≤ M
  size : ∑ i, D.m i ≤ M
  positive : ∀ i, 0 < D.m i
  colpos : ∀ i, 1 ≤ D.q i
  feasible : ∀ i, ∃ u : Fin (D.q i) → ℝ, ∀ j, 1 ≤ ∑ r, D.mat i j r * u r
  reconstruct : ∀ x : D.Assignment,
    ∃ A B : Fin n → ℤ, (∀ j, 0 ≤ A j ∧ 0 ≤ B j) ∧ Function.Injective (val A B) ∧
      (∀ i j, j ∉ D.errors x i → sumRank A B (Q (D.row i j)) < sumRank A B (P (D.row i j))) ∧
      (univ.filter fun t => ¬ sumRank A B (Q t) < sumRank A B (P t)).card ≤
        2*groupLoss n (matchingCount n) + M*(100*ell n)/Hpar n + ∑ i, (D.errors x i).card

end Family
variable {n M : ℕ} {P Q : Fin M → IndexPair n} {good : Finset (Fin M)}
  {U : Finset (Input n)} {G : Finset (Fin M)} {Φ : Input n → Coord n M → ℤ}
/-- The system returned by the reduction has the actual rational entries
from the selected plan, with just the empty blocks removed. -/
def Family.OfPlan {G : Type} (D : Family M) (A : Plan M G) (n H a : ℕ)
    (good : Finset (Fin M)) (c : Fin M → G → ℤ) : Prop :=
  ∃ (l : ℕ) (R : RowPartition (A.kept n H good) (A.block H) l),
    D = ⟨l,R.m,fun i => (A.cols H a (R.id i)).card,
       R.row,fun i j => A.matrix H a (R.id i) c (R.row i j)⟩

end XYSort
end

-- Solutions.BlockDrawLaw
section
namespace XYSort.RAM.BlockDraw
open Finset Filter
variable {n M : ℕ} {F : Family M}
def count (n : ℕ) (F : Family M) (i : Fin F.ℓ) :=
  blockSampleCount n (F.q i) (Hpar n)

def cut (n : ℕ) := 3*n^2/4

def capacity (n : ℕ) := n^2-cut n

def off (n : ℕ) (F : Family M) (i : ℕ) :=
  ∑ j : Fin F.ℓ with j.val < i, count n F j

structure Bounds (n : ℕ) (F : Family M) : Prop where
  num : F.ℓ ≤ n^2
  pos : ∀ i, 0 < F.m i
  rows : ∀ i, F.m i ≤ n^2
  fits : ∑ i, count n F i ≤ capacity n

abbrev Coins (U : Program) (n : ℕ) := Fin (capacity n) → Fin (radix U n)

end XYSort.RAM.BlockDraw
end

-- Solutions.FiniteTape
section
namespace XYSort
open Finset
abbrev Words (P : Program) (n t : ℕ) := Fin t → Fin (radix P n)

end XYSort
end

-- Solutions.Structured
section
namespace XYSort.RAM
/-- Registers and memory, with the program counter supplied by compilation. -/
structure Data where
  reg : ℕ → ℕ
  mem : ℕ → ℕ

def Data.atPC (s : Data) (pc : ℕ) : State := ⟨pc,s.reg,s.mem⟩

def Data.write (s : Data) (B d v : ℕ) : Data :=
  ⟨fun i => if i = d then v % B else s.reg i, s.mem⟩

def Data.store (s : Data) (a x : ℕ) : Data :=
  ⟨s.reg,fun i => if i = s.reg a then s.reg x else s.mem i⟩

inductive Prim where
  | const (dst value : ℕ)
  | bin (dst : ℕ) (op : Op) (x y : ℕ)
  | load (dst addr : ℕ)
  | store (addr src : ℕ)
  | random (dst : ℕ)
  | query (dst : ℕ) (lhs rhs : List (Bool × ℕ))

def Prim.instr : Prim → Instr
  | .const d v => .const d v
  | .bin d op x y => .bin d op x y
  | .load d a => .load d a
  | .store a x => .store a x
  | .random d => .random d
  | .query d l r => .query d l r

noncomputable def Prim.eval {n : ℕ} (p : Prim) (P : Program) (X Y : Fin n → ℝ)
    (s : Data) (coin : Fin (radix P n)) : Data :=
  let B := radix P n
  match p with
  | .const d v => s.write B d v
  | .bin d op x y => s.write B d (op.eval B (s.reg x) (s.reg y))
  | .load d a => s.write B d (s.mem (s.reg a))
  | .store a x => s.store a x
  | .random d => s.write B d coin.val
  | .query d l r =>
    let a := readSum X Y (s.atPC 0) l
    let b := readSum X Y (s.atPC 0) r
    s.write B d (if a < b then 0 else if a = b then 1 else 2)

inductive Cmd where
  | skip
  | prim (p : Prim)
  | seq (first second : Cmd)
  | ifLE (x y : ℕ) (yes no : Cmd)
  | whileLE (x y : ℕ) (body : Cmd)

namespace Cmd
abbrev const (d v : ℕ) : Cmd := .prim (.const d v)

abbrev bin (d : ℕ) (op : Op) (x y : ℕ) : Cmd := .prim (.bin d op x y)

abbrev load (d a : ℕ) : Cmd := .prim (.load d a)

abbrev store (a x : ℕ) : Cmd := .prim (.store a x)

abbrev random (d : ℕ) : Cmd := .prim (.random d)

abbrev query (d : ℕ) (l r : List (Bool × ℕ)) : Cmd := .prim (.query d l r)

def size : Cmd → ℕ
  | .skip => 0
  | .prim _ => 1
  | .seq a b => a.size + b.size
  | .ifLE _ _ yes no => 1 + no.size + 1 + yes.size
  | .whileLE _ _ body => 2 + body.size + 1

/-- All jump targets are computed relative to the segment's base address.
An unconditional jump compares register zero with itself, preserving its value. -/
def code : Cmd → ℕ → List Instr
  | .skip, _ => []
  | .prim p, _ => [p.instr]
  | .seq a b, pc => a.code pc ++ b.code (pc + a.size)
  | .ifLE x y yes no, pc =>
    let target := pc + 1 + no.size + 1
    .branchLE x y target ::
      (no.code (pc+1) ++ (.branchLE 0 0 (target + yes.size) :: yes.code target))
  | .whileLE x y body, pc =>
    .branchLE x y (pc+2) :: .branchLE 0 0 (pc+2+body.size+1) ::
      (body.code (pc+2) ++ [.branchLE 0 0 pc])

/-- The machine reads a halt instruction when the counter reaches the end. -/
def program (c : Cmd) (factor : ℕ) : Program := ⟨factor,c.code 0⟩

end Cmd
def dropTape {α : Type} (tape : ℕ → α) (t : ℕ) : ℕ → α := fun i => tape (t+i)

/-- Exact timed big-step semantics. The two tests used to exit a loop are
a conditional branch and an unconditional jump. -/
inductive Exec {n : ℕ} (P : Program) (X Y : Fin n → ℝ) :
    (ℕ → Fin (radix P n)) → Cmd → Data → ℕ → Data → Prop where
  | skip {tape s} : Exec P X Y tape .skip s 0 s
  | prim {tape s} (p : Prim) :
      Exec P X Y tape (.prim p) s 1 (p.eval P X Y s (tape 0))
  | seq {tape a b s m z t u} :
      Exec P X Y tape a s t m →
      Exec P X Y (dropTape tape t) b m u z →
      Exec P X Y tape (.seq a b) s (t+u) z
  | ifTrue {tape x y yes no s z t} :
      s.reg x ≤ s.reg y →
      Exec P X Y (dropTape tape 1) yes s t z →
      Exec P X Y tape (.ifLE x y yes no) s (1+t) z
  | ifFalse {tape x y yes no s z t} :
      ¬ s.reg x ≤ s.reg y →
      Exec P X Y (dropTape tape 1) no s t z →
      Exec P X Y tape (.ifLE x y yes no) s (1+t+1) z
  | whileFalse {tape x y s body} :
      ¬ s.reg x ≤ s.reg y →
      Exec P X Y tape (.whileLE x y body) s 2 s
  | whileTrue {tape x y body s m z t u} :
      s.reg x ≤ s.reg y →
      Exec P X Y (dropTape tape 1) body s t m →
      Exec P X Y (dropTape tape (1+t+1)) (.whileLE x y body) m u z →
      Exec P X Y tape (.whileLE x y body) s (1+t+1+u) z

namespace Segment
end Segment
end XYSort.RAM
end

-- Solutions.FillWords
section
namespace XYSort.RAM
def fillWord : Cmd :=
  .seq (.random 4) (.seq (.store 1 4) (.bin 1 .add 1 3))

def fillWords : Cmd := .whileLE 1 2 fillWord

end XYSort.RAM
end

-- Solutions.KeyArray
section
namespace XYSort.RAM
open Finset
def keyArray : Cmd :=
  .seq (.seq (.const 1 1) (.seq (.bin 2 .mul 0 0) (.const 3 1))) fillWords

end XYSort.RAM
end

-- Solutions.KeyCells
section
namespace XYSort.RAM
open Finset
variable {n : ℕ}
/-- Row-major indexing of the n by n array. -/
def indexCell (n : ℕ) : Cell n ≃ Fin (n^2) :=
  finProdFinEquiv.trans (finCongr (pow_two n).symm)

end XYSort.RAM
end

-- Solutions.DecodeWord
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
def straight : List Prim → Cmd
  | [] => .skip
  | p :: ps => .seq (.prim p) (straight ps)

/-- The second array starts at address 1+n². r0 holds n, r3 the constant
one, r5 the scale count b, r6 the sample position. Write the destination
to r8, leaving the input registers and all memory untouched. -/
def destinationCode : List Prim :=
  [.bin 7 .mul 0 0, .bin 7 .add 7 6, .bin 7 .add 7 3, .load 8 7,
   .bin 9 .shl 3 5, .bin 10 .add 5 3, .bin 10 .mul 10 9,
   .bin 8 .rem 8 10, .bin 10 .div 8 9, .bin 10 .shl 3 10,
   .bin 8 .rem 8 9, .bin 8 .rem 8 10, .bin 8 .add 8 6, .bin 8 .add 8 3]

end XYSort.RAM
end

-- Solutions.CompareCells
section
namespace XYSort.RAM
variable {n : ℕ}
/-- The four coordinates, a single two-per-side query, and two constants. -/
def compareSetup : List Prim :=
  [.bin 13 .div 11 0, .bin 14 .rem 11 0, .bin 15 .div 12 0, .bin 16 .rem 12 0,
   .query 17 [(false,13),(true,14)] [(false,15),(true,16)], .const 13 2, .const 14 1]

def compareCells : Cmd :=
  .seq (straight compareSetup)
    (.seq (.ifLE 12 11 (.bin 17 .add 17 14) .skip) (.bin 17 .div 17 13))

variable (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data) (p q : Cell n)
/-- Compare the two cell numbers pointed to by registers a and b.
Only b must survive the first load, which targets register 11. -/
def compareAt (a b : ℕ) : Cmd :=
  .seq (.load 11 a) (.seq (.load 12 b) compareCells)

end XYSort.RAM
end

-- Solutions.ChargedSort
section
namespace XYSort.Charged
variable {α : Type*}
/-- Merge consumes exactly one binary comparison each time two nonempty
lists meet. The second projection counts these comparisons. -/
def merge (cmp : α → α → Bool) (xs ys : List α) : List α × ℕ :=
  match xs,ys with
  | [],bs => (bs,0)
  | as,[] => (as,0)
  | a :: as, b :: bs =>
    if cmp a b then
      let z := merge cmp as (b :: bs)
      (a :: z.1,z.2+1)
    else
      let z := merge cmp (a :: as) bs
      (b :: z.1,z.2+1)

theorem merge_spec (cmp : α → α → Bool) (xs ys : List α) :
    (merge cmp xs ys).1 = xs.merge ys cmp ∧
    (merge cmp xs ys).2 ≤ xs.length + ys.length := by
  induction xs,ys using merge.induct cmp with
  | case1 bs => simp [merge]
  | case2 as h => cases as <;> simp [merge]
  | case3 a as b bs h ih =>
    rw [merge,List.merge,if_pos h,if_pos h]
    refine ⟨congrArg (List.cons a) ih.1,?_⟩
    simpa only [List.length_cons,Nat.add_right_comm as.length 1] using Nat.succ_le_succ ih.2
  | case4 a as b bs h ih =>
    rw [merge,List.merge,if_neg h,if_neg h]
    exact ⟨congrArg (List.cons b) ih.1,Nat.succ_le_succ ih.2⟩

/-- Split into contiguous halves, recursively sort and add the comparison
cost of the merge. The public entry point uses the least sufficient depth. -/
def loop (cmp : α → α → Bool) : ℕ → List α → List α × ℕ
  | 0,xs => (xs,0)
  | _+1,[] => ([],0)
  | _+1,[a] => ([a],0)
  | k+1,a :: b :: xs =>
    let halves := List.MergeSort.Internal.splitInTwo ⟨a::b::xs,rfl⟩
    let left := loop cmp k halves.1.val
    let right := loop cmp k halves.2.val
    let z := merge cmp left.1 right.1
    (z.1,left.2 + right.2 + z.2)

theorem loop_spec (cmp : α → α → Bool) (k : ℕ) (xs : List α) (h : xs.length ≤ 2^k) :
    (loop cmp k xs).1 = xs.mergeSort cmp ∧ (loop cmp k xs).2 ≤ xs.length * k := by
  induction k generalizing xs with
  | zero =>
    match xs with
    | [] => simp [loop]
    | [a] => simp [loop]
    | a::b::xs => simp at h
  | succ k ih =>
    match xs with
    | [] => simp [loop]
    | [a] => simp [loop]
    | a::b::xs =>
      let halves := List.MergeSort.Internal.splitInTwo ⟨a::b::xs,rfl⟩
      have h1 := halves.1.property
      have h2 := halves.2.property
      rw [pow_succ] at h
      have hsum : halves.1.val.length + halves.2.val.length = (a::b::xs).length := by omega
      obtain ⟨e₁,c₁⟩ := ih halves.1.val (by omega)
      obtain ⟨e₂,c₂⟩ := ih halves.2.val (by omega)
      obtain ⟨e,c⟩ := merge_spec cmp (loop cmp k halves.1.val).1 (loop cmp k halves.2.val).1
      rw [show (loop cmp k halves.1.val).1.length = halves.1.val.length by rw [e₁,List.length_mergeSort],
          show (loop cmp k halves.2.val).1.length = halves.2.val.length by rw [e₂,List.length_mergeSort],hsum] at c
      constructor
      · rw [loop,List.mergeSort]
        dsimp only
        exact e.trans (by rw [e₁,e₂])
      · have le := Nat.add_le_add (Nat.add_le_add c₁ c₂) c
        rw [← Nat.add_mul,hsum,← Nat.mul_succ] at le
        exact le

def sort (cmp : α → α → Bool) (xs : List α) : List α × ℕ :=
  loop cmp (Nat.clog 2 xs.length) xs

theorem sort_eq (cmp : α → α → Bool) (xs : List α) :
    (sort cmp xs).1 = xs.mergeSort cmp :=
  (loop_spec cmp _ xs (Nat.le_pow_clog (by decide) _)).1

theorem sort_perm (cmp : α → α → Bool) (xs : List α) :
    (sort cmp xs).1.Perm xs := by
  rw [sort_eq]
  exact List.mergeSort_perm _ _

end XYSort.Charged
end

-- Solutions.MatchedScale
section
namespace XYSort
open Finset
variable {n L : ℕ}
/-- Scales surviving the frequency threshold on one line. Repetitions count
toward the threshold, but there is just one output per retained scale. -/
def lineScales (records : Fin n → List ℕ) (r : ℕ) : Finset ℕ :=
  (univ.biUnion fun i => (records i).toFinset).filter
    fun s => n ≤ 4 * r^2 * (∑ i, (records i).count s)

def rowScales (records : Cell n → List ℕ) (r : ℕ) (i : Fin n) : Finset ℕ :=
  lineScales (fun j => records (i,j)) r

def columnScales (records : Cell n → List ℕ) (r : ℕ) (j : Fin n) : Finset ℕ :=
  lineScales (fun i => records (i,j)) r

end XYSort
end

-- Solutions.PrefixScale
section
namespace XYSort
def prefixBits (D t a : ℕ) := a / 2^(D-t)

def lcp (D a b : ℕ) := Nat.findGreatest (fun t => prefixBits D t a = prefixBits D t b) D

def thirdShift (D : ℕ) := 2^D / 3

end XYSort
end

-- Solutions.ScaleCandidates
section
namespace XYSort
open Finset
/-- Record up to three scales using only the two longest common prefix lengths.
A candidate underflowing zero is omitted, as is a scale outside [0,d). -/
def scaleCandidates (d a b : ℕ) : Finset ℕ :=
  let D := d+3
  let s := thirdShift D
  let t := max (lcp D a b) (lcp D (a+s) (b+s))
  let u := D-t
  ({u-1,u-2,u-3} : Finset ℕ).filter fun h => h < d ∧ h < u

variable {n d : ℕ}
def cellCandidates (d : ℕ) (A B : Fin n → ℤ) (p q : Cell n) :=
  scaleCandidates d (val A B p).toNat (val A B q).toNat

end XYSort
end

-- Solutions.BuildRecords
section
namespace XYSort
open Finset
variable {n d L D : ℕ} [NeZero d]
/-- Rank in the sorted sample. On sampled cells this counts sampled predecessors. -/
def sampleRank (x : Cell n → Fin d) (a : Cell n → ℕ) (p : Cell n) :=
  (univ.filter fun v => x v = 0 ∧ a v < a p).card

theorem sampleRank_lt {x : Cell n → Fin d} {a : Cell n → ℕ} {p q : Cell n}
    (hp : x p = 0) (hlt : a p < a q) : sampleRank x a p < sampleRank x a q := by
  apply card_lt_card
  constructor
  · intro v hv
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _,h₁,h₂.trans hlt⟩
  · intro h
    have := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ p,hp,hlt⟩))).2.2
    exact lt_irrefl _ this

theorem sampleRank_inj {x : Cell n → Fin d} {a : Cell n → ℕ} (ha : Function.Injective a)
    {p q : Cell n} (hp : x p = 0) (hq : x q = 0)
    (e : sampleRank x a p = sampleRank x a q) : p = q := by
  rcases lt_trichotomy (a p) (a q) with h|h|h
  · exact ((sampleRank_lt hp h).ne e).elim
  · exact ha h
  · exact ((sampleRank_lt hq h).ne e.symm).elim

/-- Only the order within the sample is used here. -/
def sampleNeighbors (x : Cell n → Fin d) (a : Cell n → ℕ) (k : ℕ) (p : Cell n) :=
  univ.filter fun q =>
    x p = 0 ∧ x q = 0 ∧ p ≠ q ∧
    sampleRank x a p ≤ sampleRank x a q + k ∧ sampleRank x a q ≤ sampleRank x a p + k

/-- Each neighboring pair contributes each possible scale once. Repetitions
across different neighbors count separately towards the frequency threshold. -/
noncomputable def scaleRecords (x : Cell n → Fin d) (a : Cell n → ℕ)
    (A B : Fin n → ℤ) (L D : ℕ) (p : Cell n) : List ℕ :=
  (sampleNeighbors x a (3*L^2) p).toList.flatMap fun q => (cellCandidates D A B p q).toList

end XYSort
end

-- Solutions.Buckets
section
namespace XYSort
open Finset
variable {n d L k : ℕ} [NeZero d]
variable {a : Cell n → ℕ} {x : Cell n → Fin d} {p q : Cell n}
def bucket (x : Cell n → Fin d) (a : Cell n → ℕ) (k : ℕ) : Finset (Cell n) :=
  univ.filter fun p => x p ≠ 0 ∧ sampleRank x a p = k

theorem sampleRank_lt_size (a : Cell n → ℕ) (hp : x p = 0) :
    sampleRank x a p < sampleSize x := by
  apply card_lt_card
  constructor
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩
  · intro h
    exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ p,hp⟩))).2.2

/-- Every sample rank from zero to the sample size minus one occurs once. -/
theorem sampleRank_existsUnique (ha : Function.Injective a) (hk : k < sampleSize x) :
    ∃! v, x v = 0 ∧ sampleRank x a v = k := by
  let S := univ.filter fun v => x v = 0
  have inj : Set.InjOn (sampleRank x a) ↑S :=
    fun _ hp _ hq eq => sampleRank_inj ha (mem_filter.mp hp).2 (mem_filter.mp hq).2 eq
  have full : S.image (sampleRank x a) = range (sampleSize x) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (sampleRank_lt_size a (mem_filter.mp hv).2)
    · rw [card_range,card_image_of_injOn inj]
      exact le_rfl
  have h : k ∈ S.image (sampleRank x a) := by rw [full]; exact mem_range.mpr hk
  obtain ⟨v,hv,eq⟩ := mem_image.mp h
  have h₀ := (mem_filter.mp hv).2
  exact ⟨v,⟨h₀,eq⟩,fun w hw => sampleRank_inj ha hw.1 h₀ (hw.2.trans eq.symm)⟩

/-- The sampled entry after bucket k, if present. -/
def rightBoundary (x : Cell n → Fin d) (a : Cell n → ℕ) (k : ℕ) : Finset (Cell n) :=
  univ.filter fun p => x p = 0 ∧ sampleRank x a p = k

/-- Merge sort compares entries only within the same bucket. The boundary
is appended separately, and the final bucket has no right boundary. -/
noncomputable def bucketPart (x : Cell n → Fin d) (a : Cell n → ℕ) (k : ℕ) : List (Cell n) :=
  (bucket x a k).toList.mergeSort (fun p q => decide (a p ≤ a q)) ++
    (rightBoundary x a k).toList

/-- Concatenate the sorted buckets in insertion rank order, interleaving
the sample boundaries. This construction includes both outer buckets. -/
noncomputable def bucketOutput (x : Cell n → Fin d) (a : Cell n → ℕ) : List (Cell n) :=
  (List.range (sampleSize x + 1)).flatMap (bucketPart x a)

end XYSort
end

-- Solutions.DyadicSplit
section
namespace XYSort
open Finset
def dyadicI (j k : ℕ) : Finset ℕ := Ico (k*2^j) ((k+1)*2^j)

variable {j k l m x : ℕ}
theorem dyadic_children (Q : Finset ℕ) (j k : ℕ) :
    (Q ∩ dyadicI (j+1) k).card =
      (Q ∩ dyadicI j (2*k)).card + (Q ∩ dyadicI j (2*k+1)).card := by
  have eq : (Q ∩ dyadicI (j+1) k) =
      (Q ∩ dyadicI j (2*k)) ∪ (Q ∩ dyadicI j (2*k+1)) := by
    ext x
    simp only [mem_union,mem_inter,dyadicI,mem_Ico]
    rw [show k * 2^(j+1) = 2*k * 2^j by ring,
      show (k+1) * 2^(j+1) = (2*k+1+1)*2^j by ring]
    have hlo := Nat.mul_le_mul_right (2^j) (show 2*k ≤ 2*k+1 by omega)
    have hhi := Nat.mul_le_mul_right (2^j) (show 2*k+1 ≤ 2*k+1+1 by omega)
    by_cases hm : x ∈ Q
    · simp only [hm,true_and]; omega
    · simp [hm]
  rw [eq,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro x hx hy
  exact (mem_Ico.mp (mem_inter.mp hx).2).2.not_ge (mem_Ico.mp (mem_inter.mp hy).2).1

/-- Descend while one child contains strictly more than two thirds of the
candidates. If neither does, at least one of them has at least one third. -/
theorem descend_dyadic (Q : Finset ℕ) (hq : 1 < Q.card)
    (h k : ℕ) (heavy : 2 * Q.card < 3 * (Q ∩ dyadicI h k).card) :
    ∃ j i : ℕ, j ≤ h ∧ (i+1)*2^j ≤ (k+1)*2^h ∧
      Q.card ≤ 3*(Q ∩ dyadicI j i).card ∧ 3*(Q ∩ dyadicI j i).card ≤ 2*Q.card := by
  induction h generalizing k with
  | zero =>
    have le : (Q ∩ dyadicI 0 k).card ≤ (dyadicI 0 k).card := card_le_card inter_subset_right
    have one : (dyadicI 0 k).card = 1 := by simp [dyadicI]
    omega
  | succ h ih =>
    rw [dyadic_children] at heavy
    have hr : (2*k+1+1)*2^h = (k+1)*2^(h+1) := by ring
    have hl : (2*k+1)*2^h ≤ (k+1)*2^(h+1) := by
      rw [← hr]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    by_cases l : 2 * Q.card < 3 * (Q ∩ dyadicI h (2*k)).card
    · obtain ⟨j,i,hj,hi,lo,up⟩ := ih _ l
      exact ⟨j,i,hj.trans (Nat.le_succ _),hi.trans hl,lo,up⟩
    by_cases r : 2 * Q.card < 3 * (Q ∩ dyadicI h (2*k+1)).card
    · obtain ⟨j,i,hj,hi,lo,up⟩ := ih _ r
      exact ⟨j,i,hj.trans (Nat.le_succ _),hi.trans_eq hr,lo,up⟩
    by_cases has : Q.card ≤ 3 * (Q ∩ dyadicI h (2*k)).card
    · exact ⟨h,2*k,Nat.le_succ _,hl,has,le_of_not_gt l⟩
    · exact ⟨h,2*k+1,Nat.le_succ _,hr.le,by omega,le_of_not_gt r⟩

/-- The balanced interval is a descendant of the root [0, 2^h). -/
theorem dyadic_split (Q : Finset ℕ) {h : ℕ} (hq : 1 < Q.card)
    (hbound : ∀ x ∈ Q, x < 2^h) :
    ∃ j k : ℕ, j ≤ h ∧ (k+1)*2^j ≤ 2^h ∧
      Q.card ≤ 3*(Q ∩ dyadicI j k).card ∧ 3*(Q ∩ dyadicI j k).card ≤ 2*Q.card := by
  have root : Q ⊆ dyadicI h 0 := fun x hx => by simpa [dyadicI] using hbound x hx
  have heavy : 2*Q.card < 3*(Q ∩ dyadicI h 0).card := by
    rw [inter_eq_left.mpr root]
    omega
  simpa only [zero_add, one_mul] using descend_dyadic Q hq h 0 heavy

end XYSort
end

-- Solutions.TriePieces
section
namespace XYSort.Trie
open Finset
abbrev Pieces := Finset (ℕ × ℕ)

variable {D j k l m x : ℕ} {T : Pieces}
/-- Height of the complete binary tree after padding the D+1 depths. -/
def height (D : ℕ) := Nat.clog 2 (D+1)

/-- Generate Q with duplicates removed. One interval per height contains a
given depth, and its first depth is determined by integer division. -/
def candidates (D : ℕ) (depths : Finset ℕ) : Finset ℕ :=
  (depths ×ˢ range (height D + 1)).image fun p => (p.1 / 2^p.2) * 2^p.2

end XYSort.Trie
end

-- Solutions.TrieEdges
section
namespace XYSort.Trie
open Finset
variable {lo hi x j k l m : ℕ}
abbrev Fits (lo hi x j : ℕ) :=
  lo ≤ x / 2^j * 2^j ∧ (x / 2^j + 1) * 2^j ≤ hi + 1

def largest (lo hi x : ℕ) : ℕ := Nat.findGreatest (Fits lo hi x) (height hi)

/-- Each depth contributes its largest admissible piece. Duplicates disappear. -/
def edge (lo hi : ℕ) : Pieces :=
  (Icc lo hi).image fun x => (largest lo hi x, x / 2^(largest lo hi x))

end XYSort.Trie
end

-- Solutions.PrefixCandidates
section
namespace XYSort
open Finset
open scoped Classical
variable {V : Type*} {S : Finset V} {a : V → ℕ} {D t x y : ℕ}
/-- Sample entries in the range of a particular prefix. -/
def prefixRange (S : Finset V) (a : V → ℕ) (D t x : ℕ) : Finset V :=
  S.filter fun i => prefixBits D t (a i) = prefixBits D t x

def firstBy (T : Finset V) (a : V → ℕ) : Finset V :=
  T.filter fun i => ∀ j ∈ T, a i ≤ a j

def lastBy (T : Finset V) (a : V → ℕ) : Finset V :=
  T.filter fun i => ∀ j ∈ T, a j ≤ a i

/-- First and last matches, the last smaller prefix, and the first larger
prefix. The latter two are also the insertion neighbors when there is no match. -/
noncomputable def prefixCandidates (S : Finset V) (a : V → ℕ) (D t x : ℕ) : Finset V :=
  (firstBy (prefixRange S a D t x) a ∪ lastBy (prefixRange S a D t x) a) ∪
  (lastBy (S.filter fun i => prefixBits D t (a i) < prefixBits D t x) a ∪
    firstBy (S.filter fun i => prefixBits D t x < prefixBits D t (a i)) a)

end XYSort
end

-- Solutions.Depths
section
namespace XYSort
open Finset
def depths (D : ℕ) (H : Finset ℕ) :=
  H.biUnion fun s => ({D-(s+1),D-(s+2),D-(s+3)} : Finset ℕ)

end XYSort
end

-- Solutions.TrieSearch
section
namespace XYSort.Trie
open Finset
/-- For a given height we need only test intervals containing some
candidate. This computation uses the candidate list alone. -/
def anchors (Q : Finset ℕ) (j : ℕ) :=
  Q.filter fun x =>
    let m := (Q ∩ dyadicI j (x / 2^j)).card
    Q.card ≤ 3*m ∧ 3*m ≤ 2*Q.card

theorem anchor_exists (Q : Finset ℕ) (hq : 1 < Q.card) :
    ∃ j, (anchors Q j).Nonempty := by
  have hb (x) (hx : x ∈ Q) : x < 2^Nat.clog 2 (Q.sup id + 1) :=
    (Nat.lt_succ_of_le (le_sup (f := id) hx)).trans_le (Nat.le_pow_clog (by decide) _)
  obtain ⟨j,k,_,_,lo,up⟩ := dyadic_split Q hq hb
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q ∩ dyadicI j k).card by omega)
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨left,right⟩ := mem_Ico.mp hx'
  refine ⟨j,x,mem_filter.mpr ⟨hx,?_⟩⟩
  rw [Nat.div_eq_of_lt_le left right]
  exact ⟨lo,up⟩

def splitLevel (Q : Finset ℕ) (hq : 1 < Q.card) :=
  Nat.find (anchor_exists Q hq)

theorem splitLevel_ok (Q : Finset ℕ) (hq : 1 < Q.card) :
    (anchors Q (splitLevel Q hq)).Nonempty := Nat.find_spec (anchor_exists Q hq)

def splitIndex (Q : Finset ℕ) (hq : 1 < Q.card) :=
  (anchors Q (splitLevel Q hq)).min' (splitLevel_ok Q hq) / 2^(splitLevel Q hq)

/-- A round in the lookup model. Only 'ask' may inspect the oracle,
and it incurs one unit of query cost. -/
inductive Probe where
  | done (remaining : Finset ℕ) (depth : ℕ)
  | ask (key : ℕ) (next : Option ℕ → Probe)

structure SearchState where
  remaining : Finset ℕ
  depth : ℕ
  cost : ℕ

def Probe.run (f : ℕ → Option ℕ) : Probe → SearchState
  | .done R d => ⟨R,d,0⟩
  | .ask key next =>
    let s := (next (f key)).run f
    ⟨s.remaining,s.depth,s.cost+1⟩

/-- First ask at the left endpoint. A miss discards the interval. After
a hit, ask at the exclusive right endpoint only if the first answer has
not already reached it. -/
def intervalProbe (Q : Finset ℕ) (j k : ℕ) : Probe :=
  let stop := (k+1)*2^j
  let later := Q.filter (stop ≤ ·)
  .ask (k*2^j) fun
  | none => .done (Q \ dyadicI j k) 0
  | some y =>
    if stop ≤ y then .done later y
    else .ask stop fun
      | none => .done (Q ∩ dyadicI j k) y
      | some z => .done later z

def probe (Q : Finset ℕ) : Probe :=
  if hq : 1 < Q.card then intervalProbe Q (splitLevel Q hq) (splitIndex Q hq)
  else if hn : Q.Nonempty then .ask (Q.min' hn) (fun ans => .done ∅ (ans.getD 0))
  else .done ∅ 0

variable {f : ℕ → Option ℕ}
/-- Retain the deepest match and the sum of all lookup costs. An empty
remaining set causes no further lookups. -/
def rounds (f : ℕ → Option ℕ) (Q : Finset ℕ) : ℕ → SearchState
  | 0 => ⟨Q,0,0⟩
  | t+1 =>
    let s := rounds f Q t
    let u := (probe s.remaining).run f
    ⟨u.remaining,max s.depth u.depth,s.cost+u.cost⟩

/-- The returned pair consists of a depth and the total number of dictionary
lookups. The last extra round handles the possible singleton. -/
def search (f : ℕ → Option ℕ) (Q : Finset ℕ) : ℕ × ℕ :=
  let s := rounds f Q (2*Nat.clog 2 Q.card+1)
  (s.depth,s.cost)

end XYSort.Trie
end

-- Solutions.TrieNodes
section
namespace XYSort.Trie
open Finset
/-- The depths retained on the path of the sampled key y. -/
def nodes (S : Finset ℕ) (D y : ℕ) := insert 0 (insert D (S.image (lcp D y)))

end XYSort.Trie
end

-- Solutions.TrieCanonical
section
namespace XYSort.Trie
open Finset
/-- The first depth of the edge ending at y. The root is a singleton. -/
def low (S : Finset ℕ) (y : ℕ) := if y = 0 then 0 else (S.filter (· < y)).sup id + 1

end XYSort.Trie
end

-- Solutions.TrieDictionary
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D x y z t r : ℕ}
/-- The key is the piece's first depth and actual prefix. Its payload is the
depth of the node at the lower end of the edge. -/
abbrev Record := (ℕ × ℕ) × ℕ

def edgeRecords (S : Finset ℕ) (D y r : ℕ) : Finset Record :=
  (edge (low (nodes S D y) r) r).image fun jk =>
    let t := jk.2*2^jk.1
    ((t,prefixBits D t y),r)

def dictionary (S : Finset ℕ) (D : ℕ) : Finset Record :=
  S.biUnion fun y => (nodes S D y).biUnion fun r => edgeRecords S D y r

def read (T : Finset Record) (key : ℕ × ℕ) : Option ℕ :=
  let R := T.filter (fun e => e.1 = key)
  if h : R.Nonempty then some ((R.image Prod.snd).min' (h.image _)) else none

end XYSort.Trie
end

-- Solutions.TrieRead
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D x y z t r : ℕ}
def ask (S : Finset ℕ) (D x t : ℕ) :=
  read (dictionary S D) (t,prefixBits D t x)

def seek (S : Finset ℕ) (D x : ℕ) (H : Finset ℕ) :=
  search (ask S D x) (candidates D (depths D H))

end XYSort.Trie
end

-- Solutions.ListSearch
section
namespace XYSort
open Finset
variable {V : Type} [DecidableEq V] {D d : ℕ} {v : V → ℕ} {S : Finset V} {p q : V}
/-- Query the compressed dictionary. At a leaf D, use the full key
itself. At a shallower endpoint take one more bit. -/
def requestDepth (S : Finset V) (v : V → ℕ) (D x : ℕ) (H : Finset ℕ) :=
  min D ((Trie.seek (S.image v) D x H).1 + 1)

noncomputable def oneSearch (S : Finset V) (v : V → ℕ) (D x : ℕ) (H : Finset ℕ) :=
  prefixCandidates S v D (requestDepth S v D x H) x

def shifted (D : ℕ) (v : V → ℕ) (p : V) := v p + thirdShift D

noncomputable def listSearch (S : Finset V) (v : V → ℕ) (d : ℕ) (x : V) (H : Finset ℕ) :=
  oneSearch S v (d+3) (v x) H ∪
    oneSearch S (shifted (d+3) v) (d+3) (shifted (d+3) v x) H

end XYSort
end

-- Solutions.Guesses
section
namespace XYSort
open Finset Filter
variable {n d L D : ℕ} [NeZero d] {x : Cell n → Fin d} {a : Cell n → ℕ}
  {A B : Fin n → ℤ} {R : Cell n → List ℕ} {p : Cell n}
def chosenCells (x : Cell n → Fin d) := univ.filter (fun p => x p = 0)

def intVals (A B : Fin n → ℤ) (p : Cell n) := (val A B p).toNat

noncomputable def guesses (x : Cell n → Fin d) (A B : Fin n → ℤ) (D : ℕ)
    (R : Cell n → List ℕ) (L : ℕ) (p : Cell n) :=
  listSearch (chosenCells x) (intVals A B) D p (rowScales R (L^10) p.1) ∪
  listSearch (chosenCells x) (intVals A B) D p (columnScales R (L^10) p.2)

def nearSample (x : Cell n → Fin d) (a : Cell n → ℕ) (L : ℕ) (p i : Cell n) :=
  sampleRank x a i ≤ sampleRank x a p + 3*L^2 ∧ sampleRank x a p ≤ sampleRank x a i + 3*L^2

/-- Trie searches use the compressed dictionary, with exact prefix ranges at the returned depths. -/
def GuessGuarantee (x : Cell n → Fin d) (a : Cell n → ℕ) (A B : Fin n → ℤ) (L D : ℕ) :=
  let R := scaleRecords x a A B L D
  let G := guesses x A B D R L
  (∀ i, (rowScales R (L^10) i).card ≤ 72*L^22 ∧ (columnScales R (L^10) i).card ≤ 72*L^22) ∧
  (∀ p, G p ⊆ chosenCells x ∧ (G p).card ≤ 16) ∧
  ∃ E : Finset (Cell n), E.card ≤ 26*n^2/L ∧ ∀ p ∉ E, ∃ i ∈ G p, nearSample x a L p i

def GoodSample (x : Cell n → Fin d) (a : Cell n → ℕ) (L : ℕ) :=
  (∀ k, (univ.filter fun v => x v = 0 ∧ k ≤ a v ∧ a v < k + L^6).card ≤ 3*L^2) ∧
  (∀ c e, a c + L^5 ≤ a e → ∃ v, x v = 0 ∧ a c < a v ∧ a v < a e) ∧
  ∀ (A B : Fin n → ℤ) (D : ℕ), D ≤ n^2 → (∀ p, 0 ≤ val A B p) →
    Function.Injective (val A B) → (∀ p, intVals A B p < 2^D) →
    CloseOrder a (sumRank A B) (n^2/L^10) → GuessGuarantee x a A B L D

end XYSort
end

-- Solutions.BucketSearch
section
namespace XYSort.Bucket
open Finset
/-- Binary search on inclusive bucket interval [lo, hi]. The second component
counts comparisons with sample entries. -/
def bisect (P : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo,0)
  | fuel+1, lo, hi =>
    if lo < hi then
      let m := (lo+hi)/2
      let z := if P m then bisect P fuel (m+1) hi else bisect P fuel lo m
      (z.1,z.2+1)
    else (lo,0)

variable {P : ℕ → Bool} {s r lo hi : ℕ}
def binary (P : ℕ → Bool) (lo hi : ℕ) :=
  bisect P (Nat.clog 2 (hi-lo+1)) lo hi

/-- Check both boundaries, omitting the missing one at either end. -/
def check (P : ℕ → Bool) (s j : ℕ) : Bool :=
  if j ≤ s then (j == 0 || P (j-1)) && (j == s || !P j) else false

/-- An interval may miss the correct bucket. A returned rank has passed
both boundary checks, for which we charge at most two comparisons. -/
def attempt (P : ℕ → Bool) (s lo hi : ℕ) : Option ℕ × ℕ :=
  let z := binary P lo hi
  (if check P s z.1 then some z.1 else none,z.2+2)

def window (P : ℕ → Bool) (s k g : ℕ) :=
  attempt P s (min s (g-k)) (min s (g+k))

/-- Try each estimate in turn, falling back to the entire sample only if no
estimate produced a verified bucket. -/
def search (P : ℕ → Bool) (s k : ℕ) : List ℕ → Option ℕ × ℕ
  | [] => attempt P s 0 s
  | g::gs =>
    let z := window P s k g
    if z.1 = none then
      let w := search P s k gs
      (w.1,z.2+w.2)
    else z

variable {n d : ℕ} [NeZero d]
/-- The sorted sample array. The defining property is that the cell at an
index is the unique sampled cell having that rank. -/
noncomputable def sampleEntry (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (i : Fin (sampleSize x)) : Cell n :=
  Classical.choose (sampleRank_existsUnique ha i.isLt).exists

/-- One comparison of the i-th cell in true sample order with the query.
There is no comparison for an index past the end of the array. -/
noncomputable def answer (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (p : Cell n) (i : ℕ) : Bool :=
  if h : i < sampleSize x then decide (a (sampleEntry x a ha ⟨i,h⟩) < a p) else false

/-- Guesses are looked up by their precomputed positions in the sorted sample.
The search itself consults only true-order comparisons. -/
noncomputable def findBucket (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (L : ℕ) (p : Cell n) (G : Finset (Cell n)) :=
  search (answer x a ha p) (sampleSize x) (3*L^2) (G.toList.map (sampleRank x a))

end XYSort.Bucket
end

-- Solutions.BucketOutput
section
namespace XYSort.Bucket
open Finset
variable {n d s : ℕ} [NeZero d] {x : Cell n → Fin d} {a : Cell n → ℕ}
    {E : Fin s → Cell n}
/-- The assembly uses only the assignment on nonsampled cells, comparisons
inside each bucket, and the sorted sample array. -/
noncomputable def assemble (x : Cell n → Fin d) (a : Cell n → ℕ)
    (E : Fin s → Cell n) (assign : Cell n → ℕ) : List (Cell n) :=
  (List.range (s+1)).flatMap fun k =>
    (univ.filter fun p => x p ≠ 0 ∧ assign p = k).toList.mergeSort
      (fun p q => decide (a p ≤ a q)) ++
      if hk : k < s then [E ⟨k,hk⟩] else []

/-- Run the verified window searches with any guesses, using the full
sample fallback when needed. No estimate quality is required here. -/
noncomputable def searchAssignment (x : Cell n → Fin d) (a : Cell n → ℕ)
    (ha : Function.Injective a) (L : ℕ) (G : Cell n → Finset (Cell n)) (p : Cell n) : ℕ :=
  (findBucket x a ha L p (G p)).1.getD 0

end XYSort.Bucket
end

-- Solutions.ChargedFallback
section
namespace XYSort.Charged
variable {n : ℕ}
/-- The three-way answer on one X+Y comparison, with the same encoding as
the machine's query instruction. -/
noncomputable def sumCode (X Y : Fin n → ℝ) (p q : Cell n) : ℕ :=
  let a := X p.1 + Y p.2
  let b := X q.1 + Y q.2
  if a < b then 0 else if a = b then 1 else 2

/-- Only on equal real sums are the integer indices needed. -/
noncomputable def sumCmp (X Y : Fin n → ℝ) (p q : Cell n) : Bool :=
  match sumCode X Y p q with
  | 0 => true
  | 1 => decide (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2)
  | _ => false

/-- Enumerate all index pairs by the quotient and remainder of a linear index. -/
def cells (n : ℕ) : List (Cell n) := List.ofFn finProdFinEquiv.symm

theorem cells_all (p : Cell n) : p ∈ cells n :=
  List.mem_ofFn.mpr ⟨finProdFinEquiv p,finProdFinEquiv.symm_apply_apply p⟩

theorem cells_nodup (n : ℕ) : (cells n).Nodup :=
  List.nodup_ofFn_ofInjective finProdFinEquiv.symm.injective

end XYSort.Charged
end

-- Solutions.RangeLoop
section
namespace XYSort.RAM
open Finset
/-- The current register is the address of this iteration. The supplied
body preserves it, the last address and a register holding one. -/
def rangeLoop (cur last one : ℕ) (body : Cmd) : Cmd :=
  .whileLE cur last (.seq body (.bin cur .add cur one))

end XYSort.RAM
end

-- Solutions.OutputLoop
section
namespace XYSort.RAM
/-- Register 0 is n and register 20 points at the first cell number.
Set register 3 to one, register 21 to the final source address and
register 22 to the first output address. -/
def outputSetup : List Prim :=
  [.const 3 1, .bin 21 .mul 0 0, .bin 21 .add 20 21, .bin 21 .sub 21 3, .const 22 0]

/-- Split a row-major cell number by division and remainder. -/
def outputBody : List Prim :=
  [.load 23 20, .bin 24 .div 23 0, .store 22 24, .bin 22 .add 22 3,
   .bin 24 .rem 23 0, .store 22 24, .bin 22 .add 22 3]

def outputLoop : Cmd :=
  .seq (straight outputSetup) (rangeLoop 20 21 3 (straight outputBody))

variable {n base i : ℕ}
variable (P : Program) (X Y : Fin n → ℝ)
/-- Use the array starting at address 1+n², including for n = 0. -/
def outputBaseCode : List Prim :=
  [.const 3 1,.bin 20 .mul 0 0,.bin 20 .add 3 20]

def emitCells := Cmd.seq (straight outputBaseCode) outputLoop

def emitTime (n : ℕ) := 10*n^2+10

end XYSort.RAM
end

-- Solutions.GuardedOutput
section
namespace XYSort.RAM
open Finset
variable {n t u : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {tape : ℕ → Fin (radix P n)} {body : Cmd} {s a b : Data}
def guardedOutput (body : Cmd) : Cmd := .ifLE 0 1 .skip (.seq body emitCells)

end XYSort.RAM
end

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Base (n : ℕ) (s : Data) : Prop :=
  s.reg 0 = n ∧ s.reg 1 = 1 ∧ s.reg 9 = 0

end XYSort.RAM.MS
end

-- Solutions.MergeStepCopy
section
namespace XYSort.RAM.MS
def copyHead (ptr len : ℕ) : List Prim :=
  [.load 10 ptr, .store 6 10, .bin ptr .add ptr 1, .bin len .sub len 1,
   .bin 6 .add 6 1, .bin 8 .sub 8 1]

/-- Compare the right head with the left head, so the left head wins ties.
The empty-run cases avoid reading past either input. -/
def mergeBody : Cmd :=
  .ifLE 4 9 (straight (copyHead 3 5))
    (.ifLE 5 9 (straight (copyHead 2 4))
      (.seq (compareAt 3 2)
        (.ifLE 17 9 (straight (copyHead 3 5)) (straight (copyHead 2 4)))))

def mergeCmd : Cmd := .whileLE 1 8 mergeBody

namespace MergeStep
end MergeStep
end XYSort.RAM.MS
end

-- Solutions.MergeSetup
section
namespace XYSort.RAM.MS
/-- Take one run from the remaining length in r20. -/
def takeChunk (d : ℕ) : Cmd :=
  .seq (.ifLE 21 20 (.bin d .add 21 9) (.bin d .add 20 9))
    (.bin 20 .sub 20 d)

/-- Copy the two input pointers and the output pointer, record the
combined run length, then advance the pointers for the next iteration. -/
def advanceCode : List Prim :=
  [.bin 2 .add 18 9, .bin 3 .add 18 4, .bin 6 .add 19 9,
   .bin 8 .add 4 5, .bin 18 .add 18 8, .bin 19 .add 19 8]

def setupCmd : Cmd :=
  .seq (takeChunk 4) (.seq (takeChunk 5) (straight advanceCode))

end XYSort.RAM.MS
end

-- Solutions.MergePass
section
namespace XYSort.RAM.MS
variable {n : ℕ} {s z : Data} {a d k : ℕ} {xs ys : List (Cell n)}
def passCmd (setup merge : Cmd) : Cmd := .whileLE 1 20 (.seq setup merge)

end XYSort.RAM.MS
end

-- Solutions.MergeRound
section
namespace XYSort.RAM.MS
variable {n : ℕ} {pass : Cmd} (P : Program) (X Y : Fin n → ℝ)
def roundPrep (a d : ℕ) : List Prim :=
  [.bin 18 .add a 9, .bin 19 .add d 9, .bin 20 .add 24 9, .bin 21 .add 25 9]

def sweep (pass : Cmd) (a d : ℕ) :=
  Cmd.seq (straight (roundPrep a d)) (.seq pass (.bin 25 .add 25 25))

def doubleSweep (pass : Cmd) : Cmd := .seq (sweep pass 22 23) (sweep pass 23 22)

end XYSort.RAM.MS
end

-- Solutions.MergeFill
section
namespace XYSort.RAM.MS
def fillSetup : List Prim :=
  [.const 1 1, .const 9 0, .bin 24 .mul 0 0, .bin 22 .add 1 24, .bin 23 .add 22 24,
   .const 25 1, .const 26 0, .bin 27 .sub 24 1]

def fillBody : List Prim := [.bin 28 .add 22 26, .store 28 26]

def fillCmd : Cmd :=
  .seq (straight fillSetup) (rangeLoop 26 27 1 (straight fillBody))

end XYSort.RAM.MS
end

-- Solutions.RAMSort
section
namespace XYSort.RAM.MS
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
def pass : Cmd := passCmd setupCmd mergeCmd

def sort : Cmd := .whileLE 25 24 (doubleSweep pass)

def fallback : Cmd := .seq fillCmd sort

end XYSort.RAM.MS
end

-- Solutions.Perturb
section
namespace XYSort
open Finset Filter Topology
variable {n : ℕ}
noncomputable def perturbX (X : Fin n → ℝ) (ε : ℝ) (i : Fin n) :=
  X i + (↑(i.val * n) : ℝ) * ε

noncomputable def perturbY (Y : Fin n → ℝ) (ε : ℝ) (i : Fin n) :=
  Y i + (↑(i.val + 1) : ℝ) * ε

/-- The integer coefficient of the perturbation in a machine query.
Out-of-range addresses contribute zero, just as in readSum. -/
def readTie (n : ℕ) (s : State) (args : List (Bool × ℕ)) : ℕ :=
  (args.map fun (side,r) => if s.reg r < n then
    (if side then s.reg r + 1 else s.reg r * n) else 0).sum

/-- A fixed perturbation works for every bounded query in every machine state.
Comparing the original real sums and then their integer coefficients reproduces
the machine's three outcomes. It also strictly orders all n² cells. -/
structure Perturbation (X Y : Fin n → ℝ) (C : ℕ) (ε : ℝ) : Prop where
  positive : 0 < ε
  compare : ∀ (s : State) (l r : List (Bool × ℕ)), l.length ≤ C → r.length ≤ C →
    (readSum (perturbX X ε) (perturbY Y ε) s l < readSum (perturbX X ε) (perturbY Y ε) s r ↔
      readSum X Y s l < readSum X Y s r ∨
        (readSum X Y s l = readSum X Y s r ∧ readTie n s l < readTie n s r)) ∧
    (readSum (perturbX X ε) (perturbY Y ε) s l = readSum (perturbX X ε) (perturbY Y ε) s r ↔
      readSum X Y s l = readSum X Y s r ∧ readTie n s l = readTie n s r)
  rank : ∀ p q : Cell n, trueRank X Y p < trueRank X Y q ↔
    perturbX X ε p.1 + perturbY Y ε p.2 < perturbX X ε q.1 + perturbY Y ε q.2

namespace Perturbation
end Perturbation
end XYSort
end

-- Solutions.Clocked
section
namespace XYSort.RAM
def Prim.clockSafe : Prim → Bool
  | .store _ _ => true
  | .const d _ | .bin d _ _ _ | .load d _ | .random d | .query d _ _ =>
    d != 40 && d != 41 && d != 42

def Cmd.clockSafe : Cmd → Bool
  | .skip => true
  | .prim p => p.clockSafe
  | .seq c d | .ifLE _ _ c d => c.clockSafe && d.clockSafe
  | .whileLE _ _ c => c.clockSafe

/-- No instruction overwrites any of the three reserved registers.
The termination bound does not require a restriction on reads. -/
def ClockSafe (cmd : Cmd) : Prop := cmd.clockSafe = true

/-- When the original guard fails, setting 42 to one more than the fuel
makes the next loop test fail, leaving all remaining fuel for later loops. -/
def clockLoop (x y : ℕ) (body : Cmd) : Cmd :=
  .whileLE 42 41 (.ifLE x y (.seq (.bin 41 .sub 41 42) body) (.bin 42 .add 41 42))

def clockCore : Cmd → Cmd
  | .skip => .skip
  | .prim p => .prim p
  | .seq a b => .seq (clockCore a) (clockCore b)
  | .ifLE x y a b => .ifLE x y (clockCore a) (clockCore b)
  | .whileLE x y a => .seq (clockLoop x y (clockCore a)) (.const 42 1)

def clock (cmd : Cmd) : Cmd := .seq (.const 42 1) (clockCore cmd)

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
/-- Restore the size from its backup after execution, even on timeout. -/
def clockReload (cmd : Cmd) : Cmd := .seq (clock cmd) (.bin 0 .mul 40 42)

end XYSort.RAM
end

-- Solutions.ClockSim
section
namespace XYSort.RAM
def clockOrdinary (j : ℕ) : Bool := j != 40 && j != 41 && j != 42

def Prim.clockDeterministic : Prim → Bool
  | .const _ _ => true
  | .bin _ _ i j | .store i j => clockOrdinary i && clockOrdinary j
  | .load _ i => clockOrdinary i
  | .random _ => false
  | .query _ l r => l.all (fun p => clockOrdinary p.2) && r.all (fun p => clockOrdinary p.2)

def Cmd.clockDeterministic : Cmd → Bool
  | .skip => true
  | .prim p => p.clockDeterministic
  | .seq c d => c.clockDeterministic && d.clockDeterministic
  | .ifLE x y c d => (clockOrdinary x && clockOrdinary y) &&
      (c.clockDeterministic && d.clockDeterministic)
  | .whileLE x y c => (clockOrdinary x && clockOrdinary y) && c.clockDeterministic

/-- No random instruction, and no access to the clock registers for reading.
Together with ClockSafe this reserves the three registers for the wrapper. -/
def ClockDeterministic (cmd : Cmd) : Prop := cmd.clockDeterministic = true

end XYSort.RAM
end

-- Solutions.Carry
section
namespace XYSort.Carry
open Finset
def segment (low width a : ℕ) := (a / 2^low) % 2^width

def block (ℓ k a : ℕ) := segment (k*ℓ) ℓ a

end XYSort.Carry
end

-- Solutions.CountDown
section
namespace XYSort.RAM.Count
def descend (src : ℕ) (body : Cmd) : Cmd :=
  .seq (.bin 2 .add src 9) (.whileLE 1 2 (.seq (.bin 2 .sub 2 1) body))

end XYSort.RAM.Count
end

-- Solutions.CountPrefix
section
namespace XYSort.RAM.Count
open Finset MS
def scanSetup (src : ℕ) : List Prim :=
  [.bin 2 .add 23 9, .bin 3 .add 23 25, .bin 3 .sub 3 1, .bin 4 .add src 9]

def scanCmd (src : ℕ) (body : Cmd) : Cmd :=
  .seq (straight (scanSetup src)) (rangeLoop 2 3 1 body)

def clearCmd : Cmd := scanCmd 9 (.store 2 4)

def prefixBody : List Prim := [.load 5 2,.store 2 4,.bin 4 .add 4 5]

def prefixCmd : Cmd := scanCmd 28 (straight prefixBody)

end XYSort.RAM.Count
end

-- Solutions.CountArray
section
namespace XYSort.RAM.Count
def countBody : List Prim :=
  [.bin 3 .add 22 2, .load 3 3, .bin 3 .add 26 3, .load 3 3,
   .bin 3 .div 3 27, .bin 3 .rem 3 25, .bin 3 .add 23 3,
   .load 4 3, .bin 4 .add 4 1, .store 3 4]

def countCmd : Cmd := descend 24 (straight countBody)

end XYSort.RAM.Count
end

-- Solutions.Scatter
section
namespace XYSort.RAM.Count
open Finset MS
def scatterSetup : List Prim :=
  [.bin 2 .add 22 9, .bin 3 .add 22 24, .bin 3 .sub 3 1]

def scatterBody : List Prim :=
  [.load 4 2, .bin 5 .add 26 4, .load 5 5, .bin 5 .div 5 27, .bin 5 .rem 5 25,
   .bin 5 .add 23 5, .load 6 5, .store 6 4, .bin 6 .add 6 1, .store 5 6]

def scatterCmd : Cmd :=
  .ifLE 24 9 .skip (.seq (straight scatterSetup) (rangeLoop 2 3 1 (straight scatterBody)))

end XYSort.RAM.Count
end

-- Solutions.CountPass
section
namespace XYSort.RAM.Count
open MS
def digitCmd (scatter : Cmd) : Cmd :=
  .seq clearCmd (.seq countCmd (.seq prefixCmd scatter))

end XYSort.RAM.Count
end

-- Solutions.IndexBuild
section
namespace XYSort.RAM.WT
open Carry MS
def Source (s : Data) (n a w t : ℕ) (x : ℕ → ℕ) :=
  ∀ k < t, ∀ j < 2*n, s.mem (a+k*(3*n)+j) = block w k (x j)

end XYSort.RAM.WT
end

-- Solutions.SmallLists
section
namespace XYSort
open Finset Filter
namespace Small
variable {n : ℕ}
end Small
def modelBits (n : ℕ) := (if 120000000 ≤ n then 120000000 else 2)*n*ell n+2

end XYSort
end

-- Solutions.TwoArrays
section
namespace XYSort.RAM
def twoArrays : Cmd := .seq keyArray (.seq (.bin 2 .add 2 2) fillWords)

end XYSort.RAM
end

-- Solutions.DecodeLoop
section
namespace XYSort.RAM
/-- r1 is the output cursor, r2 the inclusive last address, r3 the unit
step, r5 the scale parameter and r6 the zero-based query index. -/
def decodeStep : Cmd :=
  .seq (straight destinationCode)
    (.seq (.store 1 8) (.seq (.bin 1 .add 1 3) (.bin 6 .add 6 3)))

def decodeLoop : Cmd := .whileLE 1 2 decodeStep

def decodeInit : List Prim :=
  [.bin 2 .mul 0 0,.bin 1 .add 2 2,.bin 2 .add 1 2,
    .const 3 1,.bin 1 .add 1 3,.const 6 0]

def decodeArray : Cmd := .seq (straight decodeInit) decodeLoop

end XYSort.RAM
end

-- Solutions.ScaleSetup
section
namespace XYSort.RAM
/-- r1 holds the argument and r3 the unit. At the guard r5 = i and
r2 = 2^i + 1, so the branch tests the strict inequality 2^i < r1.
In particular the loop does nothing on arguments 0 and 1. -/
def logStep : List Prim :=
  [.bin 5 .add 5 3,.bin 2 .shl 3 5,.bin 2 .add 2 3]

def logLoop : Cmd := .whileLE 2 1 (straight logStep)

def logSetup : Cmd := .seq (straight [.const 2 2,.const 5 0]) logLoop

def logTime (x : ℕ) := 5*Nat.clog 2 x + 4

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
def scaleInit : List Prim := [.const 3 1,.bin 1 .add 0 0]

/-- Three squarings take ℓ to ℓ⁸ = L⁴, the denominator in the sampling rate.
The final multiply by one saves the length in r4. -/
def sampleCode : List Prim :=
  [.bin 5 .mul 5 5,.bin 5 .mul 5 5,.bin 5 .mul 5 5,
   .bin 1 .mul 0 0,.bin 1 .add 1 3,.bin 1 .div 1 5,.bin 4 .mul 1 3]

def scaleSetup : Cmd :=
  .seq (straight scaleInit) (.seq logSetup (.seq (straight sampleCode) logSetup))

end XYSort.RAM
end

-- Solutions.DualBuild
section
namespace XYSort.RAM.WT
open MS
def blocks (n : ℕ) := 120000000*n+6

end XYSort.RAM.WT
end

-- Solutions.MinorRatio
section
namespace XYSort
open Finset
noncomputable section
variable {m q : ℕ} (F : Fin m → Fin q → ℝ)
/-- Absolute values of the nonzero square minors. There is no ordering
constraint on the embeddings, since permutations only affect the sign. -/
def minorValues : Finset ℝ :=
  ((range (q+1)).biUnion fun r =>
    (univ : Finset ((Fin r ↪ Fin m) × (Fin r ↪ Fin q))).image fun e =>
      |(Matrix.of (fun i j => F (e.1 i) (e.2 j))).det|).filter (fun x => 0 < x)

theorem mem_minorValues (x : ℝ) :
    x ∈ minorValues F ↔ 0 < x ∧
      ∃ (r : ℕ) (f : Fin r → Fin m) (c : Fin r → Fin q),
        Function.Injective f ∧ Function.Injective c ∧
          |(Matrix.of (fun i j => F (f i) (c j))).det| = x := by
  constructor
  · intro hx
    obtain ⟨mem,pos⟩ := mem_filter.mp hx
    obtain ⟨r,_,h⟩ := mem_biUnion.mp mem
    obtain ⟨⟨f,c⟩,_,eq⟩ := mem_image.mp h
    exact ⟨pos,r,f,c,f.injective,c.injective,eq⟩
  · rintro ⟨pos,r,f,c,hf,hc,eq⟩
    have hr : r ≤ q := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hc
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨r,mem_range.mpr (Nat.lt_succ_of_le hr),
      mem_image.mpr ⟨(⟨f,hf⟩,⟨c,hc⟩),mem_univ _,eq⟩⟩,pos⟩

/-- The empty minor ensures the normalization even for an empty matrix. -/
theorem empty_minor : 1 ∈ minorValues F := by
  refine (mem_minorValues F _).mpr ⟨zero_lt_one,0,Fin.elim0,Fin.elim0,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
  rw [Matrix.det_isEmpty,abs_one]

def minMinor : ℝ := (minorValues F).min' ⟨1,empty_minor F⟩

def maxMinor : ℝ := (minorValues F).max' ⟨1,empty_minor F⟩

def minorRatio : ℝ := maxMinor F / minMinor F

end
end XYSort
end

-- Solutions.ProjectionFormula
section
namespace XYSort.Projection
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def aux (P D : Matrix ι ι ℝ) := 1 - P + P * D^2 * P

end XYSort.Projection
end

-- Solutions.ProjectionRound
section
namespace XYSort.Projection
open Matrix Finset
open scoped Matrix.Norms.L2Operator
/-- Round to the nearest multiple of 2⁻ᵇ using the same tie rule everywhere. -/
noncomputable def roundDyadic (b : ℕ) (x : ℝ) : ℝ :=
  (round (x * 2^b) : ℝ) / 2^b

variable {ι κ : Type}
/-- Entrywise rounding, applicable to rectangular blocks and square matrices. -/
noncomputable def roundMatrix (b : ℕ) (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  A.map (roundDyadic b)

end XYSort.Projection
end

-- Solutions.ProjectionPrecision
section
namespace XYSort.Projection
def bits (a₀ b : ℕ) := a₀ + 64*b

def entryBits (m a : ℕ) := a + Nat.clog 2 (2*m) + 2

def inverseBits (a h : ℕ) := a + 2*h + 4

end XYSort.Projection
end

-- Solutions.ProjectionCost
section
namespace XYSort.Projection
open Finset
/-- Interval length after padding the trial with unit multipliers. -/
def padded (T : ℕ) := 2^(Nat.clog 2 T)

end XYSort.Projection
end

-- Solutions.ProjectionSchedule
section
namespace XYSort.Projection
abbrev Vec (m : ℕ) := Fin m → ℝ

variable {m : ℕ} {P S : Type}
/-- The first two parameters of advance are the precision for matrix inversion
and the number of fractional bits for the final symmetric rounding. The step
routine can depend on all earlier decisions through S. -/
structure Engine (m : ℕ) (P S : Type) where
  truncate : ℕ → P → P
  advance : ℕ → ℕ → P → Vec m → P
  step : S → P → S × Vec m

variable {K : Engine m P S} {a₀ : ℕ}
/-- For 2^depth iterations, return the final control state and the product
of the actual chosen factors. The midpoint uses the saved projection p
and the exact first-half product, independently of the first half's errors. -/
def execute (K : Engine m P S) (a₀ : ℕ) : ℕ → S → P → S × Vec m
  | 0,s,p => K.step s p
  | depth+1,s,p =>
    let half := 2^depth
    let a := bits a₀ half
    let first := execute K a₀ depth s (K.truncate (entryBits m a) p)
    let mid := K.advance (inverseBits a half) (entryBits m a) p first.2
    let last := execute K a₀ depth first.1 mid
    (last.1,first.2*last.2)

/-- The last projection starts again from the saved initial approximation. -/
def finish (K : Engine m P S) (a₀ T B : ℕ) (p : P) (D : Vec m) : P :=
  K.advance (inverseBits (a₀+10*B) (padded T)) (entryBits m (a₀+10*B)) p D

end XYSort.Projection
end

-- Solutions.ProjectionAdvance
section
namespace XYSort.Projection
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q : (Matrix ι ι ℝ)} {d : ι → ℝ} {s : ℝ}
def advanceMatrix (inv : ℕ → (Matrix ι ι ℝ) → (Matrix ι ι ℝ)) (i b : ℕ) (Q D : (Matrix ι ι ℝ)) : (Matrix ι ι ℝ) :=
  roundMatrix b (D * Q * inv i (aux Q D) * Q * D)

end
end XYSort.Projection
end

-- Solutions.NormalSolve
section
namespace XYSort.NormalSolve
open Matrix Finset
noncomputable section
section Generic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  (M : Matrix I J ℝ)
end Generic
variable {m q : ℕ} (F : Fin m → Fin q → ℝ) (w : Fin m → ℝ)
def matrix : Matrix (Fin m ⊕ Fin q) (Fin q) ℝ :=
  Matrix.of (Sum.elim (fun i j => w i * F i j) (1 : Matrix (Fin q) (Fin q) ℝ))

def target (m q : ℕ) : Fin m ⊕ Fin q → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

end
end XYSort.NormalSolve
end

-- Solutions.ProjectionNormal
section
namespace XYSort.Projection
open Matrix NormalSolve
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P Q D : Matrix ι ι ℝ}
variable {m q : ℕ} (F : Fin m → Fin q → ℝ) (w d : Fin m → ℝ)
/-- Rescale the first m rows, keeping the q ridge rows unchanged. -/
def rowScaling (q : ℕ) (d : Fin m → ℝ) : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ :=
  diagonal (Sum.elim d (fun _ => 1))

end XYSort.Projection
end

-- Solutions.Dyadic
section
namespace XYSort
noncomputable def roundResidual (m a : ℕ) (approx : ℝ) : ℝ :=
  (⌊(2:ℝ)^a * approx - m⌋ : ℝ) / 2^a

end XYSort
end

-- Solutions.ProjectionRead
section
namespace XYSort.NormalSolve
open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
abbrev AugMatrix (m q : ℕ) := Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℝ

variable {m q a B : ℕ}
def readResidual (P : AugMatrix m q) (i : Fin m) := 1 - (P *ᵥ target m q) (.inl i)

def readSolution (P : AugMatrix m q) (j : Fin q) := (P *ᵥ target m q) (.inr j)

variable (F : Fin m → Fin q → ℝ) (w : Fin m → ℝ)
/-- The stopping test uses only the rounded low-precision residuals. -/
def Stop (H : ℝ) (a : ℕ) (P : AugMatrix m q) : Prop :=
  ((univ.filter fun i => 1 / 3 < roundResidual m a (readResidual P i)).card : ℝ) ≤ m / (2*H)

instance (H : ℝ) (a : ℕ) (P : AugMatrix m q) : Decidable (Stop H a P) := by
  unfold Stop
  infer_instance

end
end XYSort.NormalSolve
end

-- Solutions.ApproxEngine
section
namespace XYSort.NormalSolve
open Projection Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
abbrev Inverter (m q : ℕ) := ℕ → AugMatrix m q → AugMatrix m q

variable {m q : ℕ}
def decideStep (a : ℕ) (H η : ℝ) (s : Option (AugMatrix m q)) (p : AugMatrix m q) :
    Option (AugMatrix m q) × Vec m :=
  match s with
  | some y => (some y, 1)
  | none =>
    if Stop H a p then (some p, 1) else
      (none, fun i => 1 + η * roundResidual m a (readResidual p i))

/-- Symmetrization is the identity on exact symmetric data. It also
makes the stability statement independent of how earlier entries were stored. -/
def balance (Q : AugMatrix m q) := (1/2:ℝ) • (Q+Qᵀ)

def engine (a : ℕ) (H η : ℝ) (inv : Inverter m q) :
    Engine m (AugMatrix m q) (Option (AugMatrix m q)) where
  truncate := roundMatrix
  advance := fun i b Q d => advanceMatrix inv i b (balance Q) (rowScaling q d)
  step := decideStep a H η

end
end XYSort.NormalSolve
end

-- Solutions.TrialParameters
section
namespace XYSort.TrialParams
open Finset
noncomputable section
variable {n m q B : ℕ} {H : ℝ}
def exponent (m : ℕ) : ℕ := 3 + (Nat.clog 2 m + 1)/2

def eta (m : ℕ) : ℝ := 1 / (2:ℝ)^(exponent m)

def trialLength (m B : ℕ) (H : ℝ) : ℕ := ⌈512 * (B:ℝ) * H / eta m⌉₊

end
end XYSort.TrialParams
end

-- Solutions.InitialAccuracy
section
namespace XYSort.NormalSolve
open Matrix Finset Projection
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q B : ℕ} (F : Fin m → Fin q → ℝ) (a : ℕ)
def inputBits (m a : ℕ) := a + Nat.clog 2 m + 4

def roundedInput : Fin m → Fin q → ℝ :=
  roundMatrix (inputBits m a) (Matrix.of F)

def initialMatrix := matrix (roundedInput F a) 1

def initialGram := (initialMatrix F a)ᵀ * initialMatrix F a

def initialProjection (U : Matrix (Fin q) (Fin q) ℝ) :=
  roundMatrix (entryBits m a) (initialMatrix F a * U * (initialMatrix F a)ᵀ)

end
end XYSort.NormalSolve
end

-- Solutions.ProjectionTrial
section
namespace XYSort.NormalSolve
open Projection TrialParams Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q n B : ℕ} {H : ℝ}
abbrev GramInverse (q : ℕ) := ℕ → Matrix (Fin q) (Fin q) ℝ → Matrix (Fin q) (Fin q) ℝ

def first (ginv : GramInverse q) (F : Fin m → Fin q → ℝ) (B a : ℕ) :=
  initialProjection F a (ginv (a+6*B+4) (initialGram F a))

def runSteps (inv : Inverter m q) (a T : ℕ) (H : ℝ) (p : AugMatrix m q) :=
  execute (engine a H (eta m) inv) a (Nat.clog 2 T) none p

def last (inv : Inverter m q) (a T B : ℕ) (H : ℝ) (p : AugMatrix m q) :=
  finish (engine a H (eta m) inv) a T B p (runSteps inv a T H p).2

def roundedAnswer (B : ℕ) (Q : AugMatrix m q) : Fin q → ℤ :=
  fun j => ⌊((2:ℝ)^B)^10 * readSolution Q j + 1/2⌋

def attempt (inv : Inverter m q) (a T B : ℕ) (H : ℝ) (p : AugMatrix m q) :
    Option (Fin q → ℤ) :=
  let r := runSteps inv a T H p
  if r.1.isSome ∧ ∀ i, r.2 i ≤ ((2:ℝ)^B)^6 then
    some (roundedAnswer B (last inv a T B H p))
  else none

def trial (ginv : GramInverse q) (inv : Inverter m q) (F : Fin m → Fin q → ℝ)
    (n B : ℕ) (H : ℝ) : Option (Fin q → ℤ) :=
  let a := 30 * ell n
  let T := trialLength m B H
  if ∀ i j, |F i j| ≤ (2:ℝ)^B then
    attempt inv a T B H (first ginv F B (bits a (padded T)))
  else none

end
end XYSort.NormalSolve
end

-- Solutions.SchurExact
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def Y (C : Matrix ι κ ℝ) (J : Matrix κ κ ℝ) (U : Matrix ι ι ℝ) :=
  J - Cᵀ * U * C

def L (U : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks 1 (-(U*C)) 0 1

def middle (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks U 0 0 V

def combine (C : Matrix ι κ ℝ) (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) :=
  L U C * middle U V * (L U C)ᵀ

end
end XYSort.Schur
end

-- Solutions.SchurPrecision
section
namespace XYSort.Schur
noncomputable section
def depth (d : ℕ) := Nat.clog 2 d

/-- The per-level multiplier 3K is bounded by 2^(8+8(h+g+1)).
The extra g bits account for d in the operator rounding error. -/
def requiredBits (a h g : ℕ) :=
  a+4 + 4*(h+g+1) + g + (8+8*(h+g+1))*g

def dyadicBits (d a h input : ℕ) := max input (requiredBits a h (depth d))

end
end XYSort.Schur
end

-- Solutions.SchurStep
section
namespace XYSort.Schur
open Matrix Projection
open scoped Matrix.Norms.L2Operator
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J : Matrix κ κ ℝ}
variable {s Λ : ℝ} {a b d g r : ℕ}
/-- Invert the leading block, round the perturbed Schur complement before the
second call, then round the result of the exact three-factor product. -/
noncomputable def step (b : ℕ) (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (J : Matrix κ κ ℝ)
    (solve₁ : Matrix ι ι ℝ → Matrix ι ι ℝ) (solve₂ : Matrix κ κ ℝ → Matrix κ κ ℝ) :=
  let U := solve₁ A
  let W := roundMatrix b (Y C J U)
  roundMatrix b (combine C U (solve₂ W))

end XYSort.Schur
end

-- Solutions.SchurDivide
section
namespace XYSort.Schur
open Matrix Projection
open scoped Matrix.Norms.L2Operator
noncomputable section
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

abbrev Halves (n : ℕ) := Fin (n/2) ⊕ Fin (n-n/2)

def splitIndex (n : ℕ) : Fin n ≃ Halves n :=
  (finCongr (show n = n/2+(n-n/2) by omega)).trans finSumFinEquiv.symm

def scalar (b : ℕ) {n : ℕ} (M : Square n) :=
  roundMatrix b (diagonal fun i => (M i i)⁻¹)

/-- At most r levels remain. Early leaves handle the smaller child
when the current order is odd. Both children retain the same dyadic grid. -/
def recurse (b : ℕ) : (r n : ℕ) → Square n → Square n
  | 0,_,M => scalar b M
  | r+1,n,M =>
    if n ≤ 1 then scalar b M else
      let e := splitIndex n
      let W := reindex e e M
      reindex e.symm e.symm
        (step b W.toBlocks₁₁ W.toBlocks₁₂ W.toBlocks₂₂
          (recurse b r (n/2)) (recurse b r (n-n/2)))

def solve (a h input : ℕ) {d : ℕ} (M : Square d) : Square d :=
  recurse (dyadicBits d a h input) (depth d) d M

end
end XYSort.Schur
end

-- Solutions.SchurGeneral
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} {d : ℕ} (e : ι ≃ Fin d) (a h input : ℕ) (M : Matrix ι ι ℝ)
def inverseApprox : Matrix ι ι ℝ :=
  reindex e.symm e.symm (solve a h input (reindex e e M))

end
end XYSort.Schur
end

-- Solutions.RecursiveTrial
section
namespace XYSort.NormalSolve
open TrialParams Projection Finset Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q n B : ℕ} {H : ℝ} {F : Fin m → Fin q → ℝ}
/-- The input parameter to solve records a lower bound on the working
precision. All block operations use exact products between roundings. -/
def schurGram (q : ℕ) : GramInverse q := fun i U => Schur.solve i i 0 U

def schurAdvance (m q : ℕ) : Inverter m q :=
  fun i U => Schur.inverseApprox finSumFinEquiv i i 0 U

def solveTrial (F : Fin m → Fin q → ℝ) (n B : ℕ) (H : ℝ) :=
  trial (schurGram q) (schurAdvance m q) F n B H

end
end XYSort.NormalSolve
end

-- Solutions.DoublingSolver
section
namespace XYSort.NormalSolve
open Finset Filter
noncomputable section
variable {m q n : ℕ} {H : ℝ}
def guess (n k : ℕ) := ell n * 2^k

/-- Run guesses in order, doing no further work after a success. -/
def solveThrough (F : Fin m → Fin q → ℝ) (n : ℕ) (H : ℝ) : ℕ → Option (Fin q → ℤ)
  | 0 => solveTrial F n (guess n 0) H
  | t+1 => match solveThrough F n H t with
    | some y => some y
    | none => solveTrial F n (guess n (t+1)) H

end
end XYSort.NormalSolve
end

-- Solutions.MinorWitness
section
namespace XYSort
open Matrix Finset
variable {m q : ℕ} {F : Fin m → Fin q → ℝ} {D : ℝ}
namespace NormalSolve
variable {n : ℕ} {H : ℝ}
/-- Least natural k with D ≤ 2^k, expressed using the ceiling of D. -/
noncomputable def minorBits (n : ℕ) (D : ℝ) := ell n + Nat.clog 2 ⌈D⌉₊

end NormalSolve
end XYSort
end

-- Solutions.CrossBatches
section
namespace XYSort.Cross
open Finset
variable {M n q r : ℕ}
def LightAt (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n) (r : ℕ) (t : Fin M) :=
  ∀ b c : Bool, (univ.filter fun j => j ≤ t ∧ tag j = tag t ∧
    pairCoord b (P j) = pairCoord b (P t) ∧ pairCoord c (Q j) = pairCoord c (Q t)).card < r

structure Batches (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n)
    (r : ℕ) [NeZero r] (K : ℕ) where
  b : Fin K → Bool
  c : Fin K → Bool
  occ : Fin K → Fin r → Fin M
  inj : ∀ k, Function.Injective (occ k)
  endTime : Fin K → Fin M
  mono : Monotone endTime
  le_end : ∀ k i, occ k i ≤ endTime k
  same_tag : ∀ k i, tag (occ k i) = tag (occ k 0)
  same_P : ∀ k i, pairCoord (b k) (P (occ k i)) = pairCoord (b k) (P (occ k 0))
  same_Q : ∀ k i, pairCoord (c k) (Q (occ k i)) = pairCoord (c k) (Q (occ k 0))
  cover : ∀ t, ¬ LightAt tag P Q r t → ∃ k : Fin K, endTime k ≤ t ∧
    tag t = tag (occ k 0) ∧
    pairCoord (b k) (P t) = pairCoord (b k) (P (occ k 0)) ∧
    pairCoord (c k) (Q t) = pairCoord (c k) (Q (occ k 0))

end XYSort.Cross
end

-- Solutions.CrossSpec
section
namespace XYSort.Cross
open Finset Signed
variable {M n K q r : ℕ}
abbrev Source (n K : ℕ) := Input n ⊕ Fin K

abbrev MixedCoord (n M K : ℕ) := Source n K ⊕ Fin M

def term (neg b : Bool) (p : IndexPair n) : Vertex n :=
  (neg,!b,pairCoord b p)

noncomputable def mixedWeight (P Q : Fin M → IndexPair n)
    (a : Input n → ℝ) (w : Fin K → ℝ) : MixedCoord n M K → ℝ :=
  Sum.elim (Sum.elim a w) (gap P Q a)

structure HeavyData (n M K : ℕ) where
  U : Finset (Fin K)
  G : Finset (Fin M)
  b : Fin M → Bool
  c : Fin M → Bool
  e : Fin M → MixedCoord n M K → ℤ
  w : (Input n → ℝ) → Fin K → ℝ

structure HeavyOK (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n) (r : ℕ)
    (D : HeavyData n M K) : Prop where
  size : D.U.card * r ≤ 8*n*Nat.log 2 (4*n)
  gaps : D.G.card ≤ 4*n
  valid : ∀ t, ¬ LightAt tag P Q r t →
    Forest.mass (D.e t) ≤ 1+8*n ∧
    (∀ x : Input n, D.e t (.inl (.inl x)) = 0) ∧
    (∀ x : Fin K, x ∉ D.U → D.e t (.inl (.inr x)) = 0) ∧
    (∀ j, t < j → D.e t (.inr j) = 0) ∧
    (∃ j, ∀ i, i ∉ D.G → i ≠ j → D.e t (.inr i) = 0) ∧
    ∀ a, Forest.eval (mixedWeight P Q a (D.w a)) (D.e t) =
      value a (term false (D.b t) (P t)) + value a (term true (D.c t) (Q t))

def sources (D : HeavyData n M K) (X : RoundTape n) : Finset (Source n K) :=
  (selected X).image Sum.inl ∪ D.U.image Sum.inr

def HeavyPaired (P Q : Fin M → IndexPair n) (D : HeavyData n M K)
    (l r : ℕ → Vertex n) (t : Fin M) : Prop :=
  Forest.paired l r opp (4*t.val+4) (term false (D.b t) (P t)) (term true (D.c t) (Q t)) ∧
  Forest.paired l r opp (4*t.val+4) (term false (!D.b t) (P t)) (term true (!D.c t) (Q t))

end XYSort.Cross
end

-- Solutions.MixedCompress
section
namespace XYSort.Cross
open Finset Signed
variable {n M K : ℕ}
variable (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M))
/-- Apply a comparison to expressions in the shared input, request and gap variables. -/
def row (i : Fin M) : MixedCoord n M K → ℤ :=
  Φ (false,(P i).1) + Φ (true,(P i).2) - (Φ (false,(Q i).1) + Φ (true,(Q i).2))

noncomputable def compactInputs (i : Fin M) (j : Fin U.card) :=
  row P Q Φ i (.inl (coordOf U j))

def compactGaps (i : Fin M) (j : G) := row P Q Φ i (.inr j.val)

end XYSort.Cross
end

-- Solutions.MixedLight
section
namespace XYSort.Cross
open Finset Filter Signed
variable {n M m q : ℕ}
/-- At each light row, a sampled positive pair requests the negative pair
and a sampled negative pair requests the positive pair. The ambient forest
can contain other edges, including those due to heavy comparisons. -/
def Requested (P Q : Fin M → IndexPair n) (X : RoundTape n) (l r : ℕ → Vertex n)
    (i : Fin M) : Prop :=
  ((∃ t, fires P X t i) → Forest.paired l r opp (4*i.val+4)
    (true,false,(Q i).1) (true,true,(Q i).2)) ∧
  ((∃ t, fires Q X t i) → Forest.paired l r opp (4*i.val+4)
    (false,false,(P i).1) (false,true,(P i).2))

def LightPaired (P Q : Fin M → IndexPair n) (l r : ℕ → Vertex n) (i : Fin M) : Prop :=
  Forest.paired l r opp (4*i.val+4) (false,false,(P i).1) (false,true,(P i).2) ∧
  Forest.paired l r opp (4*i.val+4) (true,false,(Q i).1) (true,true,(Q i).2)

end XYSort.Cross
end

-- Solutions.ScheduleSpec
section
namespace XYSort.Cross
open Finset Signed
variable {M n q K : ℕ}
def ScheduleOK (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (X : RoundTape n)
    (l r : ℕ → Vertex n) (lab : ℕ → MixedCoord n M K → ℤ) : Prop :=
  (∀ t, LightAt tag P Q (lightR n) t → Requested P Q X l r t) ∧
  (∀ t, ¬ LightAt tag P Q (lightR n) t → HeavyPaired P Q D l r t) ∧
  ∀ k < 4*M, Forest.mass (lab k) ≤ 2+8*n ∧
    (∀ x, x ∉ sources D X → lab k (.inl x) = 0) ∧
    (∀ j : Fin M, k/4 < j.val → lab k (.inr j) = 0) ∧
    (∃ S : Finset (Fin M), S.card ≤ 2 ∧ ∀ j, j ∉ D.G → j ∉ S → lab k (.inr j) = 0) ∧
    ∀ a, Forest.eval (mixedWeight P Q a (D.w a)) (lab k) = value a (l k) - value a (r k)

end XYSort.Cross
end

-- Solutions.MixedRow
section
namespace XYSort.Cross
open Finset Signed
variable {n M K q : ℕ} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin q} {D : HeavyData n M K} {X : RoundTape n}
  {l r : ℕ → Vertex n} {lab : ℕ → MixedCoord n M K → ℤ}
def formula (S : Forest.State (Vertex n) (MixedCoord n M K)) (i : Input n) :=
  Forest.phi S opp (false,i)

end XYSort.Cross
end

-- Solutions.MixedSchedule
section
namespace XYSort.Cross
open Finset Signed
open scoped Classical
variable {n M K q : ℕ} {I : Type}
structure Proposal (n : ℕ) (I : Type) where
  u : Vertex n
  v : Vertex n
  z : I → ℤ

def loop (u : Vertex n) : Proposal n I := ⟨u,opp u,0⟩

section Schedule
variable (hn : 0 < n) (p : Fin M → Bool → Proposal n I)
def step (hn : 0 < n) (p : Fin M → Bool → Proposal n I) (k : ℕ) : Proposal n I :=
  if hk : k / 4 < M then p ⟨k / 4,hk⟩ (decide (2 ≤ k%4))
  else loop (false,false,⟨0,hn⟩)

def left (k : ℕ) : Vertex n :=
  let s := step hn p k
  if k%2 = 0 then s.u else s.v

def right (k : ℕ) : Vertex n :=
  let s := step hn p k
  if k%2 = 0 then opp s.v else opp s.u

end Schedule
variable {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n} {D : HeavyData n M K}
/-- Embed a light label by inserting a zero for each cross-pair variable. -/
def embedLabel (z : Coord n M → ℤ) : MixedCoord n M K → ℤ
  | .inl (.inl x) => z (.inl x)
  | .inl (.inr _) => 0
  | .inr j => z (.inr j)

noncomputable def request (neg : Bool) (A B : Fin M → IndexPair n)
    (X : RoundTape n) (i : Fin M) : Proposal n (MixedCoord n M K) :=
  if ∃ t, fires A X t i then
    ⟨(neg,false,(B i).1),(neg,true,(B i).2),embedLabel (label neg A i)⟩
  else loop (neg,false,(B i).1)

def heavy (P Q : Fin M → IndexPair n) (D : HeavyData n M K) (i : Fin M)
    (b : Bool) : Proposal n (MixedCoord n M K) :=
  if b then
    ⟨term false (!D.b i) (P i),term true (!D.c i) (Q i),
      embedLabel (basis (.inr i)) - D.e i⟩
  else
    ⟨term false (D.b i) (P i),term true (D.c i) (Q i),D.e i⟩

noncomputable def proposals (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (X : RoundTape n) (i : Fin M) (b : Bool) :
    Proposal n (MixedCoord n M K) :=
  if LightAt tag P Q (lightR n) i then
    if b then request false Q P X i else request true P Q X i
  else heavy P Q D i b

end XYSort.Cross
end

-- Solutions.Auxiliary
section
namespace XYSort.Auxiliary
open Finset
variable {V I : Type} {r T : ℕ}
/-- Connectivity before processing the next batch. A batch is added
precisely when none of its complementary edges was connected. -/
noncomputable def relation (E : ℕ → Fin r → V × V) : ℕ → Setoid V
  | 0 => Setoid.ker id
  | t+1 => Relation.EqvGen.setoid (fun x y =>
      (relation E t).r x y ∨
      FreshBatch (relation E t) (E t) ∧ ∃ i, E t i = (x,y))

variable (E : ℕ → Fin r → V × V)
variable [NeZero r]
def index (r k : ℕ) [NeZero r] : Fin r := ⟨k % r, Nat.mod_lt k (NeZero.pos _)⟩

/-- Non-fresh batches are represented by loops, so their labels are ignored. -/
noncomputable def edge (k : ℕ) : V × V := by
  classical
  let t := k / r
  let p := E t (index r k)
  exact if FreshBatch (relation E t) (E t) then p else (p.1,p.1)

noncomputable def lhs (k : ℕ) := (edge E k).1

noncomputable def rhs (k : ℕ) := (edge E k).2

variable [DecidableEq V]
variable (gap : ℕ → Fin r → I → ℤ) (var : ℕ → I → ℤ)
def label (k : ℕ) : I → ℤ := gap (k/r) (index r k) - var (k/r)

omit [DecidableEq V] [NeZero r] in
theorem nonfresh {t : ℕ} (h : ¬ FreshBatch (relation E t) (E t)) :
    ∃ i, (relation E t).r (E t i).1 (E t i).2 := by
  unfold FreshBatch at h
  push Not at h
  exact h

/-- Deterministic tie-breaking, matching the chronological RAM test. -/
noncomputable def linked (t : ℕ) : Finset (Fin r) := by
  classical
  exact univ.filter fun i => (relation E t).r (E t i).1 (E t i).2

omit [DecidableEq V] [NeZero r] in
theorem mem_linked (t : ℕ) (i : Fin r) :
    i ∈ linked E t ↔ (relation E t).r (E t i).1 (E t i).2 := by
  classical
  simp [linked]

omit [DecidableEq V] [NeZero r] in
theorem linked_nonempty {t : ℕ} (h : ¬ FreshBatch (relation E t) (E t)) :
    (linked E t).Nonempty := by
  obtain ⟨i,hi⟩ := nonfresh E h
  exact ⟨i,(mem_linked E _ _).mpr hi⟩

noncomputable def first {t : ℕ} (h : ¬ FreshBatch (relation E t) (E t)) : Fin r :=
  (linked E t).min' (linked_nonempty E h)

/-- The expression uses either the new variable, or a difference of
the complementary gap and a single path expression. It does not depend
on any real input values. -/
noncomputable def expression (t : ℕ) : I → ℤ := by
  classical
  exact if hf : FreshBatch (relation E t) (E t) then var t else
    let i := first E hf
    let S := Forest.scan (lhs E) (rhs E) (label gap var) (r*t)
    gap t i - (S.pot (E t i).1 - S.pot (E t i).2)

end XYSort.Auxiliary
end

-- Solutions.HeavyExpressions
section
namespace XYSort.Cross
open Finset Signed
open scoped Classical
variable {M n q r K : ℕ} [NeZero r] {tag : Fin M → Fin q}
    {P Q : Fin M → IndexPair n}
namespace Batches
variable (B : Batches tag P Q r K)
def auxPair (k : Fin K) : Fin r → Vertex n × Vertex n :=
  complementBatch (P ∘ B.occ k) (Q ∘ B.occ k) (B.b k) (B.c k)
    (fun j => (false,B.b k,j)) (fun j => (false,B.c k,j))

section nonempty
variable [NeZero K]
/-- Extend the finite batch list to the index type of the auxiliary scan.
Only its first K entries are accessed. -/
def batch (t : ℕ) : Fin K := ⟨t % K,Nat.mod_lt _ (NeZero.pos K)⟩

def auxEdges (t : ℕ) := B.auxPair (batch t)

noncomputable def fresh : Finset (Fin K) :=
  univ.filter fun k => FreshBatch (Auxiliary.relation B.auxEdges k.val) (B.auxEdges k.val)

def unit (x : MixedCoord n M K) : MixedCoord n M K → ℤ :=
  fun y => if y = x then 1 else 0

def gapUnit (t : ℕ) (i : Fin r) : MixedCoord n M K → ℤ :=
  unit (.inr (B.occ (batch t) i))

def freshVar (t : ℕ) : MixedCoord n M K → ℤ :=
  unit (.inl (.inr (batch t)))

noncomputable def expr (k : Fin K) : MixedCoord n M K → ℤ :=
  Auxiliary.expression B.auxEdges B.gapUnit freshVar k.val

noncomputable def shared (a : Input n → ℝ) (k : Fin K) :=
  value a (term false (B.b k) (P (B.occ k 0))) +
  value a (term true (B.c k) (Q (B.occ k 0)))

noncomputable def auxKept (k : ℕ) :=
  Forest.kept (Auxiliary.lhs B.auxEdges) (Auxiliary.rhs B.auxEdges)
    (Auxiliary.label B.gapUnit freshVar) (r*k)

def edgeTime (j : ℕ) := B.occ (batch (j/r)) (Auxiliary.index r j)

noncomputable def retainedGaps := (B.auxKept K).image B.edgeTime

end nonempty
end Batches
end XYSort.Cross
end

-- Solutions.MixedSystem
section
namespace XYSort.Cross
open Finset Filter Signed Blocks
variable {n M K : ℕ} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {D : HeavyData n M K} {X : RoundTape n}
def sourceLimit (n : ℕ) := volumeLimit n + 8*n*Nat.log 2 (4*n)/lightR n

/-- The two forests, retained variables and coefficient matrices that
precede the change of basis. The matrices are shared over input values. -/
structure System (P Q : Fin M → IndexPair n) (D : HeavyData n M K) (X : RoundTape n)
    (good G : Finset (Fin M)) (Φ : Input n → MixedCoord n M K → ℤ) : Prop where
  loss : M - good.card ≤ 2*groupLoss n (matchingCount n)
  gapCount : G.card ≤ 12*n
  formulaMass : ∀ i, Forest.mass (Φ i) ≤ n^4
  inputCount : (sources D X).card < sourceLimit n
  size : (sources D X).card + Fintype.card G < n^50
  inputSupport : ∀ x u, u ∉ sources D X → Φ x (.inl u) = 0
  gapSupport : ∀ x j, j ∉ G → Φ x (.inr j) = 0
  mass : ∀ i ∈ good, Forest.mass (compactInputs P Q Φ (sources D X) i) +
    Forest.mass (compactGaps P Q Φ G i) ≤ n^4
  causal : ∀ i ∈ good, ∀ j : G, compactGaps P Q Φ G i j ≠ 0 → j.val ≤ i
  identity : ∀ i ∈ good, ∀ a,
    Forest.eval (Sum.elim a (D.w a) ∘ coordOf (sources D X)) (compactInputs P Q Φ (sources D X) i) +
    Forest.eval (gap P Q a ∘ (Subtype.val : G → Fin M)) (compactGaps P Q Φ G i) = 2*gap P Q a i

def Encoded (P Q : Fin M → IndexPair n) (X : RoundTape n) (D : HeavyData n M K)
    (F : Family M) : Prop :=
  ∃ (good G : Finset (Fin M)) (Φ : Input n → MixedCoord n M K → ℤ),
    System P Q D X good G Φ ∧
    ∃ A : Plan M G, Blocks.Valid A n (Hpar n) (digitDepth n) digitRounds good Subtype.val
      (compactInputs P Q Φ (sources D X)) (compactGaps P Q Φ G) ∧
      F.OfPlan A n (Hpar n) digitRounds good (compactGaps P Q Φ G)

end XYSort.Cross
end

-- Solutions.BlockSolver
section
namespace XYSort.Family
open Finset Filter Signed NormalSolve
noncomputable section
variable {n M : ℕ} (D : Family M)
/-- The auxiliary size parameter must dominate the number of sampled
rows. It enters the precision and starting guess logarithmically. -/
def solverSize (n : ℕ) (i : Fin D.ℓ) :=
  max (max 32 n) (max (Hpar n) (blockSampleCount n (D.q i) (Hpar n)))

def sampled (y : D.Tape n) (i : Fin D.ℓ) :=
  fun t => D.mat i (y i t)

def solverThrough (y : D.Tape n) (k : ℕ) (i : Fin D.ℓ) :=
  solveThrough (D.sampled y i) (D.solverSize n i) (Hpar n) k

def solverBits (y : D.Tape n) (i : Fin D.ℓ) :=
  minorBits (D.solverSize n i) (minorRatio (D.sampled y i))

end
end XYSort.Family
end

-- Solutions.ApproxOrder
section
namespace XYSort
open Finset Filter Signed Cross
/-- Uniform error criterion retained by the actual sample. Any later
selection and ordering of the same comparisons can use it. -/
def AcceptsModel {n : ℕ} (X Y : Fin n → ℝ)
    (R : Fin (matchingCount n) → Finset (Cell n × Cell n)) :=
  ∀ A B : Fin n → ℤ,
    (∑ t, ((R t).filter fun e => sumRank A B e.2 < sumRank A B e.1).card) ≤
      lossLimit n (∑ t, (R t).card) →
    CloseOrder (trueRank X Y) (sumRank A B) (n^2 / (Lpar n)^10)

end XYSort
end

-- Solutions.PrefixHash
section
namespace XYSort.PrefixHash
open Finset Filter
variable {D M n : ℕ} {P : Finset ℕ}
/-- Each of the 40 coordinates is an independent choice from the prime list.
Duplicates are allowed. -/
abbrev Tape (P : Finset ℕ) := Fin 40 → P

def key (x : Tape P) (v : ℕ) : Fin 40 → ℕ := fun i => v % (x i).val

/-- All primes in [n, floor(n^(3/2))]. -/
def primes (n : ℕ) := (Icc n (Nat.sqrt (n^3))).filter Nat.Prime

theorem primes_prime (p : ℕ) (hp : p ∈ primes n) : Nat.Prime p := (mem_filter.mp hp).2

/-- Prefix of one of the two D-bit representations, including the empty
prefix when t = 0. -/
def representedPrefix (D : ℕ) (shift : Bool) (t v : ℕ) : ℕ :=
  prefixBits D t (if shift then v + thirdShift D else v)

end XYSort.PrefixHash
end

-- Solutions.TrieHash
section
namespace XYSort.Trie
open Finset PrefixHash
variable {D d n : ℕ} {P : Finset ℕ}
/-- A record retaining only the depth, 40 residues, and end node depth. -/
abbrev ShortRecord := (ℕ × (Fin 40 → ℕ)) × ℕ

def shorten (w : Tape P) (e : Record) : ShortRecord := ((e.1.1,PrefixHash.key w e.1.2),e.2)

def hashed (w : Tape P) (T : Finset Record) := T.image (shorten w)

def hashedAsk (w : Tape P) (S : Finset ℕ) (D x t : ℕ) : Option ℕ :=
  let R := (hashed w (dictionary S D)).filter (fun e =>
    e.1 = (t,PrefixHash.key w (prefixBits D t x)))
  if h : R.Nonempty then some ((R.image Prod.snd).min' (h.image _)) else none

def reprValues (v : Cell n → ℕ) (D : ℕ) (b : Bool) := if b then shifted D v else v

end XYSort.Trie
end

-- Solutions.TrieCosts
section
namespace XYSort.Trie
open Finset
variable {n d : ℕ} [NeZero d]
/-- One of the four searches. The cost here counts dictionary lookups. -/
def probes (S : Finset (Cell n)) (v : Cell n → ℕ) (p : Cell n) (H : Finset ℕ) :=
  (seek (S.image v) (modelBits n+3) (v p) H).2

def probeCost (S : Finset (Cell n)) (v : Cell n → ℕ) (R : Cell n → List ℕ) (L : ℕ)
    (p : Cell n) :=
  let w := shifted (modelBits n+3) v
  let row := rowScales R (L^10) p.1
  let col := columnScales R (L^10) p.2
  probes S v p row + probes S w p row + probes S v p col + probes S w p col

def ValueCosts (u : Cell n → Fin d) (a : Cell n → ℕ) (A B : Fin n → ℤ) :=
  let v := intVals A B
  let w := shifted (modelBits n+3) v
  let S := chosenCells u
  let R := scaleRecords u a A B (Lpar n) (modelBits n)
  (dictionary (S.image v) (modelBits n+3)).card +
    (dictionary (S.image w) (modelBits n+3)).card ≤ (2*S.card+1)*(16*ell n) ∧
  (∑ p, probeCost S v R (Lpar n) p) ≤ 1608 * budget n

end XYSort.Trie
end

-- Solutions.SearchStage
section
namespace XYSort
open Finset Filter Signed Cross
variable {n d M s : ℕ} [NeZero d]
open PrefixHash in
def ReliablePrefixes (v : Cell n → ℕ) (d : ℕ) :=
  (primes n).Nonempty ∧
  ∃ bad : Finset (Tape (primes n)),
    (bad.card : ℝ) / Fintype.card (Tape (primes n)) ≤ 1/(n:ℝ)^8 ∧
    ∀ x ∉ bad, (∀ (shift : Bool) (t : ℕ), t ≤ d+3 → ∀ p q,
      PrefixHash.key x (representedPrefix (d+3) shift t (v p)) =
        PrefixHash.key x (representedPrefix (d+3) shift t (v q)) ↔
      representedPrefix (d+3) shift t (v p) = representedPrefix (d+3) shift t (v q)) ∧
      ∀ (b : Bool) (S : Finset (Cell n)) (p : Cell n) (H : Finset ℕ),
        let f := Trie.reprValues v (d+3) b
        Trie.search (Trie.hashedAsk x (S.image f) (d+3) (f p)) (Trie.candidates (d+3) (depths (d+3) H)) =
          Trie.seek (S.image f) (d+3) (f p) H

def SearchGuarantee (X Y : Fin n → ℝ) (u : Cell n → Fin d) (E : Fin s → Cell n)
    (P Q : Fin M → IndexPair n) (F : Family M) :=
  F.Reduces P Q ∧
  (∀ y : F.Tape n, ∃ x : F.Assignment, F.meets n x y) ∧
  ∃ bad : Finset (F.Tape n), (bad.card : ℝ) / Fintype.card (F.Tape n) ≤ 1/(n:ℝ)^8 ∧
    ∀ y ∉ bad, ∀ x, F.meets n x y →
      (∀ i j, (x i j).natAbs ≤ 2^(22*F.solverBits y i+1)) →
      ∃ A B : Fin n → ℤ, (∀ j, 0 ≤ A j ∧ 0 ≤ B j) ∧ Function.Injective (val A B) ∧
        (∀ i j, j ∉ F.errors x i → sumRank A B (Q (F.row i j)) < sumRank A B (P (F.row i j))) ∧
        CloseOrder (trueRank X Y) (sumRank A B) (n^2 / (Lpar n)^10) ∧
        (∀ p, intVals A B p < 2^(modelBits n)) ∧ ReliablePrefixes (intVals A B) (modelBits n) ∧
        GuessGuarantee u (trueRank X Y) A B (Lpar n) (modelBits n) ∧
        Trie.ValueCosts u (trueRank X Y) A B ∧
        let r := trueRank X Y
        let L := Lpar n
        let G := guesses u A B (modelBits n) (scaleRecords u r A B L (modelBits n)) L
        (∑ p, (Bucket.findBucket u r (trueRank_inj X Y) L p (G p)).2) ≤ 376 * budget n ∧
        ∀ state : State, (let l := Bucket.assemble u r E
                            (Bucket.searchAssignment u r (trueRank_inj X Y) L G)
                          ∀ i : Fin l.length, state.mem (2*i.val) = (l.get i).1.val ∧
                            state.mem (2*i.val+1) = (l.get i).2.val) → sortedOutput X Y state

end XYSort
end

-- Solutions.RestartBound
section
namespace XYSort.RAM
open Finset
/-- The v tape words beginning at instruction offset u. -/
def tapeSlice (P : Program) (n u v : ℕ) (tape : ℕ → Fin (radix P n)) : Words P n v :=
  fun i => tape (u + i.val)

end XYSort.RAM
end

-- Solutions.PrefixIndex
section
namespace XYSort.RAM.WT
open MS Filter PrefixHash
variable {n : ℕ}
def rows (A B : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : j<n then A ⟨j,h⟩ else if h' : j-n<n then B ⟨j-n,h'⟩ else 0

def inputArray (s : Data) (a : ℕ) (A B : Fin n → ℕ) :=
  Source s n a (ell n) (blocks n) (rows A B)

end XYSort.RAM.WT
end

-- Solutions.DecodedArrays
section
namespace XYSort.RAM
/-- A fixed program fragment. The first two loops consume the random
words. All parameter calculations and the third array are deterministic. -/
def decodedArrays : Cmd := .seq twoArrays (.seq scaleSetup decodeArray)

end XYSort.RAM
end

-- Solutions.RadixSetup
section
namespace XYSort.RAM.Count
open MS
def radixStart : List Prim :=
  [.const 3 1, .const 1 2, .bin 1 .add 0 1, .bin 32 .mul 4 3, .bin 33 .mul 5 3]

def radixLayout : List Prim :=
  [.const 1 1, .const 9 0, .bin 24 .mul 0 0, .bin 25 .shl 1 5, .const 26 1, .const 27 1,
   .const 22 4, .bin 22 .mul 22 24, .bin 22 .add 1 22, .bin 28 .add 22 24,
   .bin 23 .add 28 24, .const 6 0, .bin 7 .sub 24 1]

def radixFill : List Prim := [.bin 8 .add 22 6,.store 8 6]

def radixSetup : Cmd :=
  .seq (straight radixStart) (.seq logSetup
    (.seq (straight radixLayout) (rangeLoop 6 7 1 (straight radixFill))))

end XYSort.RAM.Count
end

-- Solutions.LabelSetup
section
namespace XYSort.RAM.Label
open MS Count
def init : List Prim :=
  [.const 1 1, .const 9 0, .bin 24 .mul 0 0, .bin 25 .add 32 9, .const 27 1,
   .bin 28 .add 1 24, .bin 22 .add 28 24, .bin 26 .add 22 24,
   .bin 23 .add 26 24, .const 6 0, .bin 7 .sub 24 1]

def setup : Cmd :=
  .seq (straight init) (rangeLoop 6 7 1 (straight radixFill))

end XYSort.RAM.Label
end

-- Solutions.SortParts
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def partsInit : List Prim :=
  [.bin 29 .add 22 9, .bin 30 .add 23 9, .bin 31 .add 25 9]

def prepPart : List Prim :=
  [.bin 22 .add 28 9, .bin 23 .add 29 9, .load 28 30, .bin 24 .sub 28 22,
   .bin 25 .add 1 9, .bin 29 .add 29 24, .bin 30 .add 30 1, .bin 31 .sub 31 1]

def partsLoop : Cmd := .whileLE 1 31 (.seq (straight prepPart) sort)

def sortParts : Cmd := .seq (straight partsInit) partsLoop

end XYSort.RAM.MS
end

-- Solutions.CheckCells
section
namespace XYSort.RAM
variable {n : ℕ}
namespace Validate
variable (X Y : Fin n → ℝ)
/-- r20 current address, r21 last address, r22 first address, r23
previous address, r24 cell count, r25 unit, r30 success, r31 zero. -/
def initCode : List Prim :=
  [.const 25 1, .const 31 0, .const 30 1, .bin 24 .mul 0 0,
   .bin 20 .add 25 24, .bin 21 .add 24 24, .bin 22 .add 25 24]

def comparePrev : Cmd :=
  .seq (.bin 23 .sub 20 25) (.seq (compareAt 23 20) (.ifLE 17 31 .skip (.const 30 0)))

def inspect : Cmd :=
  .seq (.load 11 20) (.ifLE 24 11 (.const 30 0) (.ifLE 20 22 .skip comparePrev))

def body : Cmd := .ifLE 30 31 .skip inspect

variable (P : Program) (tape : ℕ → Fin (radix P n)) (a : Data)
end Validate
open Validate
def checkCells : Cmd := .seq (straight initCode) (rangeLoop 20 21 25 body)

end XYSort.RAM
end

-- Solutions.LabelSort
section
namespace XYSort.RAM.Label
open Finset
variable {n d : ℕ} [NeZero d]
def sortLabels : Cmd := .seq setup (.seq (Count.digitCmd Count.scatterCmd) MS.sortParts)

end XYSort.RAM.Label
end

-- Solutions.ProbeSpec
section
namespace XYSort.RAM.Locate
open Bucket
variable {n d : ℕ} [NeZero d]
def Sample (X Y : Fin n → ℝ) (x : Cell n → Fin d) (s : Data) (b : ℕ) :=
  ∀ i : Fin (sampleSize x), s.mem (b+i.val) =
    (indexCell n (sampleEntry x (trueRank X Y) (trueRank_inj X Y) i)).val

def Probes (s : Data) (a : ℕ) (js : List ℕ) :=
  ∀ i (hi : i < js.length), s.mem (a+i) = js[i]

def Bracket (js : List ℕ) (r k : ℕ) :=
  (r ≤ k ∨ ∃ j ∈ js, j < r ∧ r ≤ j+1+k) ∧ ∃ j ∈ js, r ≤ j ∧ j ≤ r+k

end XYSort.RAM.Locate
end

-- Solutions.Probe
section
namespace XYSort.RAM.Locate
open Bucket
def probe : Cmd :=
  .seq (.bin 11 .add 2 6)
    (.seq (.load 11 11)
      (.seq compareCells
        (.ifLE 17 9 (.bin 4 .add 6 1) (.bin 5 .add 6 9))))

end XYSort.RAM.Locate
end

-- Solutions.ManyProbes
section
namespace XYSort.RAM.Locate
def tight (pr : Cmd) : Cmd :=
  .ifLE 5 6 .skip (.ifLE 4 6 pr .skip)

def fetch : Cmd := .seq (.load 6 18) (.bin 18 .add 18 1)

def many (cmd : Cmd) : ℕ → Cmd
  | 0 => .skip
  | t+1 => .seq fetch (.seq cmd (many cmd t))

end XYSort.RAM.Locate
end

-- Solutions.BinaryLocate
section
namespace XYSort.RAM.Locate
def binaryGuard : Cmd := .bin 7 .add 4 1

def midpointCode : List Prim :=
  [.bin 6 .add 4 5, .const 7 2, .bin 6 .div 6 7]

def binaryLoop (pr : Cmd) : Cmd :=
  .whileLE 7 5 (.seq (straight midpointCode) (.seq pr binaryGuard))

def binaryCmd (pr : Cmd) : Cmd := .seq binaryGuard (binaryLoop pr)

end XYSort.RAM.Locate
end

-- Solutions.OneLocate
section
namespace XYSort.RAM.Locate
def oneInit : List Prim := [.const 4 0, .bin 5 .add 3 9]

def oneCmd (many : ℕ → Cmd) (bin : Cmd) : Cmd :=
  .seq (straight oneInit) (.seq (many 32) bin)

end XYSort.RAM.Locate
end

-- Solutions.AllLocate
section
namespace XYSort.RAM.Locate
def allCmd (one : Cmd) : Cmd :=
  .seq (.bin 20 .sub 20 1)
    (rangeLoop 12 20 1 (.seq one (.seq (.bin 5 .add 19 12) (.store 5 4))))

end XYSort.RAM.Locate
end

-- Solutions.LocateSetup
section
namespace XYSort.RAM.Locate
def setupCode : List Prim :=
  [.const 1 1,.const 9 0,.const 12 0,.bin 3 .mul 32 1,.bin 20 .mul 0 0,
   .const 19 3,.bin 19 .mul 19 20,.bin 19 .add 1 19,.bin 2 .add 19 20,.bin 18 .add 2 20]

def setup : Cmd := straight setupCode

end XYSort.RAM.Locate
end

-- Solutions.ChargedBuckets
section
namespace XYSort.Charged
open Finset
variable {n d s : ℕ} [NeZero d]
def group (x : Cell n → Fin d) (assign : Cell n → ℕ) (k : ℕ) :=
  univ.filter fun p => x p ≠ 0 ∧ assign p = k

/-- Sort each assigned group and append the boundary when present. -/
noncomputable def part (X Y : Fin n → ℝ) (x : Cell n → Fin d)
    (E : Fin s → Cell n) (assign : Cell n → ℕ) (k : ℕ) : List (Cell n) × ℕ :=
  let z := sort (sumCmp X Y) (group x assign k).toList
  (z.1 ++ if hk : k < s then [E ⟨k,hk⟩] else [], z.2)

noncomputable def assemble (X Y : Fin n → ℝ) (x : Cell n → Fin d)
    (E : Fin s → Cell n) (assign : Cell n → ℕ) : List (Cell n) × ℕ :=
  let parts := (List.range (s+1)).map (part X Y x E assign)
  (parts.flatMap Prod.fst, (parts.map Prod.snd).sum)

end XYSort.Charged
end

-- Solutions.ChargedSample
section
namespace XYSort.Charged
open Finset
variable {n d s : ℕ} [NeZero d]
def sampleCells (x : Cell n → Fin d) :=
  (cells n).filter fun p => decide (x p = 0)

theorem mem_sampleCells (x : Cell n → Fin d) (p : Cell n) :
    p ∈ sampleCells x ↔ x p = 0 := by
  simp [sampleCells,cells_all]

theorem sampleCells_nodup (x : Cell n → Fin d) : (sampleCells x).Nodup :=
  (cells_nodup _).filter _

theorem sampleCells_length (x : Cell n → Fin d) :
    (sampleCells x).length = sampleSize x := by
  have eq : (sampleCells x).toFinset = univ.filter fun p => x p = 0 := by
    ext p
    simp [mem_sampleCells]
  rw [← List.toFinset_card_of_nodup (sampleCells_nodup x),eq]
  rfl

noncomputable def sampleSort (X Y : Fin n → ℝ) (x : Cell n → Fin d) :=
  sort (sumCmp X Y) (sampleCells x)

theorem sampleSort_length (X Y : Fin n → ℝ) (x : Cell n → Fin d) :
    (sampleSort X Y x).1.length = sampleSize x :=
  (sort_perm _ _).length_eq.trans (sampleCells_length x)

noncomputable def sampleArray (X Y : Fin n → ℝ) (x : Cell n → Fin d)
    (i : Fin (sampleSize x)) : Cell n :=
  (sampleSort X Y x).1.get (Fin.cast (sampleSort_length X Y x).symm i)

end XYSort.Charged
end

-- Solutions.FuelSetup
section
namespace XYSort.RAM
def fuelInit : List Prim := [.const 3 1,.bin 1 .add 0 3]

def fuelFloor : Cmd := .ifLE 5 3 (.const 5 1) .skip

def fuelFinish (C : ℕ) : List Prim :=
  [.bin 40 .mul 0 3,.const 42 1,.const 41 C,
   .bin 4 .mul 0 0,.bin 4 .mul 4 5,.bin 41 .mul 41 4]

def fuelSetup (C : ℕ) : Cmd :=
  .seq (straight fuelInit) (.seq logSetup
    (.seq (.bin 1 .mul 5 3) (.seq logSetup (.seq fuelFloor (straight (fuelFinish C))))))

def fuelTime (n : ℕ) :=
  2 + (logTime (n+1) + (1 + (logTime (Nat.log 2 n + 1) + (2+6))))

end XYSort.RAM
end

-- Solutions.VerifiedFallback
section
namespace XYSort.RAM
open Finset
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
def attempt (C : ℕ) (cmd : Cmd) := Cmd.seq (fuelSetup C) (clockReload cmd)

def verifyOrSort := Cmd.seq checkCells
  (.seq (.const 31 0) (.ifLE 30 31 MS.fallback .skip))

def safeBody (C : ℕ) (cmd : Cmd) := Cmd.seq (attempt C cmd) verifyOrSort

end XYSort.RAM
end

-- Solutions.FinishMachine
section
namespace XYSort.RAM.Locate
open Finset
variable {n d : ℕ} [NeZero d]
def locate := allCmd (oneCmd (many (tight probe)) (binaryCmd probe))

def finish : Cmd := .seq setup (.seq locate (.seq (.bin 32 .add 3 1) Label.sortLabels))

/-- The input needed by the final machine. A list of 32 endpoint probes
per cell is sufficient. The exception set is used only in the cost proof. -/
def Prepared (P : Program) (X Y : Fin n → ℝ) (s : Data) :=
  ∃ (d : ℕ) (_ : NeZero d) (x : Cell n → Fin d) (E : Finset (Cell n)) (js : Cell n → List ℕ),
    s.reg 0 = n ∧ s.reg 32 = sampleSize x ∧
    Sample X Y x s (1+4*n^2) ∧
    (∀ p, Probes s (1+5*n^2+32*(indexCell n p).val) (js p)) ∧
    (∀ p, (js p).length = 32) ∧ (∀ p, ∀ j ∈ js p, j < radix P n) ∧
    E.card ≤ 26*n^2/Lpar n ∧
    (∀ p ∉ E, Bracket (js p) (sampleRank x (trueRank X Y) p) (6*(Lpar n)^2)) ∧
    (∀ i, (bucket x (trueRank X Y) i).card ≤ (Lpar n)^5)

end XYSort.RAM.Locate
end

-- Solutions.ReplayFixed
section
namespace XYSort.RAM
variable {n t : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {tape : ℕ → Fin (radix P n)} {body : Cmd} {s a : Data}
def Launched (P : Program) (X Y : Fin n → ℝ) (s a : Data) (C : ℕ) : Prop :=
  ∀ tape, Exec P X Y tape (fuelSetup C) s (fuelTime n) a

end XYSort.RAM
end

-- Solutions.PivotTests
section
namespace XYSort
open Finset Module
variable {m q : ℕ} {K : Type} [Field K]
def rowTest (a : Fin q → K) : (Fin q → K) →ₗ[K] K where
  toFun w := ∑ i, a i * w i
  map_add' := by
    intro x y
    simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro c x
    simp [mul_sum,mul_left_comm]

def orthogonalRows (g : Fin m → Fin q → K) (P : Finset (Fin m)) :
    Submodule K (Fin q → K) where
  carrier := {w | ∀ j ∈ P, rowTest (g j) w = 0}
  zero_mem' := fun j _ => map_zero _
  add_mem' := by
    intro x y hx hy j hj
    rw [map_add,hx j hj,hy j hj,add_zero]
  smul_mem' := by
    intro c x hx j hj
    rw [map_smul,hx j hj,smul_zero]

end XYSort
end

-- Solutions.PivotScan
section
namespace XYSort
open Finset
open scoped Classical
variable {M q : ℕ} {K : Type} [Field K]
noncomputable def pivotPrefix (g : Fin M → Fin q → K) (good : Finset (Fin M))
    (x : (S : Finset (Fin M)) → Fin 20 → orthogonalRows g S) : ℕ → Finset (Fin M)
  | 0 => ∅
  | t+1 =>
    let S := pivotPrefix g good x t
    if ht : t < M then
      let j : Fin M := ⟨t,ht⟩
      if j ∈ good ∧ ∃ r, (∑ i, g j i * (x S r).val i) ≠ 0 then insert j S else S
    else S

/-- The current set of pivots determines the twenty orthogonal test
vectors. Dropping a row leaves the set and therefore the vectors unchanged. -/
noncomputable def pivotScan [Fintype K] (g : Fin M → Fin q → K) (good : Finset (Fin M))
    (x : (S : Finset (Fin M)) → Fin 20 → orthogonalRows g S) : Finset (Fin M) :=
  pivotPrefix g good x M

end XYSort
end

-- Solutions.PivotTestTape
section
namespace XYSort
open Finset
open scoped Classical
variable {M q : ℕ} {K : Type} [Field K]
abbrev TestTape (g : Fin M → Fin q → K) :=
  (S : Finset (Fin M)) → Fin 20 → orthogonalRows g S

end XYSort
end

-- Solutions.PivotExperiment
section
namespace XYSort.Pivot
open Finset Blocks PrefixHash
open scoped Classical
noncomputable section
variable {n M q : ℕ} {good P : Finset (Fin M)}
    {g : Fin M → Fin q → ℤ} {α : Fin M → Fin M → ℚ}
abbrev Prime (n : ℕ) := ↥(primes n)

instance prime_fact (p : Prime n) : Fact p.val.Prime :=
  ⟨primes_prime p p.property⟩

def reduced (g : Fin M → Fin q → ℤ) (p : Prime n) (i : Fin M) (j : Fin q) : ZMod p.val :=
  g i j

abbrev Draw (n : ℕ) (g : Fin M → Fin q → ℤ) :=
  Prime n × ((p : Prime n) → TestTape (reduced g p))

def scan (g : Fin M → Fin q → ℤ) (good : Finset (Fin M)) (p : Prime n)
    (x : TestTape (reduced g p)) := pivotScan (reduced g p) good x

def trial (good : Finset (Fin M)) (w : Draw n g) : Finset (Fin M) :=
  scan g good w.1 (w.2 w.1)

end
end XYSort.Pivot
end

-- Solutions.PivotMajority
section
namespace XYSort
open Finset
variable {α : Type} [DecidableEq α]
/-- Search only the values actually returned by the trials. -/
def majority40 (f : Fin 40 → α) : Option α :=
  (List.ofFn f).find? fun a => decide (20 < (univ.filter (fun i => f i = a)).card)

end XYSort
end

-- Solutions.PivotStage
section
namespace XYSort
open Finset Filter Blocks Signed
open scoped Classical
set_option synthInstance.maxSize 512
namespace Pivot
noncomputable section
variable {n M q : ℕ} {g : Fin M → Fin q → ℤ}
def select (good : Finset (Fin M)) (x : Fin 40 → Draw n g) :=
  majority40 (trial good ∘ x)

def Accurate (n : ℕ) (g : Fin M → Fin q → ℤ) (good P : Finset (Fin M)) :=
  Nonempty (Prime n) ∧
  ((univ.filter fun x : Fin 40 → Draw n g => select good x ≠ some P).card:ℝ) /
    Fintype.card (Fin 40 → Draw n g) ≤ 1/(n:ℝ)^10

end
end Pivot
namespace Cross
/-- The pivot experiment recovers the specific chronological basis
underlying the matrices of this family. -/
def PivotRecovery {n M K : ℕ} (P Q : Fin M → IndexPair n) (X : RoundTape n)
    (D : HeavyData n M K) (F : Family M) :=
  ∃ (good G : Finset (Fin M)) (Φ : Input n → MixedCoord n M K → ℤ),
    System P Q D X good G Φ ∧
    ∃ A : Plan M G, Blocks.Valid A n (Hpar n) (digitDepth n) digitRounds good Subtype.val
       (compactInputs P Q Φ (sources D X)) (compactGaps P Q Φ G) ∧
      F.OfPlan A n (Hpar n) digitRounds good (compactGaps P Q Φ G) ∧
      Pivot.Accurate n (compactInputs P Q Φ (sources D X)) good A.P

end Cross
end XYSort
end

-- Solutions.SolvedBlocks
section
namespace XYSort
open Finset Filter Signed Cross
variable {n d s M : ℕ} [NeZero d]
namespace Charged
/-- Sum the actual comparison counts, including the sample and all
bucket sorts. Output is stored as row-major IDs before the final loop. -/
def FinishSpec (X Y : Fin n → ℝ) (x : Cell n → Fin d) (G : Cell n → Finset (Cell n)) :=
  let r := trueRank X Y
  let assign := Bucket.searchAssignment x r (trueRank_inj X Y) (Lpar n) G
  let ans := assemble X Y x (sampleArray X Y x) assign
  (sampleSort X Y x).2 +
    (∑ p, (Bucket.findBucket x r (trueRank_inj X Y) (Lpar n) p (G p)).2) +
    ans.2 ≤ 397*budget n ∧
  ans.1 = bucketOutput x r ∧
  ∀ P : Program, 2 ≤ P.factor → ∀ (tape : ℕ → Fin (radix P n)) (z : RAM.Data),
    z.reg 0 = n →
    (∀ i : Fin ans.1.length, z.mem (1+n^2+i.val) = (RAM.indexCell n (ans.1.get i)).val) →
    ∃ z', RAM.Exec P X Y tape RAM.emitCells z (RAM.emitTime n) z' ∧
      ∀ pc, sortedOutput X Y (z'.atPC pc)

end Charged
/-- The integer response for every sampled block is the stabilized
output of the concrete recursive least-squares trials. The lists are produced by the bounded
shift and pivot construction. Its machine cost remains to be proved. -/
def SolvedBlocks (X Y : Fin n → ℝ) (x : Cell n → Fin d)
    (P Q : Fin M → IndexPair n) (F : Family M) :=
  F.Reduces P Q ∧
  ∃ bad : Finset (F.Tape n), (bad.card : ℝ) / Fintype.card (F.Tape n) ≤ 1/(n:ℝ)^8 ∧
    ∀ y ∉ bad, ∃ (v : F.Assignment) (k : ℕ),
      (∀ t ≥ k, ∀ i, F.solverThrough y t i = some (v i)) ∧ F.meets n v y ∧
      (∀ i j, (v i j).natAbs ≤ 2^(22*F.solverBits y i+1)) ∧
      ∃ A B : Fin n → ℤ, (∀ j, 0 ≤ A j ∧ 0 ≤ B j) ∧ Function.Injective (val A B) ∧
        (∀ i j, j ∉ F.errors v i → sumRank A B (Q (F.row i j)) < sumRank A B (P (F.row i j))) ∧
        CloseOrder (trueRank X Y) (sumRank A B) (n^2 / (Lpar n)^10) ∧
        (∀ p, intVals A B p < 2^(modelBits n)) ∧ ReliablePrefixes (intVals A B) (modelBits n) ∧
        GuessGuarantee x (trueRank X Y) A B (Lpar n) (modelBits n) ∧
        Trie.ValueCosts x (trueRank X Y) A B ∧
        let G := guesses x A B (modelBits n)
          (scaleRecords x (trueRank X Y) A B (Lpar n) (modelBits n)) (Lpar n)
        Charged.FinishSpec X Y x G

end XYSort
end

-- Solutions.RadixLoop
section
namespace XYSort.RAM.Count
open MS
def nextDigit : List Prim :=
  [.bin 27 .mul 27 25, .bin 2 .add 22 9, .bin 22 .add 28 9, .bin 28 .add 2 9]

def radixLoop (cmd : Cmd) : ℕ → Cmd
  | 0 => .skip
  | t+1 => .seq (radixLoop cmd t) (.seq cmd (straight nextDigit))

end XYSort.RAM.Count
end

-- Solutions.SortSample
section
namespace XYSort.RAM
def sortSampleSetup : List Prim :=
  [.bin 24 .mul 0 0, .const 22 4, .bin 22 .mul 22 24, .bin 22 .add 1 22,
    .bin 23 .add 22 24, .bin 24 .add 32 9, .const 25 1]

def sortSampleCmd : Cmd := .seq (straight sortSampleSetup) MS.sort

end XYSort.RAM
end

-- Solutions.SelectSort
section
namespace XYSort.RAM
/-- Order all cell IDs by random word, then sort the selected prefix
    by the underlying X+Y values. -/
def selectSort (factor : ℕ) : Cmd :=
  .seq Count.radixSetup
    (.seq (Count.radixLoop (Count.digitCmd Count.scatterCmd) (factor+1)) sortSampleCmd)

end XYSort.RAM
end

-- Solutions.TapeToSample
section
namespace XYSort.RAM
open Finset Filter Signed Cross
def samplePrefix (factor : ℕ) := Cmd.seq decodedArrays (selectSort factor)

end XYSort.RAM
end

-- Solutions.Analyzed
section
namespace XYSort.RAM
open Finset Filter Signed Cross
variable {n : ℕ}
/-- The machine data behind the mathematical argument. The witnesses for
the perturbed order and signed systems are available to the proof. Only
the sample, key array and destinations are required to be in memory. -/
def Analyzed (X Y : Fin n → ℝ) (C : ℕ) (z : Data) :=
  ∃ inst : NeZero (sampleDenom n),
  let s := sampleLength n
  let b := scales n
  z.reg 0 = n ∧ z.reg 32 = s ∧ z.reg 33 = b ∧
  (∀ i, 1+7*n^2 ≤ i → z.mem i = 0) ∧
  ∃ ε, Perturbation X Y C ε ∧
  ∃ (x : Cell n → Fin (sampleDenom n)) (E : Fin s → Cell n) (y : Fin s → Query b),
    x ∈ @samples n (sampleDenom n) inst ∧
    StrictMono (trueRank X Y ∘ E) ∧ (∀ v, x v = 0 ↔ ∃ i, E i = v) ∧
    (∀ i : Fin s, z.mem (1+2*n^2+i.val) = destination i (y i)) ∧
    (∀ i : Fin s, z.mem (1+4*n^2+i.val) = (indexCell n (E i)).val) ∧
        (∀ k, (bucket x (trueRank X Y) k).card ≤ (Lpar n)^5) ∧
        GoodSample x (trueRank X Y) (Lpar n) ∧
        ∃ R : Fin (matchingCount n) → Finset (Cell n × Cell n),
          QueryPartition (trueRank X Y) E y R ∧ AcceptsModel X Y R ∧
          let M := ∑ j, (R j).card
          let a := fun p : Input n => if p.1 then perturbY Y ε p.2 else perturbX X ε p.2
          ∃ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
            (∀ i, 0 < gap P Q a i) ∧ Monotone (gap P Q a) ∧
            (∀ r : Cell n → ℕ, (∑ j, ((R j).filter fun e => r e.2 < r e.1).card) =
              (univ.filter fun i => r (P i) < r (Q i)).card) ∧
            ∃ (K : ℕ) (D : HeavyData n M K), HeavyOK tag P Q (lightR n) D ∧
            ∃ B : Finset (RoundTape n),
              (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
              ∀ T ∉ B, ∃ F : Family M, Encoded P Q T D F ∧ PivotRecovery P Q T D F ∧
                (∀ y : F.Tape n, (∑ i, F.solverBits y i) ≤ 5000000*n*ell n) ∧
                SolvedBlocks X Y x P Q F

end XYSort.RAM
end

-- Solutions.PrefixGuard
section
namespace XYSort.RAM
def prefixGuard (factor : ℕ) : Cmd :=
  .seq (.const 39 3) (.ifLE 0 39 .skip (.seq (.const 39 0) (samplePrefix factor)))

end XYSort.RAM
end

-- Solutions.WholeMachine
section
namespace XYSort.RAM
open Finset Filter
variable {n : ℕ}
def completeBody (f C : ℕ) (middle : Cmd) : Cmd :=
  .seq (prefixGuard f) (safeBody C (.seq middle Locate.finish))

def completeProgram (f C : ℕ) (middle : Cmd) :=
  (guardedOutput (completeBody f C middle)).program f

/-- A sufficient contract for the middle stage. On a good sample, the
command has fresh random words. It may fail on a small fraction of these.
The proof never requires it to sort the sample or search the buckets. -/
def MakesProbes (cmd : Cmd) (C f e k : ℕ) : Prop :=
  ClockSafe cmd ∧ 0 < C ∧ 15 ≤ f ∧ Even (f+1) ∧ 100*C < 2^(f-5) ∧
  let P := completeProgram f C cmd
  ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, ∀ X Y : Fin n → ℝ, ∀ s : Data,
    Analyzed X Y k s → (∀ i, s.mem i < radix P n) →
    ∃ v ≤ L, ∃ B : Finset (Words P n v),
      (B.card:ℝ) / Fintype.card (Words P n v) ≤ (e:ℝ)/(n:ℝ)^5 ∧
      ∀ (w : ℕ → Fin (radix P n)), tapeSlice P n 0 v w ∉ B →
      ∀ a : Data, a.mem = s.mem → a.reg 0 = n → a.reg 32 = sampleLength n → a.reg 33 = scales n →
      a.reg 40 = n → a.reg 41 = C*budget n → a.reg 42 = 1 → a.reg 41+1 < radix P n → Launched P X Y s a C →
      ∃ t z, Exec P X Y w (clockCore cmd) a t z ∧
        111000*budget n ≤ z.reg 41 ∧ Locate.Prepared P X Y z

end XYSort.RAM
end

-- Solutions.IndexedTarget
section
namespace XYSort.RAM.Endpt
open Finset Filter
variable {n d : ℕ} [NeZero d]
def toListNat (A : Fin n → ℤ) (i : Fin n) := (A i).toNat

/-- Large tables are placed above the memory used by the numerical solver. -/
def Blank (n : ℕ) (s : Data) := ∀ i, n^6 ≤ i → s.mem i = 0

end XYSort.RAM.Endpt
end

-- Solutions.OrderedTags
section
namespace XYSort.RAM.Gap
open Finset
variable {n m C : ℕ} {X Y : Fin n → ℝ} {ε : ℝ} {z : Data}
    {R : Fin (matchingCount n) → Finset (Cell n × Cell n)}
def Links (z : Data) (tag : Fin m → Fin (matchingCount n)) (P Q : Fin m → IndexPair n) :=
  ∀ i : Fin m,
    let src := z.mem (n^3+i.val)
    let dst := z.mem (1+2*n^2+src)
    src < sampleLength n ∧ dst < sampleLength n ∧
    z.mem (1+21*n^2+src)=(tag i).val+1 ∧ z.mem (1+4*n^2+dst)=(indexCell n (P i)).val ∧
      z.mem (1+4*n^2+src)=(indexCell n (Q i)).val

end XYSort.RAM.Gap
end

-- Solutions.LightLaw
section
namespace XYSort.RAM.Request
open Finset
open scoped Classical
variable {n M : ℕ} {U : Program}
def count (n : ℕ) := roundCount n * ell n

end XYSort.RAM.Request
end

-- Solutions.LightRead
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data}
structure Space (U : Program) (n : ℕ) : Prop where
  hn : 32 ≤ n
  fit : count n * (2*n) ≤ n^2
  small : n ≤ n^2
  mid : 24*n^2 ≤ n^3
  big : 2*n^3 ≤ n^4
  rad : n^4+n^2 < radix U n

end XYSort.RAM.Request
end

-- Solutions.LightRootRAM
section
namespace XYSort.RAM.Request
open MS
set_option exponentiation.threshold 1100
variable {n : ℕ} {U : Program} {s z : Data}
variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
def rootInit : List Prim := [.const 6 0,.const 7 0,.bin 8 .sub 0 1,.const 11 1000]

def powStart : List Prim := [.bin 6 .add 6 1,.const 7 1,.const 10 1]

def power : Cmd := .seq (straight powStart) (rangeLoop 10 11 1 (.bin 7 .mul 7 6))

def root : Cmd := .seq (straight rootInit) (.whileLE 7 8 power)

end XYSort.RAM.Request
end

-- Solutions.LightScale
section
namespace XYSort.RAM.Request
open MS
variable {n : ℕ} {U : Program} {s z : Data}
def denInit : List Prim :=
  [.bin 6 .mul 6 6,.bin 6 .mul 6 6,.bin 6 .div 0 6,.const 4 1,.const 7 4,.const 8 4]

def denBody : List Prim := [.bin 4 .add 4 4,.bin 7 .mul 7 8]

def denCmd : Cmd := .seq (straight denInit) (.whileLE 7 6 (straight denBody))

def logInit : List Prim :=
  [.bin 3 .add 0 0,.bin 6 .sub 3 1,.const 5 0,.const 7 1]

def logBody : List Prim := [.bin 5 .add 5 1,.bin 7 .add 7 7]

def logCmd : Cmd := .seq (straight logInit) (.whileLE 7 6 (straight logBody))

end XYSort.RAM.Request
end

-- Solutions.BlockDrawData
section
namespace XYSort.RAM.BlockDraw
open Finset MS
variable {n M t : ℕ} {F : Family M} {U : Program} {s z y : Data}
def sizes (n : ℕ) := 200*n^5

def out (n : ℕ) := 201*n^5

def lens (n : ℕ) := out n+n^2

def pool (n : ℕ) := out n+2*n^2

def coins (n : ℕ) := n^4+cut n

structure Space (U : Program) (n : ℕ) : Prop where
  req : Request.Space U n
  top : n^2+1 < radix U n
  seed : coins n+n^2 ≤ sizes n
  left : sizes n+2*n^2 ≤ out n
  right : out n+3*n^2 ≤ n^6
  rad : n^6 < radix U n
  log : 10*ell n^2 ≤ n
  large : 256 ≤ n

def Seed (w : Coins U n) (s : Data) := ∀ j, s.mem (coins n+j.val)=(w j).val

def Produced (y : F.Tape n) (z : Data) (i : Fin F.ℓ) :=
  z.mem (out n+i.val)=pool n+off n F i.val ∧
  z.mem (lens n+i.val)=count n F i ∧
  ∀ j, z.mem (pool n+(off n F i.val+j.val))=(y i j).val

end XYSort.RAM.BlockDraw
end

-- Solutions.BatchRank
section
namespace XYSort.RAM.Gap.Batch
open Finset
variable {M n q r : ℕ}
abbrev Event (M : ℕ) := Fin M × Bool × Bool

def side (b c : Bool) : ℕ := (if b then 2 else 0) + (if c then 1 else 0)

def stamp (e : Event M) := 4*e.1.val + side e.2.1 e.2.2

def prefixSet (S : Finset (Event M)) (t : ℕ) := S.filter (fun e => stamp e < t)

def total (S : Finset (Event M)) (t : ℕ) := (prefixSet S t).card

def code (n : ℕ) (b c : Bool) (a x y : ℕ) := ((side b c*n+a)*n+x)*n+y

variable (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n)
def key (e : Event M) :=
  code n e.2.1 e.2.2 (tag e.1).val (pairCoord e.2.1 (P e.1)).val (pairCoord e.2.2 (Q e.1)).val

variable {tag P Q}
def bucket (k : Event M → ℕ) (a : ℕ) := univ.filter fun e => k e = a

def pos (k : Event M → ℕ) (e : Event M) := total (bucket k (k e)) (stamp e)

def hits (k : Event M → ℕ) (r : ℕ) := univ.filter fun e => pos k e + 1 = r

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchData
section
namespace XYSort.RAM.Gap.Batch
open Finset Cross
variable {M n q r t K : ℕ} {z : Data} {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
def num (k : Event M → ℕ) (r t : ℕ) := total (hits k r) t

def Mark (k : Event M → ℕ) (r t : ℕ) (i : Fin M) (d : ℕ) : Prop :=
  (d=0 ∧ ∀ b c, stamp (i,b,c) < t → pos k (i,b,c)+1 < r) ∨
  ∃ b c, d=1+side b c ∧ stamp (i,b,c) < t ∧ r ≤ pos k (i,b,c)+1 ∧
    ∀ x y, stamp (i,x,y)<t → r ≤ pos k (i,x,y)+1 → stamp (i,x,y) ≤ stamp (i,b,c)

variable [NeZero r]
def label (B : Batches tag P Q r K) (j : Fin K) :=
  key tag P Q (B.occ j 0,B.b j,B.c j)

structure Out (z : Data) (B : Batches tag P Q r K) : Prop where
  size : z.reg 35 = K
  work : K*r ≤ 4*M
  keys : ∀ j, z.mem (3*n^4+j.val) = label B j
  times : ∀ j, z.mem (3*n^4+4*n^2+j.val) = (B.endTime j).val
  occs : ∀ j i, z.mem (4*n^4+label B j*n^2+i.val) = (B.occ j i).val
  lookup : ∀ j, z.mem (2*n^4+4*n^3+label B j) = j.val+1

  mark : ∀ i : Fin M, (LightAt tag P Q r i ∧ z.mem (3*n^4+8*n^2+i.val)=0) ∨
    (¬ LightAt tag P Q r i ∧ ∃ j : Fin K, z.mem (3*n^4+8*n^2+i.val)=1+side (B.b j) (B.c j) ∧
    B.endTime j ≤ i ∧ tag i = tag (B.occ j 0) ∧
    pairCoord (B.b j) (P i)=pairCoord (B.b j) (P (B.occ j 0)) ∧
    pairCoord (B.c j) (Q i)=pairCoord (B.c j) (Q (B.occ j 0)))

  number : K=num (key tag P Q) r (4*M)
  orderLog : ∀ j : Fin K,
    let e : Event M := (B.endTime j,B.b j,B.c j)
    let k := key tag P Q
    e ∈ hits k r ∧ num k r (stamp e) = j.val ∧
    ∀ i : Fin r, ∃ f : Event M, f.1 = B.occ j i ∧ k f=k e ∧ pos k f=i.val
  latest : ∀ i : Fin M, Mark (key tag P Q) r (4*M) i (z.mem (3*n^4+8*n^2+i.val))

end XYSort.RAM.Gap.Batch
end

-- Solutions.UnionForest
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N a x y i j k h r : ℕ} {s z : Data}
def addr (a x : ℕ) := a+4*x

def parent (s : Data) (a x : ℕ) := s.mem (addr a x)

def weight (s : Data) (a x : ℕ) := s.mem (addr a x+1)

inductive Walk (s : Data) (a N : ℕ) : ℕ → ℕ → ℕ → Prop where
  | stop {r : ℕ} : r<N → parent s a r=r → Walk s a N r r 0
  | more {x y r h : ℕ} : x<N → parent s a x=y → x≠y → Walk s a N y r h →
      Walk s a N x r (h+1)

variable {V I : Type} [DecidableEq V] [Fintype V] {enc : V ≃ Fin N}
    {f : V → ℕ} {S T : Forest.State V I} {u v : V} {c : I → ℤ}
structure Represents (s : Data) (a : ℕ) (enc : V ≃ Fin N)
    (S : Forest.State V I) (f : V → ℕ) : Prop where
  paths : ∀ x, ∃ h, Walk s a N (enc x).val (f x) h ∧ 2^h ≤ weight s a (f x)
  same : ∀ x y, f x=f y ↔ S.name x=S.name y
  bound : ∀ x, weight s a (f x) ≤ (block S x).card

def Realizes (s : Data) (a : ℕ) (enc : V ≃ Fin N) (S : Forest.State V I) :=
  ∃ f, Represents s a enc S f

end XYSort.RAM.UF
end

-- Solutions.UnionInsert
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a x y n t b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {f : V → ℕ}
def Recorded (s : Data) (a N k : ℕ) := ∃ i < N, parent s a i≠i ∧ s.mem (addr a i+2)=k

end XYSort.RAM.UF
end

-- Solutions.UnionScan
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a n t b m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {l r : ℕ → V} {e : ℕ → I → ℤ}
def AtTime (s : Data) (a : ℕ) (enc : V ≃ Fin N) (l r : ℕ → V) (e : ℕ → I → ℤ) (t : ℕ) :=
  Realizes s a enc (Forest.scan l r e t) ∧
  ∀ i, Recorded s a N i ↔ i<t ∧ taken l r e i

def Pairs (s : Data) (b : ℕ) (enc : V ≃ Fin N) (l r : ℕ → V) (m : ℕ) :=
  ∀ i < m, s.mem (b+2*i)=(enc (l i)).val ∧ s.mem (b+2*i+1)=(enc (r i)).val

end XYSort.RAM.UF
end

-- Solutions.MixedHints
section
namespace XYSort.RAM.Gap.Propose
open Cross Signed MS
variable {M n K : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n}
def Hints (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) : Prop :=
  ∀ i : Fin M, (LightAt tag P Q (lightR n) i ∧ s.mem (3*n^4+8*n^2+i.val)=0) ∨
    (¬ LightAt tag P Q (lightR n) i ∧
      s.mem (3*n^4+8*n^2+i.val)=1+Batch.side (D.b i) (D.c i))

def FireBits (s : Data) (P Q : Fin M → IndexPair n) (X : RoundTape n) : Prop :=
  (∀ i, s.mem (n^3+2*n^2+(i : Fin M).val) ≠ 0 ↔ ∃ t, fires P X t i) ∧
  ∀ i, s.mem (n^3+3*n^2+(i : Fin M).val) ≠ 0 ↔ ∃ t, fires Q X t i

/-- The key lookup at each heavy row is the actual variable used by
its label. The no-batch case needs no auxiliary variables or gaps. -/
def Chosen [NeZero (lightR n)] (B : Batches tag P Q (lightR n) K) (D : HeavyData n M K) :=
  (K=0 → D.U=∅ ∧ D.G=∅) ∧
  ∀ [NeZero K], D.U=B.fresh ∧ D.G=B.retainedGaps ∧
    ∃ pick : Fin M → Fin K, D.e=B.expr ∘ pick ∧ D.b=B.b ∘ pick ∧ D.c=B.c ∘ pick ∧
      D.w=B.shared ∧ ∀ i, ¬ LightAt tag P Q (lightR n) i → B.endTime (pick i) ≤ i ∧
        Batch.label B (pick i)=Batch.key tag P Q (i,D.b i,D.c i)

/-- Positive X and Y vertices, followed by the two negative copies. -/
def index (v : Vertex n) : Fin (4*n) :=
  ⟨((if v.2.1 then n else 0) + v.2.2.val) + (if v.1 then 2*n else 0),
    by have := v.2.2.isLt;split_ifs <;> omega⟩

theorem index_injective : Function.Injective (index (n:=n)) := by
  rintro ⟨_|_,_|_,x⟩ ⟨_|_,_|_,y⟩ h <;> have k := congrArg Fin.val h <;>
    simp [index] at k ⊢ <;> omega

noncomputable def enc (n : ℕ) : Vertex n ≃ Fin (4*n) :=
  Equiv.ofBijective index
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨index_injective,
      by simp [Vertex,Signed.Input,Fintype.card_prod];omega⟩)

end XYSort.RAM.Gap.Propose
end

-- Solutions.BatchCode
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n m q j : ℕ} {s y z : Data} {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
def keyOps (b c : Bool) : List Prim :=
  [.const 2 (side b c),.bin 3 .add 1 2,
   .bin 4 (if b then .div else .rem) 16 0,.bin 5 (if c then .div else .rem) 17 0,
   .bin 2 .mul 2 0,.bin 2 .add 2 18,.bin 2 .mul 2 0,.bin 2 .add 2 4,
   .bin 2 .mul 2 0,.bin 2 .add 2 5]

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchFeed
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
def setupOps : List Prim :=
  [.const 20 1,.const 35 0,.const 2 2,.const 3 3,.const 4 4,.const 5 8,.const 6 21,
   .bin 29 .mul 0 0,.bin 21 .mul 29 0,.bin 7 .mul 21 0,
   .bin 22 .mul 6 29,.bin 22 .add 1 22,.bin 23 .mul 2 29,.bin 23 .add 1 23,
   .bin 24 .mul 4 29,.bin 24 .add 1 24,
   .bin 25 .mul 2 7,.bin 26 .mul 3 7,.bin 28 .mul 4 7,
   .bin 27 .mul 4 29,.bin 27 .add 26 27,.bin 30 .mul 4 21,.bin 30 .add 25 30,
   .bin 31 .mul 5 29,.bin 31 .add 26 31]

def loadOps : List Prim :=
  [.bin 19 .sub 20 1,.bin 2 .add 21 19,.load 2 2,.bin 3 .add 23 2,.load 3 3,
   .bin 18 .add 22 2,.load 18 18,.bin 18 .sub 18 1,
   .bin 16 .add 24 3,.load 16 16,.bin 17 .add 24 2,.load 17 17]

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchScan
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
instance lightR_ne (n : ℕ) : NeZero (lightR n) := ⟨(Nat.succ_pos _).ne'⟩

end XYSort.RAM.Gap.Batch
end

-- Solutions.AuxData
section
namespace XYSort.RAM.Gap.Aux
open Cross MS Signed Auxiliary Finset
open scoped Classical
variable {n r M K : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
def raw (n : ℕ) := 14*n^5

def filtered (n : ℕ) := 15*n^5

def marks (n : ℕ) := 16*n^5

def sourcesBase (n : ℕ) := 17*n^5

def forest (n : ℕ) := 18*n^5

def srcIdx (x : Source n K) : ℕ :=
  Sum.elim (fun i : Signed.Input n => (if i.1 then n else 0)+i.2.val)
    (fun k : Fin K => 2*n+k.val) x

structure SourceMap (z : Data) (D : HeavyData n M K) (T : RoundTape n)
    (σ : Fin (sources D T).card ≃ ↥(sources D T)) : Prop where
  size : z.mem (sourcesBase n+2*n+K)=(sources D T).card
  index : ∀ x : Source n K, z.mem (sourcesBase n+srcIdx x) =
    if h : x ∈ sources D T then (σ.symm ⟨x,h⟩).val+1 else 0

variable [NeZero r]
abbrev Edges (n r : ℕ) := ℕ → Fin r → Vertex n × Vertex n

def rawL (E : Edges n r) (k : ℕ) := (E (k/r) (Auxiliary.index r k)).1

def rawR (E : Edges n r) (k : ℕ) := (E (k/r) (Auxiliary.index r k)).2

def Raw (z : Data) (E : Edges n r) (K : ℕ) :=
  UF.Pairs z (raw n) (Propose.enc n) (rawL E) (rawR E) (r*K)

noncomputable def witness (E : Edges n r) (t : ℕ) : ℕ :=
  if h : FreshBatch (relation E t) (E t) then 0 else (Auxiliary.first E h).val+1

end XYSort.RAM.Gap.Aux
end

-- Solutions.FastTransform
section
namespace XYSort.Fast
open Finset
variable {R d : ℕ} {α : Type} [CommSemiring α]
abbrev Vec (R d : ℕ) := Fin d → Fin R

abbrev Mat (R : ℕ) (α : Type) := Fin R → Fin R → α

end XYSort.Fast
end

-- Solutions.FastConvolution
section
namespace XYSort.Fast
open Finset Matrix
variable {K d : ℕ}
def points (K : ℕ) (t : Fin (2*K)) : ℤ := t.val

def vand (K : ℕ) := Matrix.vandermonde (points K)

def scale (K : ℕ) := (vand K).det.natAbs

def forward (K : ℕ) : Mat (2*K) ℤ := fun t i => vand K t i

noncomputable def back (K : ℕ) : Mat (2*K) ℤ :=
  fun j t => (vand K).det.sign * (vand K).adjugate j t

end XYSort.Fast
end

-- Solutions.DivBorrow
section
namespace XYSort.RAM.DV
open MS
def Bits (s : Data) (p a x : ℕ) : Prop := ∀ i<p, s.mem (a+i)=x/2^i%2

end XYSort.RAM.DV
end

-- Solutions.DivSubtract
section
namespace XYSort.RAM.DV
open MS
def subInit : List Prim := [.const 2 0,.bin 3 .sub 35 1,.const 4 2]

def subOps : List Prim :=
  [.bin 5 .add 39 2,.load 5 5,.bin 6 .add 45 2,.load 6 6,
   .bin 5 .add 5 4,.bin 6 .add 6 37,.bin 5 .sub 5 6,.bin 6 .rem 5 4,
   .bin 5 .div 5 4,.bin 37 .sub 1 5,.bin 5 .add 46 2,.store 5 6]

def subtract : Cmd := .seq (straight subInit) (rangeLoop 2 3 1 (straight subOps))

end XYSort.RAM.DV
end

-- Solutions.FastPlate
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n R d a c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def dotCode : List Prim := [
  .bin 11 .mul 8 27, .bin 12 .add 5 11, .load 13 12,
  .bin 14 .add 6 8, .load 15 14, .bin 16 .mul 15 13, .bin 7 .add 7 16]

def dotCmd := rangeLoop 8 10 1 (straight dotCode)

end XYSort.RAM.FM
end

-- Solutions.FastCell
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n R d a c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def prepareDot : List Prim := [
  .bin 3 .div 2 27,.bin 3 .rem 3 25,.bin 4 .mul 3 27,.bin 5 .sub 2 4,
  .bin 5 .add 22 5,.bin 6 .mul 3 25,.bin 6 .add 26 6,.const 7 0,.const 8 0,
  .bin 10 .sub 25 1]

def cell := Cmd.seq (straight prepareDot) dotCmd

end XYSort.RAM.FM
end

-- Solutions.FastLayer
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def send (dst : ℕ) : List Prim := [.bin 17 .add dst 2,.store 17 7]

def pass (dst : ℕ) (f : Cmd) := descend 24 (.seq f (straight (send dst)))

def copy : List Prim := [.bin 3 .add 23 2,.load 7 3]

def layer := Cmd.seq (pass 23 cell) (pass 22 (straight copy))

end XYSort.RAM.FM
end

-- Solutions.FastTensor
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def initTensor : List Prim := [.const 27 1,.const 28 0,.bin 29 .sub 29 1]

def tensorBody := Cmd.seq layer (.bin 27 .mul 27 25)

def tensorCmd := Cmd.seq (straight initTensor) (rangeLoop 28 29 1 tensorBody)

end XYSort.RAM.FM
end

-- Solutions.FastPoint
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count
def point : List Prim :=
  [.bin 3 .add 22 2, .bin 4 .add 23 2, .load 5 3, .load 6 4, .bin 5 .mul 5 6, .store 3 5]

def pointwise := descend 24 (straight point)

end XYSort.RAM.FM
end

-- Solutions.FastDispatch
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def dispatchCode (src mat : ℕ) : List Prim :=
  [.bin 22 .add src 9,.bin 23 .add 32 9,.bin 24 .add 33 9,
    .bin 25 .add 34 9,.bin 26 .add mat 9,.bin 29 .add 35 9]

def dispatch (src mat : ℕ) := Cmd.seq (straight (dispatchCode src mat)) tensorCmd

def pointCode : List Prim := [.bin 22 .add 30 9,.bin 23 .add 31 9,.bin 24 .add 33 9]

def runPoint := Cmd.seq (straight pointCode) pointwise

end XYSort.RAM.FM
end

-- Solutions.FastKernel
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a u v w : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def kernel := Cmd.seq (dispatch 30 36)
  (.seq (dispatch 31 37) (.seq runPoint (dispatch 30 38)))

end XYSort.RAM.FM
end

-- Solutions.FastInstall
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R a : ℕ}
def installOps (k : ℕ) (x : ℤ) : List Prim :=
  [.const 2 x.toNat,.const 3 (-x).toNat,.bin 2 .sub 2 3,
   .const 3 k,.bin 3 .add 22 3,.store 3 2]

def installList (M : Mat R ℤ) : List (Fin R × Fin R) → Cmd
  | [] => .skip
  | (i,j)::is => .seq (installList M is) (straight (installOps (i.val*R+j.val) (M i j)))

noncomputable def install (M : Mat R ℤ) := installList M Finset.univ.toList

end XYSort.RAM.FM
end

-- Solutions.FastExponent
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
def expInit : List Prim := [.const 2 0,.const 3 1,.const 4 1,.const 5 1,.const 6 1]

def expOps : List Prim :=
  [.bin 7 .div 20 6, .bin 7 .rem 7 25, .bin 8 .mul 7 5, .bin 2 .add 2 8,
   .bin 5 .mul 5 26, .bin 6 .mul 6 25]

def expFlag : Cmd := .ifLE 26 7 (.const 3 0) .skip

def expStep : Cmd := .seq (straight expOps) expFlag

def exponentCmd : Cmd := .seq (straight expInit) (rangeLoop 4 27 1 expStep)

end XYSort.RAM.FM
end

-- Solutions.FastPad
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
def padInit : List Prim := [.const 20 0, .bin 21 .sub 24 1]

def padLoad : List Prim := [.bin 2 .add 22 2, .load 2 2]

def padRead : Cmd := .ifLE 3 9 (.const 2 0) (straight padLoad)

def padWrite : List Prim := [.bin 4 .add 23 20,.store 4 2]

def padStep : Cmd := .seq (.seq exponentCmd padRead) (straight padWrite)

def padCmd : Cmd := .seq (straight padInit) (rangeLoop 20 21 1 padStep)

end XYSort.RAM.FM
end

-- Solutions.FastScatter
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
def addHere : List Prim :=
  [.bin 3 .add 22 20,.load 3 3,.bin 3 .div 3 28,.bin 4 .add 23 2,
   .load 5 4,.bin 5 .add 5 3,.store 4 5]

def scatterOne := Cmd.ifLE 29 2 .skip (straight addHere)

def initScatter : List Prim :=
  [.bin 20 .add 9 9,.bin 21 .sub 24 1]

def scatterBody := Cmd.seq exponentCmd scatterOne

def scatter := Cmd.seq (straight initScatter) (rangeLoop 20 21 1 scatterBody)

end XYSort.RAM.FM
end

-- Solutions.FastCarry
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count Finset
def emptyOut := descend 29 (straight [.bin 3 .add 23 2,.store 3 9])

def startCarry : List Prim :=
  [.bin 2 .add 23 9,.bin 3 .add 23 29,.bin 3 .sub 3 1,.bin 4 .add 9 9,.bin 7 .add 1 1]

def carryOne : List Prim :=
  [.load 5 2,.bin 5 .add 4 5,.bin 6 .rem 5 7,.store 2 6,.bin 4 .div 5 7]

def carry := Cmd.seq (straight startCarry) (rangeLoop 2 3 1 (straight carryOne))

end XYSort.RAM.FM
end

-- Solutions.FastRepack
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
def repack := Cmd.seq emptyOut (.seq scatter carry)

end XYSort.RAM.FM
end

-- Solutions.FastPrepare
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def padArgs (src dst : ℕ) : List Prim :=
  [.bin 22 .add src 9,.bin 23 .add dst 9,.bin 24 .add 33 9,
   .bin 25 .add 34 9,.bin 26 .add 47 9,.bin 27 .add 35 9]

def repackArgs : List Prim :=
  [.bin 22 .add 30 9,.bin 23 .add 46 9,.bin 24 .add 33 9,
   .bin 25 .add 34 9,.bin 26 .add 47 9,.bin 27 .add 35 9,
   .bin 28 .add 43 9,.bin 29 .add 44 9]

def runPad (src dst : ℕ) := Cmd.seq (straight (padArgs src dst)) padCmd

def runRepack := Cmd.seq (straight repackArgs) repack

end XYSort.RAM.FM
end

-- Solutions.FastPair
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R K d a u x y b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
noncomputable def put (src : ℕ) (M : Mat R ℤ) :=
  Cmd.seq (.bin 22 .add src 9) (install M)

noncomputable def tables (K : ℕ) := Cmd.seq (put 36 (forward K)) (put 38 (back K))

def pads := Cmd.seq (runPad 39 30) (runPad 45 31)

end XYSort.RAM.FM
end

-- Solutions.FastBody
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
def body := Cmd.seq pads (.seq kernel runRepack)

end XYSort.RAM.FM
end

-- Solutions.FastInitialize
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
def initPowers (K : ℕ) : List Prim :=
  [.const 2 1,.const 3 (scale K),.const 4 1,.const 33 1,.const 34 (2*K),
   .const 43 1,.const 47 K]

def powerStep : List Prim := [.bin 4 .mul 4 47,.bin 33 .mul 33 34,.bin 43 .mul 43 3]

def initOffsets : List Prim :=
  [.bin 31 .add 30 33,.bin 32 .add 31 33,.bin 37 .add 36 9,
   .bin 38 .mul 34 34,.bin 38 .add 36 38,.bin 44 .add 4 4]

def initParams (K : ℕ) : Cmd := .seq (straight (initPowers K))
  (.seq (rangeLoop 2 35 1 (straight powerStep)) (straight initOffsets))

end XYSort.RAM.FM
end

-- Solutions.FastProduct
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
noncomputable def multiply (K : ℕ) :=
  Cmd.seq (initParams K) (.seq (tables K) body)

end XYSort.RAM.FM
end

-- Solutions.DivLayout
section
namespace XYSort.RAM.DV
open MS XYSort.Fast
structure Layout where
  K : ℕ
  d : ℕ
  a : ℕ
  m : ℕ
  b : ℕ
  c : ℕ
  e : ℕ

inductive Slot where
  | x | y | q | rem | zeros | lo | hi | tmp | reci | test

def Slot.reg : Slot → ℕ
  | .x => 52 | .y => 53 | .q => 54 | .rem => 55 | .zeros => 56
  | .lo => 57 | .hi => 58 | .tmp => 59 | .reci => 60 | .test => 61

end XYSort.RAM.DV
end

-- Solutions.DivCalls
section
namespace XYSort.RAM.DV
open MS
def mulArgs (i j o : Slot) : List Prim :=
  [.bin 30 .add 48 9,.bin 35 .add 50 9,.bin 36 .add 49 9,.bin 39 .add i.reg 9,
   .bin 45 .add j.reg 9,.bin 46 .add o.reg 9]

def subArgs (i j o : Slot) (c : ℕ) : List Prim :=
  [.bin 35 .add 51 9,.const 37 c,.bin 39 .add i.reg 9,.bin 45 .add j.reg 9,.bin 46 .add o.reg 9]

noncomputable def prod (K : ℕ) (i j o : Slot) := Cmd.seq (straight (mulArgs i j o)) (FM.multiply K)

def minus (i j o : Slot) (c : ℕ) := Cmd.seq (straight (subArgs i j o c)) subtract

end XYSort.RAM.DV
end

-- Solutions.DivIter
section
namespace XYSort.RAM.DV
open MS XYSort.DivNewton
noncomputable def update (K : ℕ) :=
  Cmd.seq (prod K .y .reci .lo) (.seq (minus .zeros .lo .lo 0) (prod K .reci .lo .tmp))

variable {L : Layout} {n y u : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
noncomputable def iterateCmd (K : ℕ) := rangeLoop 62 63 1 (update K)

end XYSort.RAM.DV
end

-- Solutions.DivCorrect
section
namespace XYSort.RAM.DV
open MS XYSort.DivNewton
def correction := Cmd.ifLE 37 9
  (.seq (minus .test .zeros .rem 0)
    (.seq (minus .zeros .hi .test 1) (minus .zeros .test .q 0)))
  (minus .hi .zeros .q 0)

variable {L : Layout} {n x y q u : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
noncomputable def finish (K : ℕ) :=
  Cmd.seq (prod K .x .reci .lo) (.seq (prod K .hi .y .tmp)
    (.seq (minus .x .tmp .rem 0) (.seq (minus .rem .y .test 0) correction)))

end XYSort.RAM.DV
end

-- Solutions.DivInit
section
namespace XYSort.RAM.DV
open MS
def initOps (K : ℕ) : List Prim :=
  [.bin 55 .add 54 51,.bin 56 .add 55 51,.bin 57 .add 56 51,
   .bin 58 .add 57 51,.bin 59 .add 58 51,.bin 60 .add 59 51,.bin 61 .add 60 51,
   .bin 58 .sub 58 1,.bin 60 .sub 60 1,
   .const 62 1,.const 63 K,.bin 63 .mul 63 50,.bin 63 .add 63 1,.bin 63 .add 63 1]

end XYSort.RAM.DV
end

-- Solutions.DivScan
section
namespace XYSort.RAM.DV
open MS
def scanInit : List Prim := [.const 2 0,.bin 3 .sub 51 1]

def scanOps : List Prim :=
  [.bin 5 .add 56 2,.store 5 9,.bin 5 .add 60 2,.store 5 9,
   .bin 5 .add 53 2,.load 5 5]

def scanTest : Cmd := .ifLE 1 5 (.bin 4 .add 2 9) .skip

def scanCmd := Cmd.seq (straight scanInit)
  (rangeLoop 2 3 1 (.seq (straight scanOps) scanTest))

end XYSort.RAM.DV
end

-- Solutions.DivSeed
section
namespace XYSort.RAM.DV
open MS
def writeOne : List Prim :=
  [.bin 5 .sub 3 4,.bin 5 .sub 5 1,.bin 5 .add 60 5,.store 5 1]

def seed := Cmd.seq scanCmd (straight writeOne)

end XYSort.RAM.DV
end

-- Solutions.DivMachine
section
namespace XYSort.RAM.DV
open MS
noncomputable def divide (K : ℕ) := Cmd.seq (straight (initOps K))
  (.seq seed (.seq (iterateCmd K) (finish K)))

def divCost (K d : ℕ) := (100*K*K+1300)*(20+3*K)*(d+1)^2*(2*K)^d

end XYSort.RAM.DV
end

-- Solutions.DivNumerator
section
namespace XYSort.RAM.DV
open MS
def wipeOps (r : ℕ) : List Prim := [.bin 23 .add r 9,.bin 29 .add 51 9]

def wipe (r : ℕ) := Cmd.seq (straight (wipeOps r)) FM.emptyOut

def powerOps : List Prim := [.bin 2 .add 64 64,.bin 2 .add 2 1,.bin 2 .add 52 2,.store 2 1]

def numerator := Cmd.seq (wipe 52) (straight powerOps)

end XYSort.RAM.DV
end

-- Solutions.DivAdjust
section
namespace XYSort.RAM.DV
open MS
def highZero : List Prim := [.bin 2 .add 54 51,.store 2 9]

def adjust := Cmd.seq (wipe 56)
  (.seq (minus .zeros .q .q 1) (.seq (minus .zeros .q .q 0) (straight highZero)))

end XYSort.RAM.DV
end

-- Solutions.DivLeaf
section
namespace XYSort.RAM.DV
open MS
noncomputable def leaf (K : ℕ) := Cmd.seq numerator (.seq (divide K) adjust)

end XYSort.RAM.DV
end

-- Solutions.FastFormula
section
namespace XYSort.Fast
open Finset
structure Scheme where
  n : ℕ
  R : ℕ
  D : ℕ
  U : Mat R ℤ
  V : Mat R ℤ
  W : Mat R ℤ
  hn : 2 ≤ n
  width : n*n ≤ R
  rate : R^5 < n^12
  hd : 0 < D
  inactive : ∀ a : Fin R, (¬∃ p : Fin n × Fin n, Fin.castLE width (finProdFinEquiv p)=a) →
    ∀ t, W a t=0
  law : ∀ (i j : Fin n) (a b : Fin R),
    let slot := fun p : Fin n × Fin n => Fin.castLE width (finProdFinEquiv p)
    ∑ t, W (slot (i,j)) t * U t a * V t b =
      ∑ k, if a=slot (i,k) ∧ b=slot (k,j) then (D:ℤ) else 0

namespace Scheme
end Scheme
end XYSort.Fast
end

-- Solutions.FastGather
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
def addHere : List Prim :=
  [.bin 3 .add 22 20,.load 3 3,.bin 3 .div 3 28,.bin 4 .add 23 2,
   .load 5 4,.bin 5 .add 5 3,.store 4 5]

def scatterOne := Cmd.ifLE 29 2 .skip (straight addHere)

def initScatter : List Prim :=
  [.bin 20 .add 9 9,.bin 21 .sub 24 1]

def scatterBody := Cmd.seq exponentCmd scatterOne

def scatter := Cmd.seq (straight initScatter) (rangeLoop 20 21 1 scatterBody)

end XYSort.RAM.FM.Multi
end

-- Solutions.FastDecode
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
def repack := Cmd.seq emptyOut (.seq scatter carry)

end XYSort.RAM.FM.Multi
end

-- Solutions.FastScan
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
def startScan (r : ℕ) : List Prim := [.bin 49 .sub r 1,.const 48 0]

def scan (r : ℕ) (cmd : Cmd) := Cmd.seq (straight (startScan r)) (rangeLoop 48 49 1 cmd)

end XYSort.RAM.FM.Multi
end

-- Solutions.FastStride
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS Count
def stepCopy : List Prim := [
  .bin 3 .mul 2 25,.bin 3 .add 22 3,.load 4 3,
  .bin 5 .mul 2 26,.bin 5 .add 23 5,.store 5 4]

def stride := descend 24 (straight stepCopy)

end XYSort.RAM.FM.Multi
end

-- Solutions.FastLayout
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
structure Layout where
  S : Scheme
  K : ℕ
  d : ℕ
  e : ℕ
  a : ℕ
  b : ℕ
  o : ℕ
  U : ℕ
  V : ℕ
  W : ℕ
  F : ℕ
  G : ℕ
  u : ℕ
  v : ℕ
  p : ℕ

namespace Layout
end Layout
end XYSort.RAM.FM.Multi
end

-- Solutions.FastBitTensor
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def bitArgs (src : ℕ) : List Prim := [.bin 22 .add 69 9,.bin 23 .add 70 9,
  .bin 24 .add 51 9,.bin 25 .add 55 9,.bin 26 .add src 9,.bin 29 .add 53 9]

def bitTensor (src : ℕ) := Cmd.seq (straight (bitArgs src)) tensorCmd

end XYSort.RAM.FM.Multi
end

-- Solutions.FastExchange
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def putArgs (side : Bool) : List Prim := [
  .bin 22 .add 69 9,.bin 23 .add 68 (if side then 50 else 9),.bin 23 .add 23 48,
  .bin 24 .add 51 9,.bin 25 .add 1 9,.bin 26 .add 71 9]

def putRow (side : Bool) := Cmd.seq (straight (putArgs side)) stride

def getArgs : List Prim := [
  .bin 22 .add 68 48,.bin 23 .add 69 9,.bin 24 .add 51 9,.bin 25 .add 71 9,.bin 26 .add 1 9]

def getRow := Cmd.seq (straight getArgs) stride

end XYSort.RAM.FM.Multi
end

-- Solutions.FastLoad
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def loadArgs (side : Bool) : List Prim := [
  .bin 22 .mul 48 57,.bin 22 .add (if side then 66 else 65) 22,.bin 23 .add 69 9,
  .bin 24 .add 51 9,.bin 25 .add 55 9,.bin 26 .add 56 9,.bin 27 .add 53 9]

def loadRow (side : Bool) := Cmd.seq (straight (loadArgs side)) padCmd

end XYSort.RAM.FM.Multi
end

-- Solutions.FastAdvance
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def fillRow (side : Bool) := Cmd.seq (loadRow side) (.seq (bitTensor 63) (putRow side))

def advance (side : Bool) := scan 50 (fillRow side)

end XYSort.RAM.FM.Multi
end

-- Solutions.FastEmit
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def emitArgs : List Prim := [
  .bin 22 .add 69 9,.bin 23 .mul 48 58,.bin 23 .add 67 23,
  .bin 24 .add 51 9,.bin 25 .add 55 9,.bin 26 .add 56 9,.bin 27 .add 53 9,
  .bin 28 .add 59 9,.bin 29 .add 58 9]

def emitRow := Cmd.seq (straight emitArgs) repack

end XYSort.RAM.FM.Multi
end

-- Solutions.FastReturn
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def returnRow := Cmd.seq getRow (.seq (bitTensor 64) emitRow)

def finish := scan 50 returnRow

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMiddle
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def middleArgs : List Prim := [
  .bin 30 .mul 48 71,.bin 30 .add 68 30,.bin 31 .add 30 50,.bin 32 .add 31 50,
  .bin 33 .add 50 9,.bin 34 .add 54 9,.bin 35 .add 52 9,
  .bin 36 .add 60 9,.bin 37 .add 61 9,.bin 38 .add 62 9]

def middleStep := Cmd.seq (straight middleArgs) kernel

def middle := scan 51 middleStep

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatrix
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def matrix := Cmd.seq (advance false) (.seq (advance true) (.seq middle finish))

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatSpec
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
def workspace (S : Scheme) (K d e : ℕ) :=
  3*(S.R*S.R)+2*((2*K)*(2*K))+2*(2*K)^e+(2*K)^e*(3*S.R^d)

def charge (S : Scheme) (K d e : ℕ) :=
  (100*(S.R*S.R+(2*K)*(2*K))+2000)*(d+e+1)*S.R^d*(2*K)^e

end XYSort.RAM.FM.Multi
end

-- Solutions.SignedBits
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {p t a c : ℕ} {s z : Data} {x y : ℤ}
def res (p : ℕ) (x : ℤ) : ℕ := (x % (2:ℤ)^p).toNat

def Code (s : Data) (p a : ℕ) (x : ℤ) := Bits s p a (res p x)

end XYSort.RAM.FP
end

-- Solutions.UnionPaths
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {l r : ℕ → V} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V}
def roots (S : Forest.State V I) := Finset.univ.filter fun x => S.name x = x

def signed (b : ℕ) (x : ℤ) := if b=1 then x else -x

def ticket (s : Data) (h j : ℕ) := s.mem (addr h j+2)

structure Instruction (s : Data) (h : ℕ) (enc : V ≃ Fin N)
    (S : Forest.State V I) (e : ℕ → I → ℤ) (m j : ℕ) (x y : V) (b : ℕ) : Prop where
  child : s.mem (addr h j) = (enc x).val
  par : s.mem (addr h j+1) = (enc y).val
  flag : s.mem (addr h j+3) = b
  bit : b≤1
  bound : ticket s h j < m
  equation : ∀ i, S.pot x i - S.pot y i = signed b (e (ticket s h j) i)

inductive Built (s : Data) (h : ℕ) (enc : V ≃ Fin N)
    (S : Forest.State V I) (e : ℕ → I → ℤ) (m : ℕ) : ℕ → Finset V → Prop
| start : Built s h enc S e m 0 (roots S)
| add {k U x y b} : Built s h enc S e m k U → x ∉ U → y ∈ U →
    Instruction s h enc S e m k x y b → Built s h enc S e m (k+1) (insert x U)

end XYSort.RAM.UF
end

-- Solutions.UnionReverse
section
namespace XYSort.RAM.UF
open MS Forest Finset FP
variable {N h k m d n : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {b : ℕ} {p : V → ℤ}
def fetchRev : List Prim :=
  [.bin 22 .sub 22 1, .const 2 4, .bin 2 .mul 2 22, .bin 2 .add 20 2,
   .load 3 2, .bin 2 .add 2 1,.load 4 2, .bin 2 .add 2 1, .bin 2 .add 2 1, .load 5 2]

end XYSort.RAM.UF
end

-- Solutions.UnionTransform
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N d i n : ℕ} {s z : Data} {f : ℕ → ℕ → ℕ} {cmd : Cmd}
def prepMark : List Prim := [.bin 2 .sub 18 1,.bin 3 .add 21 2,.load 4 3]

def transform (cmd : Cmd) : Cmd :=
  .seq (.const 18 1) (rangeLoop 18 26 1 (.seq (straight prepMark) (.seq cmd (.store 3 4))))

def ones : Cmd := .bin 4 .add 2 9

def renameMark : Cmd := .ifLE 4 5 (.ifLE 5 4 (.bin 4 .add 6 9) (.bin 4 .add 4 9)) (.bin 4 .add 4 9)

def keepRoot : Cmd := .ifLE 4 2 (.ifLE 2 4 (.const 4 1) (.const 4 0)) (.const 4 0)

end XYSort.RAM.UF
end

-- Solutions.UnionNames
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N d i n b q k m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {l r : ℕ → V}
def readName : List Prim :=
  [.bin 7 .sub 27 1,.bin 2 .add 7 7,.bin 2 .add 24 2,.load 3 2,
   .bin 2 .add 2 1,.load 4 2,.bin 3 .add 21 3,.bin 4 .add 21 4,.load 5 3,.load 6 4]

def recordName : List Prim := [.bin 8 .add 23 28,.store 8 7,.bin 28 .add 28 1]

def acceptName : Cmd := .seq (transform renameMark) (straight recordName)

def tryName : Cmd := .seq (straight readName)
  (.ifLE 5 6 (.ifLE 6 5 .skip acceptName) acceptName)

end XYSort.RAM.UF
end

-- Solutions.UnionReplay
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N d i n b q k m h : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {l r : ℕ → V}
def replay : Cmd := .seq (transform ones)
  (.seq (.const 28 0) (.seq (.const 27 1) (rangeLoop 27 25 1 tryName)))

end XYSort.RAM.UF
end

-- Solutions.UnionOrder
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N i n b k m h t : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {l r : ℕ → V} {U : Finset V}
def readKept : List Prim :=
  [.bin 2 .sub 18 1,.bin 2 .add 23 2,.load 7 2,
   .bin 2 .add 7 7,.bin 2 .add 24 2,.load 3 2,
   .bin 2 .add 2 1,.load 4 2,.bin 5 .add 21 3,.bin 6 .add 21 4,.load 5 5,.load 6 6]

def writeOp (x y b : ℕ) : List Prim :=
  [.const 8 4,.bin 8 .mul 8 22,.bin 8 .add 20 8,
   .store 8 x,.bin 8 .add 8 1,.store 8 y,.bin 8 .add 8 1,.store 8 7,.bin 8 .add 8 1,
   .store 8 b,.bin 8 .add 21 x,.store 8 1,.bin 22 .add 22 1]

def discover : Cmd := .ifLE 1 5 (.ifLE 1 6 .skip (straight (writeOp 4 3 9)))
  (.ifLE 1 6 (straight (writeOp 3 4 1)) .skip)

def advance : Cmd := .seq (straight readKept) discover

end XYSort.RAM.UF
end

-- Solutions.UnionSweep
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N i n b k m h t : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {l r : ℕ → V} {U : Finset V}
def sweep : Cmd := .seq (.const 18 1) (rangeLoop 18 28 1 advance)

def traverse : Cmd := .seq (.const 27 1) (rangeLoop 27 26 1 sweep)

end XYSort.RAM.UF
end

-- Solutions.UnionBuild
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N n b m h : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {l r : ℕ → V}
def buildSetup : List Prim :=
  [.bin 21 .add 26 26,.bin 21 .add 21 21,.bin 21 .add 20 21,.bin 23 .add 21 26]

def compilePaths : Cmd := .seq (straight buildSetup)
  (.seq replay (.seq (transform keepRoot) (.seq (.const 22 0) traverse)))

end XYSort.RAM.UF
end

-- Solutions.UnionForward
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m d n a p b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {j : ℕ}
def fetchForward : List Prim :=
  [.bin 8 .sub 18 1, .const 2 4, .bin 2 .mul 2 8, .bin 2 .add 20 2,
   .load 3 2, .bin 2 .add 2 1,.load 4 2, .bin 2 .add 2 1, .bin 2 .add 2 1, .load 5 2]

def inputsForward : List Prim :=
  [.bin 3 .add 21 3,.bin 4 .add 21 4,.load 6 4,.bin 8 .add 23 8,.load 7 8]

def combineForward : Cmd := .ifLE 1 5 (.bin 6 .add 6 7)
  (.seq (.bin 6 .add 6 24) (.bin 6 .sub 6 7))

def stepForward : Cmd := .seq (straight fetchForward) (.seq (straight inputsForward)
  (.seq combineForward (.seq (.bin 6 .rem 6 24) (.store 3 6))))

def evalPath : Cmd := .seq (.const 18 1) (rangeLoop 18 22 1 stepForward)

end XYSort.RAM.UF
end

-- Solutions.MixedPair
section
namespace XYSort.RAM.Gap.Propose
open Signed Cross MS
variable {n M K : ℕ} {s z : Data} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {D : HeavyData n M K} {T : RoundTape n}
def Ready (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) :=
  Links s tag P Q ∧ Hints s tag P Q D ∧ FireBits s P Q T

end XYSort.RAM.Gap.Propose
end

-- Solutions.UnionSignals
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
def project (σ : Fin q ≃ ↥(sources D T)) (row : MixedCoord n M K → ℤ) (j : Fin q) :=
  row (.inl (σ j).val)

noncomputable def bank (q : ℕ) (A : Vertex n → Fin q → ℤ) (i : ℕ) (j : Fin q) : ℤ :=
  if i≤q then (if j.val+1=i then 1 else 0)
  else if h : i-(q+1)<4*n then A ((Propose.enc n).symm ⟨_,h⟩) j else 0

def Packet (n : ℕ) (R : ℕ → Fin q → ℤ) (row : Fin q → ℤ) (a b u v : ℕ) :=
  a≤q+4*n ∧ b≤q+4*n ∧ u≤1 ∧ v≤1 ∧ ∀ j, row j=signed u (R a j)+signed v (R b j)

section Aux
end Aux
end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLightMap
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
def lightOps (r : ℕ) : List Prim :=
  [.bin 2 .div r 0,.bin 3 .rem r 0,.bin 3 .add 0 3,
   .bin 2 .add 32 2,.bin 3 .add 32 3,.load 11 2,.load 12 3,
   .bin 13 .add 47 9,.bin 14 .add 47 9]

def lightMap := Cmd.ifLE 1 47 (straight (lightOps 17)) (straight (lightOps 16))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionHeavyMap
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
def keyChoice : Cmd := .ifLE 8 39
  (.ifLE 8 1 (straight (Batch.keyOps false false)) (straight (Batch.keyOps false true)))
  (.ifLE 8 46 (straight (Batch.keyOps true false)) (straight (Batch.keyOps true true)))

def loadKey : List Prim := [.bin 2 .add 30 2,.load 2 2,.bin 2 .sub 2 1,
  .bin 3 .add 33 2,.load 3 3]

def newKey : List Prim := [.bin 2 .add 38 2,.bin 2 .add 32 2,.load 11 2,
  .const 12 0,.bin 13 .sub 1 47,.const 14 0]

def pathKey : List Prim :=
  [.bin 3 .sub 3 1,.bin 2 .mul 36 2,.bin 2 .add 2 3,
   .bin 2 .add 2 2,.bin 2 .add 34 2,.load 11 2,.bin 2 .add 2 1,.load 12 2,
   .bin 11 .add 37 11,.bin 12 .add 37 12,.bin 13 .add 47 9,.bin 14 .sub 1 47]

def routeKey := Cmd.seq (straight loadKey) (.ifLE 3 9 (straight newKey) (straight pathKey))

def heavyMap := Cmd.seq keyChoice routeKey

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionDispatch
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
def dispatch := Cmd.ifLE 8 9 lightMap heavyMap

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionProduce
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
def splitTicket : List Prim :=
  [.const 2 4,.bin 20 .div 47 2,.bin 20 .add 1 20,
   .bin 47 .rem 47 2,.bin 47 .div 47 39]

def hints : List Prim := [.bin 8 .add 31 19,.load 8 8]

def produce : Cmd := .seq (straight splitTicket)
  (.seq (straight Batch.loadOps) (.seq (straight hints) dispatch))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionPackets
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n q h a k j m : ℕ} {s z : Data}
  {R : ℕ → Fin q → ℤ} {F : ℕ → Fin q → ℤ} {cmd : Cmd}
def Packets (s : Data) (n a k : ℕ) (R F : ℕ → Fin q → ℤ) :=
  ∀ j < k, Packet n R (F j) (s.mem (addr a j)) (s.mem (addr a j+1))
    (s.mem (addr a j+2)) (s.mem (addr a j+3))

def getTicket : List Prim :=
  [.bin 2 .sub 45 1,.const 3 4,.bin 2 .mul 3 2,.bin 2 .add 48 2,
   .bin 2 .add 2 39,.load 47 2]

def storePacket : List Prim :=
  [.bin 2 .sub 45 1,.const 3 4,.bin 2 .mul 3 2,.bin 2 .add 44 2,
   .store 2 11,.bin 2 .add 2 1,.store 2 12,.bin 2 .add 2 1,
   .store 2 13,.bin 2 .add 2 1,.store 2 14]

def emitStep (cmd : Cmd) := Cmd.seq (straight getTicket) (.seq cmd (straight storePacket))

def emit (cmd : Cmd) := Cmd.seq (.const 45 1) (rangeLoop 45 43 1 (emitStep cmd))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLayer
section
namespace XYSort.RAM.UF
open Forest Finset
variable {n N m h k : ℕ} {s : Data} {V I J : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {e : ℕ → I → ℤ} {U : Finset V}
end XYSort.RAM.UF
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q h m k : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ} {G : Vertex n → Fin q → ℤ}
  {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
def packetBase (n h : ℕ) := h+16*n

def sizePtr (n h : ℕ) := h+32*n

def Layer (s : Data) (h : ℕ) (R : ℕ → Fin q → ℤ) (G : Vertex n → Fin q → ℤ) :=
  ∃ (S : Forest.State (Vertex n) (Fin q)) (F : ℕ → Fin q → ℤ) (m k : ℕ),
  S.pot=G ∧ (∀ x ∈ roots S, ∀ i, S.pot x i=0) ∧ s.mem (sizePtr n h)=k ∧
    Built s h (Propose.enc n) S F m k univ ∧
    Packets s n (packetBase n h) k R (fun j => F (ticket s h j))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionConfig
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M K q h m k : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
def initVars : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,
   .const 3 17,.bin 32 .mul 3 2,.const 3 16,.bin 33 .mul 3 2,
   .const 3 14,.bin 34 .mul 3 2,.bin 37 .add 49 1,.bin 38 .add 0 0,
   .const 39 2,.const 46 3]

def configure : Cmd := .seq (straight Batch.setupOps) (straight initVars)

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionCompile
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q h m k b : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ} {cmd : Cmd}
  {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
def prepLayer : List Prim :=
  [.bin 48 .add 20 9,.bin 43 .add 22 9,.bin 44 .add 21 9,
   .const 2 32,.bin 2 .mul 2 0,.bin 2 .add 20 2,.store 2 43]

def compileLayer (cmd : Cmd) : Cmd := .seq compilePaths
  (.seq (straight prepLayer) (.seq configure (emit cmd)))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.PivotOracle
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
def flags (n : ℕ) := 28*n^5

def listBase (n : ℕ) := 29*n^5

def Row {n M q : ℕ} (P Q : Fin M → IndexPair n) (Φ : Input n → Fin q → ℤ)
    (t : Fin M) : Fin q → ℤ :=
  Φ (false,(P t).1) + Φ (true,(P t).2) - (Φ (false,(Q t).1) + Φ (true,(Q t).2))

end XYSort.RAM.PJ
end

-- Solutions.UnionCallbacks
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
def Compiled (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (G : Vertex n → Fin q → ℤ) : Prop :=
  ∃ U : Vertex n → Fin q → ℤ, Layer s (100*n^5) (bank q (fun _ : Vertex n => 0)) U ∧
    Layer s (101*n^5) (bank q U) G ∧ Links s tag P Q

def output (G : Vertex n → Fin q → ℤ) (x : Signed.Input n) := G (false,x)-G (true,x)

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionContribute
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y : ℕ} {s z : Data} [NeZero p] {u v : ZMod p}
def readAdd (dst src : ℕ) : List Prim := [.load 6 dst,.load 7 src]

def plus (flag : ℕ) := Cmd.ifLE 1 flag (.bin 6 .add 6 7)
  (.seq (.bin 6 .add 6 24) (.bin 6 .sub 6 7))

def addWord (dst src flag : ℕ) := Cmd.seq (straight (readAdd dst src))
  (.seq (plus flag) (.seq (.bin 6 .rem 6 24) (.store dst 6)))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLoop
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j : ℕ} {s z : Data} {cmd : Cmd}
  {R F : ℕ → Fin q → ℤ}
def loopOver (lim : ℕ) (body : Cmd) := Cmd.seq (.const 18 1) (rangeLoop 18 lim 1 body)

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
def readPacket : List Prim :=
  [.bin 15 .sub 18 1,.const 2 4,.bin 2 .mul 2 15,.bin 2 .add 19 2,.load 11 2,
   .bin 2 .add 2 1,.load 12 2,.bin 2 .add 2 1,.load 13 2,.bin 2 .add 2 1,.load 14 2,
   .bin 11 .add 25 11,.bin 12 .add 25 12,.bin 15 .add 23 15]

def gather := Cmd.seq (straight readPacket) (.seq (addWord 15 11 13) (addWord 15 12 14))

def scatter := Cmd.seq (straight readPacket) (.seq (addWord 11 15 13) (addWord 12 15 14))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionRegisters
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d : ℕ} {s z : Data}
def regsOps : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 3 100,
   .bin 50 .mul 3 2,.bin 51 .add 50 2,.const 3 32,.bin 3 .mul 3 0,
   .bin 52 .add 50 3,.bin 52 .add 52 1,.bin 53 .add 52 61,.bin 53 .add 53 1,
   .bin 57 .add 0 0,.bin 55 .add 57 57,.bin 3 .add 55 55,.bin 54 .add 53 3,
   .bin 3 .add 3 3,.bin 56 .add 61 1,.bin 56 .add 56 3]

def selectOps (aux : Bool) : List Prim :=
  [.bin 20 .add (if aux then 50 else 51) 9,.bin 21 .add (if aux then 53 else 54) 9,
   .bin 23 .add 21 55,.bin 24 .add 60 9,.bin 25 .add 52 9,
   .const 2 16,.bin 2 .mul 2 0,.bin 19 .add 20 2,.bin 2 .add 19 2,.load 22 2]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionWrite
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {cmd : Cmd}
def zeroOp : List Prim := [.bin 2 .sub 18 1,.bin 2 .add 52 2,.store 2 9]

def copyOp (back : Bool) : List Prim :=
  [.bin 2 .sub 18 1,.bin 2 .add 62 2,.bin 3 .add 52 18,
   .load 4 (if back then 3 else 2),.store (if back then 2 else 3) 4]

def clean := loopOver 56 (straight zeroOp)

def transfer (back : Bool) := loopOver 61 (straight (copyOp back))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionOutput
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {G : Vertex n → Fin q → ℤ}
def takeDiff : List Prim :=
  [.bin 2 .sub 18 1,.bin 3 .add 54 2,.bin 4 .add 3 57,.load 5 3,.load 6 4,
   .bin 5 .add 5 60,.bin 5 .sub 5 6,.bin 5 .rem 5 60,.bin 2 .add 63 2,.store 2 5]

def finish := loopOver 57 (straight takeDiff)

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionTwoLayers
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {G B : Vertex n → Fin q → ℤ}
  {v : Fin q → ZMod p}
def evaluate (aux : Bool) := Cmd.seq (straight (selectOps aux)) (.seq (loopOver 22 gather) evalPath)

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionOracle
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M K q h m k b : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
def oracleCost (n q : ℕ) := 10000*(n+q+1)

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionBackward
section
namespace XYSort.RAM.Gap.OpMap
open MS Forest Finset UF
variable {N h k m d n b p : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {v : V → ZMod p}
def pointers : List Prim :=
  [.bin 11 .add 21 3,.bin 12 .add 21 4,.bin 15 .add 23 22,.bin 13 .add 5 9]

def backStep : Cmd := .seq (straight fetchRev) (.seq (straight pointers)
  (.seq (addWord 12 11 1) (addWord 15 11 13)))

def backPass := Cmd.whileLE 1 22 backStep

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionTotals
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j d : ℕ} {s z : Data}
  {B G : Vertex n → Fin q → ℤ} {v : ℕ → ZMod p}
def passBack (aux : Bool) : Cmd := .seq (straight (selectOps aux)) (.seq backPass
  (.seq (straight (selectOps aux)) (loopOver 22 scatter)))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionSeed
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data}
  {G : Vertex n → Fin q → ℤ} {v : Vertex n → ZMod p}
def seedWord (dst : ℕ) (pos : Bool) :=
  Cmd.seq (.load 6 dst) (.seq (.bin 7 .rem 1 24)
    (.seq (plus (if pos then 1 else 9)) (.seq (.bin 6 .rem 6 24) (.store dst 6))))

def seedAddr (cell : ℕ) (isY : Bool) : List Prim :=
  [.bin 10 (if isY then .rem else .div) cell 0,
   .bin 10 .add (if isY then 0 else 9) 10,.bin 10 .add 54 10,.bin 11 .add 10 57]

def seedPair (cell : ℕ) (isY pos : Bool) := Cmd.seq (straight (seedAddr cell isY))
  (.seq (seedWord 10 pos) (seedWord 11 (!pos)))

def seedCell (cell : ℕ) (pos : Bool) := Cmd.seq (seedPair cell false pos) (seedPair cell true pos)

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionSeedRow
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M p q a : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G B : Vertex n → Fin q → ℤ}
def seedLoad := Cmd.seq (straight Batch.setupOps)
  (.seq (.bin 20 .add 1 63) (.seq (straight Batch.loadOps) (.bin 24 .add 60 9)))

def seedRow := Cmd.seq seedLoad (.seq (seedCell 16 true) (seedCell 17 false))

def passes := Cmd.seq (passBack false) (passBack true)

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionTranspose
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ}
def reverse : Cmd := .seq (straight regsOps) (.seq clean (.seq seedRow (.seq passes (transfer true))))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.PivotTab
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
def tabInit (len : ℕ) : List Prim := [.const 2 0,.bin 3 .sub len 1]

def tabWrite (dst : ℕ) : List Prim := [.bin 5 .add dst 2,.store 5 4]

def tabulate (len dst : ℕ) (body : Cmd) :=
  Cmd.seq (straight (tabInit len)) (rangeLoop 2 3 1 (.seq body (straight (tabWrite dst))))

def tabTime (m c : ℕ) := 2+((c+2+3)*m+2)

end XYSort.RAM.PJ
end

-- Solutions.PivotDot
section
namespace XYSort.RAM.PJ
open Matrix Finset MS Pivot.Project
variable {n q p m a b : ℕ} [NeZero p]
def dotInit : List Prim := [.const 6 0,.bin 7 .sub 22 1,.const 4 0]

end XYSort.RAM.PJ
end

-- Solutions.CutSetup
section
namespace XYSort.RAM.Cut
open MS Finset Filter Blocks
variable {n M N R : ℕ} {s z : Data}
set_option exponentiation.threshold 1100
def J (n : ℕ) := 100*ell n

def setup : List Prim :=
  [.bin 30 .mul 0 0,.bin 3 .mul 30 30,.bin 3 .mul 3 0,
   .const 22 230,.bin 22 .mul 22 3,.const 23 231,.bin 23 .mul 23 3,
   .const 24 232,.bin 24 .mul 24 3,.const 25 233,.bin 25 .mul 25 3,
   .const 26 235,.bin 26 .mul 26 3,.const 27 12,.bin 27 .mul 27 3,
   .const 28 223,.bin 28 .mul 28 3,.const 29 100,.bin 29 .mul 29 38,
   .const 31 229,.bin 31 .mul 31 3]

end XYSort.RAM.Cut
end

-- Solutions.CutLoop
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N stop m : ℕ} {s z : Data}
def each (stop : ℕ) (body : Cmd) := Cmd.seq (.const 2 1) (rangeLoop 2 stop 1 body)

end XYSort.RAM.Cut
end

-- Solutions.CutScan
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N : ℕ} {s : Data} {W : ℕ → ℕ}
def scanHead (rev : Bool) : List Prim :=
  if rev then [.bin 3 .sub 36 2,.bin 5 .add 24 3,.bin 4 .add 5 1]
  else [.bin 3 .sub 2 1,.bin 4 .add 23 3,.bin 5 .add 4 1]

def scanStep : List Prim :=
  [.bin 6 .add 22 3,.load 6 6,.const 7 4,.bin 6 .mul 7 6,.load 7 4,.bin 6 .add 7 6,
    .bin 7 .div 6 6,.bin 6 .sub 6 7,.store 5 6]

def scanOne (rev : Bool) := Cmd.seq (straight (scanHead rev)) (straight scanStep)

def scan (rev : Bool) := each 36 (scanOne rev)

end XYSort.RAM.Cut
end

-- Solutions.CutFire
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N i k b : ℕ} {s a z : Data} {W : ℕ → ℕ}
def checkOps : List Prim :=
  [.bin 7 .sub 5 6,.bin 8 .add 7 1,.bin 10 .add 23 8,.load 10 10,.bin 11 .add 24 8,.load 11 11]

def fireOps : List Prim :=
  [.bin 7 .rem 7 37,.bin 8 .add 25 7,.load 10 8,.bin 10 .add 10 1,.bin 11 .mul 7 30,
   .bin 11 .add 11 3,.bin 11 .add 26 11,.store 8 10,.store 11 1]

def test := Cmd.ifLE 6 5 (.seq (straight checkOps)
    (.ifLE 10 9 (.ifLE 11 9 (straight fireOps) .skip) .skip)) .skip

def windowCmd := Cmd.seq (.const 6 1) (rangeLoop 6 29 1 test)

end XYSort.RAM.Cut
end

-- Solutions.CutWindow
section
namespace XYSort.RAM.Cut
open MS Finset
open scoped Classical
variable {n M N i b : ℕ} {s a z : Data} {W : ℕ → ℕ} {good : Finset (Fin M)} {bin : Fin M → ℕ}
def loss (n N : ℕ) (W : ℕ → ℕ) (good : Finset (Fin M)) (bin : Fin M → ℕ) (r : ℕ) :=
  discarded good bin (cutResidue (allowedCuts N W) (Hpar n) r) (J n)

end XYSort.RAM.Cut
end

-- Solutions.GapQueries
section
namespace XYSort.GapQueries
variable {n m : ℕ}
variable (p q : Fin m → Cell n) (rep : ℕ → Fin m → Fin m)
variable (X Y : Fin n → ℝ)
/-- The query uses a fixed list of registers beginning at base, alternating
between X and Y. Contents, not register names, determine the summands. -/
def args : ℕ → ℕ → List (Bool × ℕ)
  | _, 0 => []
  | base, m+1 => (false,base) :: (true,base+1) :: args (base+2) m

end XYSort.GapQueries
end

-- Solutions.QueryPath
section
namespace XYSort.RAM.Paths
open GapQueries MS
variable {n B a x v d : ℕ} {s z : Data} {P : Program} {X Y : Fin n → ℝ}
/-- A term starts at one of registers 10 through 12. Each offset selects
a field containing a pointer, or an encoded cell at the last step. -/
abbrev Term := Fin 3 × List ℕ

def walk : List ℕ → Cmd
  | [] => .skip
  | i::l => .seq (.const 3 i) (.seq (.bin 2 .add 2 3) (.seq (.load 2 2) (walk l)))

def fetch (t : Term) := Cmd.seq (.bin 2 .add (10+t.1.val) 9) (walk t.2)

end XYSort.RAM.Paths
end

-- Solutions.QueryArgs
section
namespace XYSort.RAM.Paths
open MS GapQueries
variable {n d B : ℕ} {s z : Data} {ts : List Term} {cs : List (Cell n)}
def unpack (d : ℕ) := Cmd.seq (.bin d .div 2 0) (.seq (.bin (d+1) .rem 2 0)
    (.seq (.bin 4 .add 4 2) (.bin 4 .add 4 1)))

def gather : ℕ → List Term → Cmd
  | _, [] => .skip
  | d, t::l => .seq (fetch t) (.seq (unpack d) (gather (d+2) l))

def work : List Term → ℕ
  | [] => 0
  | t::l => 1+3*t.2.length+(4+work l)

end XYSort.RAM.Paths
end

-- Solutions.QueryDecide
section
namespace XYSort.RAM.Paths
open GapQueries MS
variable {n C : ℕ} {ε : ℝ} {s : Data} {X Y : Fin n → ℝ}
def check (l r : List (Bool × ℕ)) : Cmd :=
  .seq (.query 7 l r) (.seq (.ifLE 4 5 (.bin 7 .add 7 1) .skip) (.bin 7 .div 7 6))

end XYSort.RAM.Paths
end

-- Solutions.QueryCompiler
section
namespace XYSort.RAM.Paths
open GapQueries MS
variable {n d e C : ℕ} {s z : Data} {ts : List Term} {cs : List (Cell n)} {ε : ℝ}
def collect (d : ℕ) (l : List Term) := Cmd.seq (.const 4 0) (gather d l)

def compare (l r : List Term) : Cmd :=
  .seq (collect 100 l) (.seq (.bin 5 .add 4 9)
    (.seq (collect (100+2*l.length) r) (.seq (.const 6 2)
      (check (args 100 l.length) (args (100+2*l.length) r.length)))))

def time (l r : List Term) := (1+work l)+(1+((1+work r)+(1+4)))

end XYSort.RAM.Paths
end

-- Solutions.DigitTerms
section
namespace XYSort.RAM.Paths
open GapQueries
variable {n m B a t : ℕ} {s : Data} {U V : Fin m → Cell n}
  {addr : Fin m → ℕ} {rep : ℕ → Fin m → Fin m}
structure Code where
  pos : List Term
  neg : List Term

def Code.sub (x y : Code) : Code := ⟨x.pos++y.neg,x.neg++y.pos⟩

def Code.add (x y : Code) : Code := ⟨x.pos++y.pos,x.neg++y.neg⟩

def terms (r : Fin 3) : ℕ → List ℕ → Code
  | 0,l => ⟨[(r,l++[0])],[(r,l++[1])]⟩
  | j+1,l => (terms r j l).sub (terms r j (l++[2+j]))

def digitCode (t : ℕ) :=
  let a := terms 0 t []
  (a.add a).sub ((terms 1 t []).add (terms 2 t []))

end XYSort.RAM.Paths
end

-- Solutions.RowsModel
section
namespace XYSort.RAM.Endpt
open Filter Finset Signed
variable {n M d : ℕ} [NeZero d] {X Y : Fin n → ℝ}
  {P : Program} {s z : Data} {U V : Fin M → IndexPair n}
structure RowOutput (U V : Fin M → IndexPair n) (s z : Data) (A B : Fin n → ℤ) : Prop where
  pos : ∀ i, 0 ≤ A i ∧ 0 ≤ B i
  inj : Function.Injective (val A B)
  length : ∀ p, intVals A B p < 2^modelBits n
  loss : (univ.filter fun i => sumRank A B (U i) < sumRank A B (V i)).card ≤ lossLimit n M
  sample : ∀ j < sampleLength n, z.mem (1+4*n^2+j) = s.mem (1+4*n^2+j)
  base : MS.Base n z
  out : ∃ l a : ℕ, 1+53*n^2 ≤ l ∧ l+40*n ≤ a ∧ a ≤ n^5 ∧
    z.reg 50=l ∧ z.reg 43=a ∧ WT.inputArray z a (toListNat A) (toListNat B)
  blank : Blank n z

structure RowInput (P : Program) (s : Data) (w : Words P n (n^2))
    (tag : Fin M → Fin (matchingCount n)) (U V : Fin M → IndexPair n) : Prop where
  base : MS.Base n s
  len : s.reg 32=sampleLength n
  scale : s.reg 33=scales n
  count : s.reg 34=M
  src : Gap.Links s tag U V
  seeds : ∀ i : Fin (n^2), s.mem (n^4+i.val)=(w i).val
  zero : ∀ j, n^3+2*n^2 ≤ j → (j<n^4 ∨ n^4+n^2 ≤ j) → s.mem j=0

def queryArity := 4 + 2^(digitRounds+2)

def FitsRows (cmd : Cmd) (D f e : ℕ) : Prop :=
  ClockSafe cmd ∧ ClockDeterministic cmd ∧
  ∀ᶠ n : ℕ in atTop, ∀ (P : Program), f ≤ P.factor → ∀ (M : ℕ), M ≤ sampleLength n →
    ∀ (tag : Fin M → Fin (matchingCount n)) (U V : Fin M → IndexPair n),
      (∀ i j, tag i=tag j → U i=U j → i=j) →
      (∀ i j, tag i=tag j → V i=V j → i=j) →
      ∀ (X Y : Fin n → ℝ) (ε : ℝ), Perturbation X Y queryArity ε →
      let a := fun t : Input n => if t.1 then perturbY Y ε t.2 else perturbX X ε t.2
      (∀ i, 0 < gap U V a i) → Monotone (gap U V a) →
      ∃ bad : Finset (Words P n (n^2)),
        (bad.card:ℝ) / Fintype.card (Words P n (n^2)) ≤ (e:ℝ)/(n:ℝ)^5 ∧
        ∀ w ∉ bad, ∀ s, RowInput P s w tag U V →
        ∀ (tape : ℕ → Fin (radix P n)),
        ∃ t ≤ D*budget n, ∃ z, Exec P X Y tape cmd s t z ∧
          ∃ A B, RowOutput U V s z A B

end XYSort.RAM.Endpt
end

-- Solutions.DigitQuery
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt
variable {n m t : ℕ} {s : Data} {U V : Fin m → Cell n} {ε : ℝ}
  {addr : Fin m → ℕ} {rep : ℕ → Fin m → Fin m}
def midpoint (t : ℕ) := compare (digitCode t).neg (digitCode t).pos

variable (P : Program) (X Y : Fin n → ℝ)
def doubleGap := (terms 0 0 []).sub ((terms 1 0 []).add (terms 1 0 []))

def within := compare doubleGap.pos doubleGap.neg

end XYSort.RAM.Paths
end

-- Solutions.LightJoint
section
namespace XYSort.RAM.Request
open Finset
open scoped Classical
variable {n : ℕ}
def spare (n : ℕ) := n^2-n^2/2

end XYSort.RAM.Request
end

-- Solutions.LightBatches
section
namespace XYSort.RAM.Request
open MS Endpt Gap Cross Signed Finset Filter
open scoped Classical
set_option exponentiation.threshold 1100
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
/-- The probabilistic conclusion is uniform in the eventual ambient forest. -/
def Useful (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n) (T : RoundTape n) :=
  selection_size T < volumeLimit n ∧
  ∃ E : Finset (Fin M), E.card ≤ 2 * groupLoss n (matchingCount n) ∧
    ∀ l r : ℕ → Vertex n,
      (∀ i, LightAt tag P Q (lightR n) i → Requested P Q T l r i) →
      ∀ i ∉ E, LightAt tag P Q (lightR n) i → LightPaired P Q l r i

end XYSort.RAM.Request
end

-- Solutions.LightSystemRAM
section
namespace XYSort.RAM.Request
open Cross Signed Finset
open scoped Classical
variable {n M K : ℕ} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {D : HeavyData n M K} {T : RoundTape n} {l r : ℕ → Vertex n}
    {lab : ℕ → MixedCoord n M K → ℤ}
noncomputable def accepted (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (l r : ℕ → Vertex n) : Finset (Fin M) :=
  univ.filter fun i => ¬ LightAt tag P Q (lightR n) i ∨ LightPaired P Q l r i

noncomputable def retained (l r : ℕ → Vertex n) (lab : ℕ → MixedCoord n M K → ℤ) :=
  univ.filter fun j : Fin M => ∃ k ∈ Forest.kept l r lab (4*M), lab k (.inr j) ≠ 0

end XYSort.RAM.Request
end

-- Solutions.LightInterface
section
namespace XYSort.RAM.Request
open MS Endpt Gap Cross Signed Finset Filter
variable {n M K : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def ForestAt (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (T : RoundTape n) (D : HeavyData n M K) (hn : 0<n) :=
  let p := proposals tag P Q D T
  let l := left hn p
  let r := right hn p
  let lab := fun k => (Cross.step hn p k).z
  ScheduleOK tag P Q D T l r lab ∧ UF.Pairs s (10*n^5) (Propose.enc n) l r (4*M) ∧
    UF.AtTime s (11*n^5) (Propose.enc n) l r lab (4*M) ∧
    (∀ i : Fin M, s.mem (12*n^5+i.val) = 0 ↔ i ∈ accepted tag P Q l r) ∧
    System P Q D T (accepted tag P Q l r) (retained l r lab)
      (formula (Forest.scan l r lab (4*M)))

end XYSort.RAM.Request
end

-- Solutions.BinLayout
section
namespace XYSort.RAM.Bins
open Finset
variable {M m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
def listed (e : Fin m → Fin M) := univ.image e

structure Layout (e : Fin m → Fin M) (δ : Fin M → ℝ) where
  N : ℕ
  μ : ℕ → ℝ
  bin : Fin M → ℕ
  lo : ℕ → ℕ
  size : N≤m
  empty : N=0 → ∀ v, bin v=0
  double : ∀ b, b+1<N → 2*μ b≤μ (b+1)
  pos : ∀ b<N, 0<μ b
  mono : Monotone bin
  lower : ∀ t, (∃ j ∈ listed e, j≤t) → bin t<N ∧ μ (bin t)≤δ t
  upper : ∀ t ∈ listed e, δ t < 2*μ (bin t)
  inheritBin : ∀ t j, j ∈ listed e → j≤t → (∀ k ∈ listed e, k≤t → k≤j) → bin j=bin t
  first : ∀ b<N, ∃ i : Fin m, i.val=lo b ∧ bin (e i)=b ∧ μ b=δ (e i)
  bound : ∀ b, lo b ≤ m
  upto : ∀ b (i : Fin m), lo b ≤ i.val ↔ b ≤ bin (e i)

theorem listed_mem (e : Fin m → Fin M) (i : Fin m) : e i ∈ listed e :=
  mem_image_of_mem _ (mem_univ _)

namespace Layout
variable (L : Layout e δ)
def idx (i : Fin m) := L.bin (e i)

theorem lt (i : Fin m) : L.idx i < L.N :=
  (L.lower _ ⟨_,listed_mem e i,le_rfl⟩).1

theorem idx_le (i : Fin m) : L.lo (L.idx i) ≤ i.val := (L.upto _ i).mpr le_rfl

theorem lt_next (i : Fin m) : i.val < L.lo (L.idx i+1) :=
  lt_of_not_ge fun h => Nat.not_succ_le_self _ ((L.upto _ i).mp h)

theorem at_lo (b : ℕ) (hb : b<L.N) : L.lo b<L.lo (b+1) := by
  obtain ⟨i,hi,bi,_⟩ := L.first b hb
  change L.idx i=b at bi
  rw [←hi,←bi];exact L.lt_next i

end Layout
end XYSort.RAM.Bins
end

-- Solutions.BinState
section
namespace XYSort.RAM.Bins
open MS GapQueries
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n}
def stride := 2+digitRounds

def record (n i : ℕ) := 214*n^5+stride*i

structure ListAt (s : Data) (n : ℕ) (e : Fin m → Fin M) : Prop where
  sorted : StrictMono e
  times : ∀ i, s.mem (218*n^5+i.val)=(e i).val
  inverse : ∀ i, s.mem (217*n^5+(e i).val)=1+i.val
  absent : ∀ t : Fin M, t ∉ listed e → s.mem (217*n^5+t.val)=0

structure IndexAt (s : Data) (n : ℕ) (L : Layout e δ) : Prop where
  count : s.reg 36=L.N
  bins : ∀ i, s.mem (220*n^5+i.val)=L.idx i
  start : ∀ b<L.N, s.mem (221*n^5+b)=L.lo b
  stop : ∀ b<L.N, s.mem (222*n^5+b)=L.lo (b+1)

end XYSort.RAM.Bins
end

-- Solutions.BinList
section
namespace XYSort.RAM.Bins
open MS Finset
variable {M n m k : ℕ} {P : Program} {s z : Data} {A G J : Finset (Fin M)}
theorem listed_eq (A : Finset (Fin M)) : listed (A.orderEmbOfFin rfl) = A := by
  ext j
  rw [listed,mem_image]
  constructor
  · rintro ⟨k,_,rfl⟩
    exact A.orderEmbOfFin_mem rfl k
  · intro hj
    have h : j ∈ Set.range (A.orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
    obtain ⟨i,rfl⟩ := h
    exact ⟨i,mem_univ _,rfl⟩

structure Markers (P : Program) (n : ℕ) (s : Data) (G J : Finset (Fin M)) : Prop where
  gap : ∀ t : Fin M, s.mem (216*n^5+t.val)<radix P n ∧ (s.mem (216*n^5+t.val)≠0 ↔ t∈G)
  pivot : ∀ t : Fin M, s.mem (28*n^5+t.val)<radix P n ∧ (s.mem (28*n^5+t.val)≠0 ↔ t∈J)

def listSetup : List Prim := [
  .bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 13 28,.bin 13 .mul 13 2,
  .const 14 216,.bin 14 .mul 14 2,.bin 15 .add 14 2,.bin 16 .add 15 2,
  .const 24 1,.const 35 0]

def listRead : List Prim := [
  .bin 2 .sub 24 1,.bin 3 .add 13 2,.load 3 3,.bin 4 .add 14 2,.load 4 4,
  .bin 5 .add 15 2,.bin 6 .add 16 35]

def listWrite : List Prim := [.store 6 2,.bin 35 .add 35 1,.store 5 35]

def push : Cmd := .ifLE 3 9 (.ifLE 4 9 (.store 5 9) (straight listWrite)) (straight listWrite)

def listBody := Cmd.seq (straight listRead) push

def compact := Cmd.seq (straight listSetup) (rangeLoop 24 34 1 listBody)

end XYSort.RAM.Bins
end

-- Solutions.PivotCompact
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Finset
open scoped Classical
variable {n M q p N : ℕ} {s v z : Data} {P : Finset (Fin M)}
structure Output (s : Data) (n : ℕ) (P : Finset (Fin M)) : Prop where
  flag : ∀ i : Fin M, s.mem (flags n+i.val)=if i∈P then 1 else 0
  count : s.mem (flags n+M)=P.card
  list : ∀ i : Fin P.card, s.mem (listBase n+i.val)=(P.orderEmbOfFin rfl i).val

end XYSort.RAM.PJ
end

-- Solutions.UnionDirect
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ}
variable (A : Program) (X Y : Fin n → ℝ)
def rowOps : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.bin 60 .mul 2 2,
   .bin 61 .add 81 9,.bin 3 .sub 83 1,.const 4 29,.bin 4 .mul 4 2,
   .bin 4 .add 4 3,.load 63 4,.const 4 24,.bin 4 .mul 4 2,.bin 3 .mul 3 81,.bin 62 .add 4 3]

def rawP : Cmd := .seq (.const 83 1) (rangeLoop 83 141 1 (.seq (straight rowOps) reverse))

def rawPCost (n q k : ℕ) := (oracleCost n q+24)*k+3

end XYSort.RAM.Gap.OpMap
end

-- Solutions.RawSamples
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M k q : ℕ}
variable (A : Program) (X Y : Fin n → ℝ)
def sampleOps : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.bin 60 .mul 2 2,
   .bin 61 .add 81 9,.bin 3 .sub 83 1,.const 4 265,.bin 4 .mul 4 2,
   .bin 4 .add 4 3,.load 63 4,.const 4 24,.bin 4 .mul 4 2,.bin 3 .mul 3 81,.bin 62 .add 4 3]

def rawSamples : Cmd := .seq (.const 83 1) (rangeLoop 83 142 1 (.seq (straight sampleOps) reverse))

def rawSamplesCost (n q k : ℕ) := (oracleCost n q+24)*k+3

end XYSort.RAM.Gap.OpMap
end

-- Solutions.CutTally
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N R : ℕ} {s a : Data} {W : ℕ → ℕ} {good : Finset (Fin M)} {bin : Fin M → ℕ}
def rowHead : List Prim := [.bin 3 .sub 2 1,.bin 4 .add 27 3,.load 4 4]

def binFetch : List Prim := [.bin 5 .add 28 3,.load 5 5]

def row := Cmd.seq (straight rowHead) (.ifLE 4 9 (.seq (straight binFetch) windowCmd) .skip)

def tally := each 34 row

end XYSort.RAM.Cut
end

-- Solutions.CutMinimum
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N : ℕ} {s z : Data} {W : ℕ → ℕ} {good : Finset (Fin M)} {bin : Fin M → ℕ}
  {F : ℕ → ℕ}
def picked (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if F i≤F (picked F i) then i else picked F i

def period (n N : ℕ) (W : ℕ → ℕ) (good : Finset (Fin M)) (bin : Fin M → ℕ) :=
  picked (fun q => (loss n N W good bin q).card) (Hpar n)

def minInit : List Prim := [.const 2 1,.const 20 0,.load 21 25]

def minLoad : List Prim := [.bin 3 .sub 2 1,.bin 4 .add 25 3,.load 4 4]

def minUpdate : List Prim := [.bin 20 .add 3 9,.bin 21 .add 4 9]

def minOp := Cmd.seq (straight minLoad) (.ifLE 4 21 (straight minUpdate) .skip)

def minimum := Cmd.seq (straight minInit) (.seq (rangeLoop 2 37 1 minOp) (.bin 39 .add 20 9))

end XYSort.RAM.Cut
end

-- Solutions.CutWeight
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N : ℕ} {s : Data} {P : Finset (Fin M)} {w : P → ℕ} {bin : Fin M → ℕ}
def W (bin : Fin M → ℕ) (w : P → ℕ) := binWeight P bin (extendWeight w)

def weightHead : List Prim := [.bin 3 .sub 2 1,.bin 4 .add 31 3,.load 4 4]

def weightHit : List Prim := [.bin 5 .add 28 3,.load 5 5,.bin 5 .add 22 5,.load 6 5,
  .bin 6 .add 6 4,.store 5 6]

def weightOp := Cmd.seq (straight weightHead) (.ifLE 4 9 .skip (straight weightHit))

def aggregate := each 34 weightOp

end XYSort.RAM.Cut
end

-- Solutions.CutMachine
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N : ℕ} {s : Data} {P good : Finset (Fin M)} {w : P → ℕ}
  {bin : Fin M → ℕ} {V : ℕ → ℕ}
def counters := Cmd.seq (scan false) (scan true)

def choose := Cmd.seq (straight setup) (.seq aggregate (.seq counters (.seq tally minimum)))

end XYSort.RAM.Cut
end

-- Solutions.CutBounds
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N i j q : ℕ} {s : Data} {V : ℕ → ℕ}
def boundHead : List Prim :=
  [.bin 3 .sub 36 2,.bin 4 .add 3 1,.bin 5 .rem 3 37,.bin 10 .sub 37 39,
   .bin 10 .add 10 5,.bin 10 .rem 10 37,
   .bin 6 .add 23 4,.load 6 6,.bin 7 .add 24 4,.load 7 7,.bin 6 .add 6 7,.bin 6 .add 6 10,
   .bin 8 .mul 30 30,.bin 8 .mul 8 0,.const 7 236,.bin 8 .mul 7 8,.bin 8 .add 8 3]

def localEnd (n j : ℕ) := 236*n^5+j

def copyEnd : List Prim := [.bin 3 .add 8 1,.load 3 3,.store 8 3]

def boundOp := Cmd.seq (straight boundHead)
  (.ifLE 36 4 (.store 8 4) (.ifLE 6 9 (.store 8 4) (straight copyEnd)))

def boundaries := each 36 boundOp

end XYSort.RAM.Cut
end

-- Solutions.CutPack
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N i j q R : ℕ} {s z : Data} {S : Finset (Fin M)} {b : Fin M → ℕ}
def group (S : Finset (Fin M)) (b : Fin M → ℕ) (x : ℕ) :=
  S.filter fun i => b i=x

def ord (n t : ℕ) := 237*n^5+t

def blk (n t : ℕ) := 238*n^5+t

def elt (n x j : ℕ) := 242*n^5+(x*n^2+j)

end XYSort.RAM.Cut
end

-- Solutions.CutNumber
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N i : ℕ} {s a : Data} {C : Finset ℕ}
theorem number_bound (C : Finset ℕ) (i : ℕ) : blockNo C i ≤ i := by
  exact (card_le_card (show C.filter (· < i) ⊆ range i from fun _ h => mem_range.mpr
    (mem_filter.mp h).2)).trans_eq (card_range _)

def numberAddr (n i : ℕ) := 243*n^5+i

def numberOps : List Prim := [.bin 3 .sub 2 1,.bin 4 .mul 30 30,.bin 4 .mul 4 0,
  .const 5 236,.bin 5 .mul 5 4,.bin 5 .add 5 3,.load 5 5,.bin 5 .sub 5 3,.bin 5 .div 1 5,
  .const 6 243,.bin 6 .mul 6 4,.bin 6 .add 6 3,.load 7 6,.bin 7 .add 7 5,
  .bin 6 .add 6 1,.store 6 7]

def numbers := each 36 (straight numberOps)

end XYSort.RAM.Cut
end

-- Solutions.CutPut
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N q : ℕ} {s z : Data} {S : Finset (Fin M)} {b : Fin M → ℕ}
def pointers : List Prim :=
  [.bin 3 .mul 30 30,.bin 3 .mul 3 0,.const 22 237,.bin 22 .mul 22 3,
   .const 23 238,.bin 23 .mul 23 3,.const 24 239,.bin 24 .mul 24 3,
   .const 25 242,.bin 25 .mul 25 3,.bin 4 .mul 39 30,.bin 26 .add 26 4,
   .const 29 243,.bin 29 .mul 29 3]

def selectOps : List Prim :=
  [.bin 3 .sub 2 1,.bin 4 .add 27 3,.load 4 4,.bin 4 .div 4 4,
   .bin 5 .add 26 3,.load 5 5,.bin 4 .add 4 5]

def addOps : List Prim :=
  [.bin 4 .add 28 3,.load 4 4,.bin 5 .add 29 4,.load 5 5,
   .bin 6 .add 24 5,.load 7 6,.bin 8 .mul 5 30,.bin 8 .add 8 7,.bin 8 .add 25 8,
   .bin 10 .add 23 3,.bin 11 .add 22 3,.bin 12 .add 7 1,
   .store 8 3,.store 6 12,.store 10 5,.store 11 12]

def push := Cmd.seq (straight selectOps) (.ifLE 4 9 (straight addOps) .skip)

def pack := Cmd.seq (straight pointers) (each 34 push)

end XYSort.RAM.Cut
end

-- Solutions.CutPart
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N : ℕ} {s z : Data} {S : Finset (Fin M)} {b : Fin M → ℕ}
def active (N : ℕ) (S : Finset (Fin M)) (b : Fin M → ℕ) :=
  univ.filter fun x : Fin N => 0<(group S b x.val).card

theorem active_iff {x : Fin N} : x∈active N S b ↔ x.val∈S.image b := by
  simp [active,group,card_pos,Finset.Nonempty]

noncomputable def enum (A : Finset (Fin M)) : Fin A.card ≃ A :=
  Equiv.ofBijective (fun i => ⟨A.orderEmbOfFin rfl i,A.orderEmbOfFin_mem rfl i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ e =>
      (A.orderEmbOfFin rfl).injective (congrArg Subtype.val e),by simp⟩)

noncomputable def labels (h : ∀ i∈S, b i<N) :
    Fin (active N S b).card ≃ S.image b := by
  let A := active N S b
  let f := fun i : Fin A.card => (⟨(A.orderEmbOfFin rfl i).val,
    active_iff.mp (A.orderEmbOfFin_mem rfl i)⟩ : S.image b)
  refine Equiv.ofBijective f ⟨fun _ _ e => (A.orderEmbOfFin rfl).injective
    (Fin.ext (congrArg Subtype.val e)),?_⟩
  intro u
  obtain ⟨i,hi,e⟩ := mem_image.mp u.property
  let x : Fin N := ⟨b i,h i hi⟩
  have hx : x∈A := active_iff.mpr (mem_image_of_mem _ hi)
  have mem : x∈Set.range (A.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin];exact hx
  obtain ⟨j,hj⟩ := mem
  exact ⟨j,Subtype.ext ((congrArg Fin.val hj).trans e)⟩

noncomputable def partition (h : ∀ i∈S, b i<N) :
    RowPartition S b (active N S b).card := by
  let e := labels h
  let R := fun i => group S b (e i).val
  let row := fun i (j : Fin (R i).card) => (enum (R i) j).val
  have hsum (f : Fin M → ℕ) :
      ∑ t∈S, f t = ∑ i, ∑ j, f (row i j) := by
    have hI : ∀ t∈S, b t ∈ S.image b := fun _ ht => mem_image_of_mem _ ht
    let F := fun a => ∑ t∈S with b t = a, f t
    calc
      _ = ∑ a∈S.image b, F a := (sum_fiberwise_of_maps_to hI f).symm
      _ = ∑ a : S.image b, F a := (sum_coe_sort _ F).symm
      _ = ∑ i, F (e i) := (Equiv.sum_comp e (fun a => F a.val)).symm
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        exact (sum_coe_sort (R i) f).symm.trans
          (Equiv.sum_comp (enum (R i)) (fun t => f t.val)).symm
  refine ⟨fun i => (e i).val,fun _ _ eq => e.injective (Subtype.ext eq),
    fun i => (R i).card,?_,row,fun i j => (mem_filter.mp (enum (R i) j).property).1,
    fun i j => (mem_filter.mp (enum (R i) j).property).2,?_,?_⟩
  · intro i
    obtain ⟨t,ht,he⟩ := mem_image.mp (e i).property
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,he⟩⟩
  · simpa using (hsum fun _ => 1).symm
  · intro f _
    simp only [card_filter]
    exact hsum (fun t => if f t then 1 else 0)

def aid (n i : ℕ) := 240*n^5+i

def invID (n x : ℕ) := 241*n^5+x

def rowsAt (n i : ℕ) := 200*n^5+i

structure PartitionAt (s : Data) (n : ℕ) {k : ℕ} (D : RowPartition S b k) : Prop where
  length : s.reg 38=k
  ids : ∀ i : Fin k, s.mem (aid n i.val)=D.id i
  inverse : ∀ i, s.mem (invID n (D.id i))=i.val+1
  rows : ∀ i : Fin k, s.mem (rowsAt n i.val)=D.m i
  atRow : ∀ i (j : Fin (D.m i)), s.mem (elt n (D.id i) j.val)=(D.row i j).val
  block : ∀ i j, s.mem (blk n (D.row i j).val)=D.id i
  rank : ∀ i j, s.mem (ord n (D.row i j).val)=j.val+1
  absent : ∀ t∉S, s.mem (ord n t.val)=0

end XYSort.RAM.Cut
end

-- Solutions.PivotTime
section
namespace XYSort.RAM.PCols
open Finset BlockDraw
open scoped Classical
structure Model (n M k : ℕ) where
  F : Family M
  y : F.Tape n
  id : Fin F.ℓ → ℕ
  event : Fin k → Fin M
  bin : Fin k → ℕ
  block : Fin k → ℕ
  rank : Fin k → ℕ
  column : Fin k → ℕ

variable {n M k : ℕ}
namespace Model
variable (D : Model n M k)
def live (x : ℕ) := ∃ j, D.block j=x

abbrev draws (i : Fin D.F.ℓ) := count n D.F i

noncomputable def off (l : ℕ) :=
  ∑ i : Fin D.F.ℓ with i.val<l ∧ D.live (D.id i), D.draws i

noncomputable def total := D.off D.F.ℓ

theorem off_zero : D.off 0=0 := by simp [off]

theorem off_mono : Monotone D.off := by
  intro a b le
  refine sum_le_sum_of_subset ?_
  intro i hi
  obtain ⟨mem,lt,p⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem,lt.trans_le le,p⟩

theorem off_step (i : Fin D.F.ℓ) :
    D.off (i.val+1)=D.off i.val+if D.live (D.id i) then D.draws i else 0 := by
  by_cases h : D.live (D.id i)
  · have eq : (univ.filter fun j : Fin D.F.ℓ => j.val < i.val+1 ∧ D.live (D.id j)) =
        insert i (univ.filter fun j => j.val < i.val ∧ D.live (D.id j)) := by
      ext j
      by_cases e : j=i
      · subst j;simp [h]
      simp only [mem_filter,mem_insert,e,false_or,mem_univ,true_and]
      exact and_congr_left fun _ => by omega
    unfold off
    rw [eq,sum_insert (by simp),if_pos h,add_comm]
  · rw [if_neg h,add_zero]
    unfold off
    apply sum_congr _ (fun _ _ => rfl)
    ext j
    by_cases e : j=i
    · subst j;simp [h]
    simp only [mem_filter,mem_univ,true_and]
    exact and_congr_left fun _ => by omega

theorem step_le (i : Fin D.F.ℓ) (h : D.live (D.id i)) :
    D.off i.val + D.draws i ≤ D.total := by
  have eq := D.off_step i; rw [if_pos h] at eq; rw [←eq]
  exact D.off_mono i.isLt

noncomputable def index (i : Fin D.F.ℓ) (h : D.live (D.id i)) (j : Fin (D.draws i)) : Fin D.total :=
  ⟨D.off i.val+j.val,(Nat.add_lt_add_left j.isLt _).trans_le (D.step_le i h)⟩

abbrev stamp (i : Fin D.F.ℓ) (j : Fin (D.draws i)) := D.F.row i (D.y i j)

theorem disjoint {i l : Fin D.F.ℓ} (h : D.live (D.id i)) (p : D.live (D.id l))
    (j : Fin (D.draws i)) (m : Fin (D.draws l)) (le : i<l) :
    D.index i h j<D.index l p m := by
  have q := D.off_mono (show i.val+1≤l.val from le)
  rw [D.off_step,if_pos h] at q
  exact (Nat.add_lt_add_left j.isLt _).trans_le (q.trans (Nat.le_add_right _ _))

theorem covered (t : Fin D.total) :
    ∃ (i : Fin D.F.ℓ) (h : D.live (D.id i)) (j : Fin (D.draws i)), D.index i h j=t := by
  suffices ∀ l≤D.F.ℓ, t.val<D.off l →
      ∃ (i : Fin D.F.ℓ) (h : D.live (D.id i)) (j : Fin (D.draws i)), D.index i h j=t from
    this _ le_rfl t.isLt
  intro l
  induction l with
  | zero => simp [D.off_zero]
  | succ l ih =>
    intro hl lt
    let i : Fin D.F.ℓ := ⟨l,hl⟩
    by_cases a : t.val<D.off l
    · exact ih (by omega) a
    change t.val<D.off (i.val+1) at lt
    rw [D.off_step] at lt
    change ¬t.val<D.off i.val at a
    split at lt
    next h =>
      exact ⟨i,h,⟨t.val-D.off i.val,by omega⟩,Fin.ext (Nat.add_sub_of_le (le_of_not_gt a))⟩
    next => omega

theorem unique_stamp (t : Fin D.total) :
    ∃ x : Fin M, ∀ i (h : D.live (D.id i)) j, D.index i h j=t → D.stamp i j=x := by
  obtain ⟨i,h,j,rfl⟩ := D.covered t
  refine ⟨D.stamp i j,?_⟩
  intro l p m eq
  obtain lt|eq'|gt := lt_trichotomy i l
  · exact ((D.disjoint h p j m lt).ne eq.symm).elim
  · subst l
    have jm : j=m := Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq.symm))
    subst m
    rfl
  · exact ((D.disjoint p h m j gt).ne eq).elim

noncomputable def time (t : Fin D.total) := (D.unique_stamp t).choose

end Model
end XYSort.RAM.PCols
end

-- Solutions.PColCost
section
namespace XYSort.RAM.PCols
noncomputable def perEntry (n : ℕ) := ⌊(n:ℝ)^(9/10:ℝ)⌋₊

noncomputable def oracleCost (n k p S c : ℕ) (live : Bool) :=
  1000*(S*c+1)*p + 100 + if live then k*(35+S*(60+perEntry n)) else 0

end XYSort.RAM.PCols
end

-- Solutions.BlockPrecision
section
namespace XYSort.RAM.AllBlocks
open Finset Blocks NormalSolve Filter
open scoped Classical
variable {n M q l : ℕ} {good : Finset (Fin M)} {G : Type} [Fintype G]
    {A : Plan M G} {g : Fin M → Fin q → ℤ} {time : G → Fin M} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
local notation "H" => (Hpar n)
local notation "V" => Valid A n H (digitDepth n) digitRounds good time g c
local notation "C" => (A.cuts H)
def hasPivot (A : Plan M G) (n b : ℕ) := ∃ j : A.P, A.block (Hpar n) j=b

end XYSort.RAM.AllBlocks
end

-- Solutions.ColPermute
section
namespace XYSort.Family
open Finset
variable {M n : ℕ} {P Q : Fin M → IndexPair n}
abbrev Order (D : Family M) := ∀ i, Equiv.Perm (Fin (D.q i))

noncomputable abbrev shuffle (D : Family M) (e : D.Order) : Family M :=
  ⟨D.ℓ,D.m,D.q,D.row,fun i j k => D.F i j (e i k)⟩

end XYSort.Family
end

-- Solutions.SubsetPrecision
section
namespace XYSort.RAM.AllBlocks
open Finset Blocks NormalSolve Filter
open scoped Classical
variable {n M q l : ℕ} {good : Finset (Fin M)} {G : Type} [Fintype G]
    {A : Plan M G} {g : Fin M → Fin q → ℤ} {time : G → Fin M} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
noncomputable def bits (F : Family M) (n : ℕ) (y : F.Tape n) (i : Fin F.ℓ) :=
  minorBits n (minorRatio (F.sampled y i))

noncomputable abbrev plain (n : ℕ) (A : Plan M G) (c : Fin M → G → ℤ)
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l) : Family M :=
  ⟨l,R.m,fun i => (A.cols (Hpar n) digitRounds (R.id i)).card,
    R.row,fun i j => A.matrix (Hpar n) digitRounds (R.id i) c (R.row i j)⟩

end XYSort.RAM.AllBlocks
end

-- Solutions.CutActive
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N j : ℕ} {s a z : Data} {S : Finset (Fin M)} {b : Fin M → ℕ}
def actInit : List Prim :=
  [.bin 3 .mul 0 0,.bin 3 .mul 3 3,.bin 3 .mul 3 0,.const 22 239,.bin 22 .mul 22 3,
   .const 23 240,.bin 23 .mul 23 3,.const 24 241,.bin 24 .mul 24 3,
   .const 25 200,.bin 25 .mul 25 3,.const 38 0,.const 2 1]

def actRead : List Prim := [.bin 3 .sub 2 1,.bin 4 .add 22 3,.load 4 4]

def actWrite : List Prim := [.bin 5 .add 23 38,.bin 6 .add 24 3,.bin 7 .add 25 38,
  .bin 38 .add 38 1,.store 5 3,.store 6 38,.store 7 4]

def actOp := Cmd.seq (straight actRead) (.ifLE 4 9 .skip (straight actWrite))

def act := Cmd.seq (straight actInit) (rangeLoop 2 36 1 actOp)

end XYSort.RAM.Cut
end

-- Solutions.CutArrange
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M : ℕ} {s : Data} {good : Finset (Fin M)} {G : Type} {B : Plan M G}
def arrange := Cmd.seq (straight setup) (.seq boundaries (.seq numbers (.seq pack act)))

end XYSort.RAM.Cut
end

-- Solutions.BinRead
section
namespace XYSort.RAM.Bins
open MS
variable {M n m : ℕ} {e : Fin m → Fin M} {P : Program} {s z : Data} {U V : Fin M → Cell n}
    {tag : Fin M → Fin (matchingCount n)}
def setup : List Prim := [
  .bin 25 .mul 0 0,.bin 14 .mul 25 0,.bin 26 .mul 14 25,
  .bin 25 .add 25 25,.bin 12 .add 1 25,.bin 13 .add 12 25,.const 16 stride,
  .const 15 214,.bin 15 .mul 15 26,
  .const 17 217,.bin 17 .mul 17 26,
  .const 18 218,.bin 18 .mul 18 26,
  .const 19 219,.bin 19 .mul 19 26,
  .const 20 220,.bin 20 .mul 20 26,
  .const 21 221,.bin 21 .mul 21 26,
  .const 22 222,.bin 22 .mul 22 26,
  .const 23 223,.bin 23 .mul 23 26,
  .const 24 1,.const 36 0]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def lookup : List Prim := [
  .bin 25 .sub 24 1,.bin 26 .add 18 25,.load 26 26,
  .bin 26 .add 14 26,.load 26 26,.bin 27 .add 12 26,.load 27 27,
  .bin 26 .add 13 26,.load 26 26,.bin 27 .add 13 27,.load 27 27,
  .bin 28 .mul 16 25,.bin 28 .add 15 28,.bin 29 .add 19 25,.bin 30 .add 28 1]

def storeRec : List Prim := [.store 29 28,.store 28 27,.store 30 26]

def recordStep : Cmd := .seq (straight lookup) (straight storeRec)

def build : Cmd := rangeLoop 24 35 1 recordStep

end XYSort.RAM.Bins
end

-- Solutions.BinTest
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n} {ε : ℝ}
def fetch : List Prim := [.bin 25 .sub 24 1,.bin 10 .add 19 25,.load 10 10]

def newBin : List Prim := [.bin 36 .add 36 1,.bin 11 .add 10 9,.bin 26 .add 25 9]

def compare : Cmd := .seq Paths.within (.ifLE 7 9 .skip (straight newBin))

def choose : Cmd := .ifLE 36 9 (straight newBin) compare

def queryTime := Paths.time Paths.doubleGap.pos Paths.doubleGap.neg

end XYSort.RAM.Bins
end

-- Solutions.BinEmit
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n} {ε : ℝ}
def put : List Prim := [.bin 27 .sub 36 1,.bin 28 .add 20 25,.bin 29 .add 21 27,.bin 30 .add 22 27,
  .store 28 27,.store 29 26,.store 30 24]

def binStep := Cmd.seq (straight fetch) (.seq choose (straight put))

def binLoop := rangeLoop 24 35 1 binStep

end XYSort.RAM.Bins
end

-- Solutions.BinTimeline
section
namespace XYSort.RAM.Bins
open MS Finset
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n} {ε : ℝ}
def readTime : List Prim := [.bin 26 .sub 24 1,.bin 27 .add 23 26,.bin 26 .add 17 26,.load 26 26]

def update : List Prim := [.bin 26 .sub 26 1,.bin 25 .add 20 26,.load 25 25]

def select : Cmd := .ifLE 26 9 .skip (straight update)

def timeStep := Cmd.seq (straight readTime) (.seq select (.store 27 25))

def timeline := Cmd.seq (straight [.const 24 1,.const 25 0]) (rangeLoop 24 34 1 timeStep)

end XYSort.RAM.Bins
end

-- Solutions.BinMachine
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ} {s z : Data}
    {U V : Fin M → Cell n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
def cmd := Cmd.seq (straight setup) (.seq build (.seq (.seq (.const 24 1) binLoop) timeline))

def cost := queryTime+100

end XYSort.RAM.Bins
end

-- Solutions.DigitVote
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt
variable {n m t : ℕ} {X Y : Fin n → ℝ} {P : Program} {s z u : Data}
structure Context (P : Program) (X Y : Fin n → ℝ) (m t : ℕ) where
  U : Fin m → Cell n
  V : Fin m → Cell n
  addr : Fin m → ℕ
  rep : ℕ → Fin m → Fin m
  ε : ℝ
  positive : ∀ i, 0 < addr i
  hn : 3 ≤ n
  cap : queryArity*n^2 < radix P n
  pert : Perturbation X Y queryArity ε
  ht : t < digitRounds

namespace Context
variable (C : Context P X Y m t)
end Context
def setThree (x y w : ℕ) : List Prim :=
  [.bin 10 .add x 9,.bin 11 .add y 9,.bin 12 .add w 9]

def vote (t x y w : ℕ) := Cmd.seq (straight (setThree x y w)) (midpoint t)

def queryCost (t : ℕ) := 3+time (digitCode t).neg (digitCode t).pos

def better (hi : Bool) (a b : ℝ) := if hi then a<b else b<a

def contest (t : ℕ) (hi : Bool) := if hi then vote t 14 13 13 else vote t 13 14 14

end XYSort.RAM.Paths
end

-- Solutions.DigitPeak
section
namespace XYSort.RAM.Paths
open MS
variable {n m t : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {S : Set (Fin m)} {hi : Bool} {v : ℕ}
def copy14 := Cmd.bin 13 .add 14 9

def takeCandidate (t : ℕ) (hi : Bool) := Cmd.ifLE 13 9 copy14
  (.seq (contest t hi) (.ifLE 7 9 copy14 .skip))

end XYSort.RAM.Paths
end

-- Solutions.DigitRange
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f : Fin m → ℕ} {hi : Bool} {i : Fin m}
def hitOnly (body : Cmd) := Cmd.seq (.load 8 18)
    (.ifLE 8 16 (.ifLE 16 8 body .skip) .skip)

def getPtr := Cmd.seq (.bin 14 .add 18 17) (.load 14 14)

def peakStep (t : ℕ) (hi : Bool) := hitOnly (.seq getPtr (takeCandidate t hi))

end XYSort.RAM.Paths
end

-- Solutions.DigitScan
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f : Fin m → ℕ} {hi : Bool}
def peakLoop (t : ℕ) (hi : Bool) := rangeLoop 18 19 1 (peakStep t hi)

end XYSort.RAM.Paths
end

-- Solutions.DigitLimits
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f : Fin m → ℕ}
def reset (t : ℕ) (hi : Bool) :=
  Cmd.seq (.bin 18 .add 20 9) (.seq (.const 13 0) (peakLoop t hi))

def limits (t : ℕ) :=
  Cmd.seq (reset t false) (.seq (.bin 15 .add 13 9) (reset t true))

end XYSort.RAM.Paths
end

-- Solutions.DigitChild
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k K : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f : Fin m → ℕ} {i : Fin m}
def branchCmd (t : ℕ) :=
  Cmd.ifLE 21 16 (.bin 8 .add 15 9)
    (.seq (vote t 14 15 13) (.seq (.bin 8 .add 16 16)
      (.ifLE 7 9 (.bin 8 .add 8 1) .skip)))

end XYSort.RAM.Paths
end

-- Solutions.DigitEdit
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k K : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f g : Fin m → ℕ} {i : Fin m}
def editStep (t : ℕ) := hitOnly (.seq getPtr (.seq (branchCmd t) (.store 18 8)))

end XYSort.RAM.Paths
end

-- Solutions.DigitSweep
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k K : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f g : Fin m → ℕ} {i : Fin m}
def sweep (t : ℕ) := Cmd.seq (.bin 18 .add 20 9) (rangeLoop 18 19 1 (editStep t))

def node (t : ℕ) := Cmd.seq (limits t) (sweep t)

end XYSort.RAM.Paths
end

-- Solutions.BinDepth
section
namespace XYSort.RAM.Bins
open MS
set_option exponentiation.threshold 1100
variable {n M m : ℕ} {P : Program} {s z : Data}
def depthStart : List Prim :=
  [.bin 6 .mul 6 6,.bin 6 .sub 6 1,.const 37 1,.const 38 1]

def double : Cmd := .bin 37 .add 37 37

def depth := Cmd.seq Request.root (.seq (straight depthStart) (.whileLE 37 6 double))

end XYSort.RAM.Bins
end

-- Solutions.BinSlice
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt Finset
variable {M n m : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ} {s z : Data}
    {U V : Fin M → Cell n}
namespace Layout
variable (L : Layout e δ)
def len (b : ℕ) := L.lo (b+1)-L.lo b

theorem endpoint (b : Fin L.N) : L.lo b.val+L.len b.val=L.lo (b.val+1) :=
  Nat.add_sub_of_le (L.at_lo _ b.isLt).le

def rank (b : Fin L.N) (i : Fin (L.len b.val)) : Fin m :=
  ⟨L.lo b.val+i.val,(Nat.add_lt_add_left i.isLt _).trans_le ((L.endpoint b).trans_le (L.bound _))⟩

def atTime (b : Fin L.N) (i : Fin (L.len b.val)) := e (L.rank b i)

theorem at_bin (b : Fin L.N) (i : Fin (L.len b.val)) : L.bin (L.atTime b i)=b.val := by
  have low := (L.upto b.val (L.rank b i)).mp (Nat.le_add_right _ _)
  have high : (L.rank b i).val<L.lo (b.val+1) := by
    rw [←L.endpoint b]
    exact Nat.add_lt_add_left i.isLt _
  have hi : ¬b.val+1 ≤ L.bin (L.atTime b i) := fun g => high.not_ge ((L.upto _ _).mpr g)
  exact le_antisymm (by omega) low

end Layout
def BinDigits (n : ℕ) (s : Data) (L : Layout e δ) (b : Fin L.N) :=
  ∃ rep : ℕ → Fin (L.len b.val) → Fin (L.len b.val),
    (∀ t<digitRounds, ∀ i,
      s.mem (record n (L.rank b i).val+(2+t))=record n (L.rank b (rep t i)).val) ∧
    (∀ t<digitRounds,(univ.image (rep t)).card ≤ min (L.len b.val) (2^digitDepth n)) ∧
    ∀ i, 0 ≤ residual (δ ∘ L.atTime b) rep digitRounds i ∧
      residual (δ ∘ L.atTime b) rep digitRounds i ≤ L.μ b.val/(2^digitDepth n)^digitRounds

end XYSort.RAM.Bins
end

-- Solutions.BinLocal
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {s z : Data} {U V : Fin M → Cell n}
def sliceOps : List Prim := [
  .bin 2 .sub 38 1,.bin 3 .mul 0 0,.bin 3 .mul 3 3,.bin 3 .mul 3 0,.const 20 225,.bin 20 .mul 20 3,
  .const 4 221,.bin 4 .mul 4 3,.bin 4 .add 4 2,.load 4 4,
  .const 5 222,.bin 5 .mul 5 3,.bin 5 .add 5 2,.load 5 5,
  .bin 17 .sub 5 4,.const 11 stride,.bin 10 .mul 11 4,.const 6 214,.bin 6 .mul 6 3,
  .bin 10 .add 6 10,.bin 12 .add 20 17,.bin 21 .add 37 9,.const 15 1]

end XYSort.RAM.Bins
end

-- Solutions.BinPointers
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m a l : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {s z : Data} {U V : Fin M → Cell n}
def pointers : List Prim :=
  [.bin 2 .sub 15 1,.bin 3 .add 12 2,.bin 2 .mul 11 2,.bin 2 .add 10 2,.store 3 2]

def locate := rangeLoop 15 17 1 (straight pointers)

def binSetupSequence := Cmd.seq (straight sliceOps) locate

end XYSort.RAM.Bins
end

-- Solutions.BinChoice
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m : ℕ}
abbrev DigitChoice := ∀ m : ℕ, ℕ → (Fin m → ℝ) → ℕ → Fin m → Fin m

end XYSort.RAM.Paths
namespace XYSort.RAM.Bins
open MS GapQueries Endpt Finset
variable {M n m : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ} {s z : Data}
    {pick : Paths.DigitChoice}
def picked (pick : Paths.DigitChoice) (n : ℕ) (L : Layout e δ) (b : Fin L.N) :=
  pick _ (digitDepth n) (δ ∘ L.atTime b)

end XYSort.RAM.Bins
end

-- Solutions.BinOne
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {pick : Paths.DigitChoice} {M n m d : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {s z : Data} {U V : Fin M → Cell n} {ε : ℝ} {body : Cmd}
def inside (body : Cmd) := Cmd.seq binSetupSequence body

end XYSort.RAM.Bins
end

-- Solutions.BinDigits
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt Finset
set_option exponentiation.threshold 1100
variable {pick : Paths.DigitChoice} {M n m d : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {s z : Data} {U V : Fin M → Cell n} {ε : ℝ} {body : Cmd}
def digits (body : Cmd) := Cmd.seq depth (rangeLoop 38 36 1 (inside body))

def digitsCost (d : ℕ) := 5000+28*d

def Boundary (n : ℕ) (z : Data) (L : Layout e δ) :=
  IndexAt z n L ∧ (∀ t, z.mem (223*n^5+t.val)=L.bin t) ∧
    (∀ i : Fin m, z.mem (219*n^5+i.val)=record n i.val)

end XYSort.RAM.Bins
end

-- Solutions.BinPipeline
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt Finset
set_option exponentiation.threshold 1100
variable {pick : Paths.DigitChoice} {M n d : ℕ} {G J : Finset (Fin M)}
    {U V : Fin M → Cell n} {ε : ℝ} {body : Cmd} {tag : Fin M → Fin (matchingCount n)}
def pipeline (body : Cmd) := Cmd.seq compact (.seq cmd (digits body))

def pipelineCost (d : ℕ) := 40+cost+digitsCost d

abbrev enumTimes (F : Finset (Fin M)) : Fin F.card → Fin M := F.orderEmbOfFin rfl

structure Built (n : ℕ) (z : Data) {F : Finset (Fin M)} {δ : Fin M → ℝ}
    (L : Layout (enumTimes F) δ) : Prop where
  count : z.reg 35=F.card
  list : ListAt z n (enumTimes F)
  boundary : Boundary n z L
  digits : ∀ b, BinDigits n z L b

end XYSort.RAM.Bins
end

-- Solutions.BinIndex
section
namespace XYSort.RAM.Bins
open Blocks Finset
variable {n M : ℕ} {F : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
namespace Layout
variable (L : Layout (enumTimes F) δ)
abbrev sizes (b : Fin L.N) := L.len b.val

def entry (x : Listed L.sizes) : F :=
  ⟨L.atTime x.1 x.2, F.orderEmbOfFin_mem rfl _⟩

theorem at_rank (i : Fin F.card) :
    ∃ x : Listed L.sizes, L.rank x.1 x.2=i := by
  let b : Fin L.N := ⟨L.idx i,L.lt i⟩
  have lo := L.idx_le i
  have hi := L.lt_next i
  let j : Fin (L.len b.val) := ⟨i.val-L.lo b.val, by unfold len; dsimp [b];omega⟩
  exact ⟨⟨b,j⟩,Fin.ext (Nat.add_sub_of_le lo)⟩

theorem entry_bijective : Function.Bijective L.entry := by
  constructor
  · rintro ⟨a,i⟩ ⟨b,j⟩ h
    have eq : L.atTime a i = L.atTime b j := congrArg Subtype.val h
    have hab : a=b := Fin.ext ((L.at_bin a i).symm.trans
      ((congrArg L.bin eq).trans (L.at_bin b j)))
    subst b
    have r : L.rank a i = L.rank a j := (F.orderEmbOfFin rfl).injective eq
    have ij : i=j := Fin.ext (Nat.add_left_cancel (congrArg Fin.val r))
    subst j
    rfl
  · intro i
    have hi : i.val ∈ Set.range (F.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin];exact i.property
    obtain ⟨j,hj⟩ := hi
    obtain ⟨x,hx⟩ := L.at_rank j
    exact ⟨x,Subtype.ext ((congrArg (F.orderEmbOfFin rfl) hx).trans hj)⟩

noncomputable def coord : Listed L.sizes ≃ F := Equiv.ofBijective L.entry L.entry_bijective

end Layout
structure Reps (n : ℕ) (s : Data) (L : Layout (enumTimes F) δ)
    (rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)) : Prop where
  pointer : ∀ b t, t<digitRounds → ∀ i,
    s.mem (record n (L.rank b i).val+(2+t))=record n (L.rank b (rep b t i)).val
  count : ∀ b t, t<digitRounds → (univ.image (rep b t)).card ≤ min (L.sizes b) (2^digitDepth n)
  error : ∀ b i, 0 ≤ residual (δ ∘ L.atTime b) (rep b) digitRounds i ∧
      residual (δ ∘ L.atTime b) (rep b) digitRounds i ≤ L.μ b.val/(2^digitDepth n)^digitRounds

end XYSort.RAM.Bins
end

-- Solutions.BinValid
section
namespace XYSort.RAM.Bins
open Blocks Finset
variable {n q M : ℕ} {F good J : Finset (Fin M)} {δ : Fin M → ℝ}
    {g : Fin M → Fin q → ℤ} {c : Fin M → F → ℤ} {u : Fin q → ℝ}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {s z : Data}
noncomputable def plan (L : Layout (enumTimes F) δ) (α : Fin M → Fin M → ℚ) (w : J → ℕ)
    (rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)) (r : ℕ) : Plan M F :=
  ⟨J,α,L.N,L.bin,L.sizes,L.coord,w,rep,r⟩

end XYSort.RAM.Bins
end

-- Solutions.ColKeys
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
open scoped Classical
structure Events (M m N : ℕ) where
  time : Fin m → Fin M
  pivot : Finset (Fin M)
  cell : Fin m → ℕ → Fin m
  bin : Fin m → ℕ
  valid : ∀ i, bin i < N
  same : ∀ i d, d < digitRounds → bin (cell i d)=bin i
  block : ℕ → ℕ
  low : ∀ b, block b ≤ b

namespace Events
variable {M m N n R : ℕ}
abbrev Key (m : ℕ) := Fin m × Fin 2501

def seen (n : ℕ) (x : Key m) := 30*n^5+(Bins.record n x.1.val+(x.2.val+1))

def blockCount (n i : ℕ) := 246*n^5+i

end Events
end XYSort.RAM.Cut
end

-- Solutions.ColSetup
section
namespace XYSort.RAM.Cut.Events
open MS Finset Blocks
variable {n M m N : ℕ} {s z : Data} {E : Events M m N}
def prepare : List Prim :=
  [.bin 3 .mul 0 0,.bin 3 .mul 3 3,.bin 3 .mul 3 0,
   .const 22 219,.bin 22 .mul 22 3,.const 23 218,.bin 23 .mul 23 3,
   .const 24 220,.bin 24 .mul 24 3,.const 25 28,.bin 25 .mul 25 3,
   .const 26 243,.bin 26 .mul 26 3,.const 27 30,.bin 27 .mul 27 3,
   .const 28 245,.bin 28 .mul 28 3,.const 29 246,.bin 29 .mul 29 3,
   .const 30 2501,.bin 31 .mul 35 30]

end XYSort.RAM.Cut.Events
end

-- Solutions.ColFetch
section
namespace XYSort.RAM.Cut.Events
open MS Finset Blocks
variable {n M m N : ℕ} {s z : Data} {E : Events M m N}
def fetchOps : List Prim := [.bin 3 .sub 2 1,.bin 4 .div 3 30,.bin 5 .rem 3 30,.bin 6 .add 5 1,
  .bin 7 .add 22 4,.load 7 7,.bin 8 .add 23 4,.load 8 8,.bin 8 .add 25 8,.load 8 8]

def chaseOps : List Prim := [.bin 7 .add 7 6,.load 7 7,.const 8 1]

def fetch : Cmd := .seq (straight fetchOps) (.ifLE 5 9 .skip (straight chaseOps))

end XYSort.RAM.Cut.Events
end

-- Solutions.ColBump
section
namespace XYSort.RAM.Cut.Events
open MS Finset Blocks
variable {n M m N : ℕ} {s a z : Data} {E : Events M m N}
  {S : Finset (Key m)}
def lookup : List Prim := [.bin 10 .add 7 6,.bin 10 .add 27 10,.load 11 10,
   .bin 12 .add 24 4,.load 12 12,.bin 13 .add 26 12,.load 13 13,.bin 12 .add 28 12,.bin 13 .add 29 13]

def bump : List Prim := [.load 14 12,.load 15 13,.bin 14 .add 14 1,.bin 15 .add 15 1,
   .store 12 14,.store 13 15,.store 10 15]

def visit : Cmd := .seq (straight lookup) (.ifLE 11 9 (straight bump) .skip)

end XYSort.RAM.Cut.Events
end

-- Solutions.ColScan
section
namespace XYSort.RAM.Cut.Events
open MS Finset Blocks
open scoped Classical
variable {n M m N : ℕ} {s a z : Data} {E : Events M m N}
def process : Cmd := .seq fetch (.ifLE 8 9 .skip visit)

def scan : Cmd := .seq (straight prepare) (each 31 process)

end XYSort.RAM.Cut.Events
end

-- Solutions.ColNames
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n R : ℕ} {F J : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    (L : Bins.Layout (Bins.enumTimes F) δ)
    (rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b))
theorem rank_inj (x y : Listed L.sizes)
    (h : L.rank x.1 x.2=L.rank y.1 y.2) : x=y :=
  L.entry_bijective.1 (Subtype.ext (congrArg (Bins.enumTimes F) h))

noncomputable def back (i : Fin F.card) : Listed L.sizes := (L.at_rank i).choose

theorem back_rank (b : Fin L.N) (i : Fin (L.sizes b)) : back L (L.rank b i)=⟨b,i⟩ :=
  rank_inj L _ _ (L.at_rank _).choose_spec

noncomputable def cell (i : Fin F.card) (t : ℕ) :=
  let x := back L i
  L.rank x.1 (rep x.1 t x.2)

theorem cell_rank (b : Fin L.N) (i : Fin (L.sizes b)) (t : ℕ) :
    cell L rep (L.rank b i) t=L.rank b (rep b t i) := by
  unfold cell;rw [back_rank]

theorem same (i : Fin F.card) (t : ℕ) : L.idx (cell L rep i t)=L.idx i := by
  obtain ⟨⟨b,j⟩,rfl⟩ := L.at_rank i
  rw [cell_rank]
  exact (L.at_bin b _).trans (L.at_bin b _).symm

noncomputable def event (J : Finset (Fin M)) (C : Finset ℕ) : Events M F.card L.N where
  time := Bins.enumTimes F
  pivot := J
  cell := cell L rep
  bin := L.idx
  valid := L.lt
  same := fun i d _ => same L rep i d
  block := blockNo C
  low := number_bound C

variable (sub : J⊆F)
include sub in
theorem indexed (j : J) : ∃ i, Bins.enumTimes F i=j.val := by
  have h : j.val∈Bins.listed (Bins.enumTimes F) := by rw [Bins.listed_eq];exact sub j.property
  obtain ⟨i,_,e⟩ := mem_image.mp h
  exact ⟨i,e⟩

noncomputable def pidx (sub : J⊆F) (j : J) := (indexed sub j).choose

def slot (r : ℕ) : Fin 2501 := ⟨(r+1)%2501,Nat.mod_lt _ (by decide)⟩

abbrev Col (J : Finset (Fin M)) := J ⊕ (Σ b : Fin L.N, ℕ × Fin (L.sizes b))

noncomputable def name (sub : J⊆F) : Col L J → Key F.card
  | .inl j => (pidx sub j,0)
  | .inr x => (L.rank x.1 x.2.2,slot x.2.1)

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColCount
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n R b : ℕ} {F J : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
    (sub : J⊆F)
set_option maxRecDepth 5000
set_option linter.constructorNameAsVariable false
noncomputable def allCols (L : Bins.Layout (Bins.enumTimes F) δ)
    (rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)) (J : Finset (Fin M)) (C : Finset ℕ)
    (b : ℕ) : Finset (Col L J) :=
  (univ.filter (fun j : J => blockNo C (L.bin j)=b)).image Sum.inl ∪
    (univ.filter (fun i : Fin L.N => blockNo C i.val=b)).biUnion (fun i =>
      (Finset.range digitRounds).biUnion (fun t => (univ.image (rep i t)).image
        (fun x => Sum.inr ⟨i,t,x⟩)))

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColCopy
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
variable {n M m N k : ℕ} {s a z : Data} {id : Fin k → ℕ} {f : ℕ → ℕ}
def destination (n i : ℕ) := 200*n^5+n^2+i

def prepare : List Prim := [.bin 3 .mul 0 0,.bin 4 .mul 3 3,.bin 4 .mul 4 0,
  .const 22 240,.bin 22 .mul 22 4,.const 23 246,.bin 23 .mul 23 4,
  .const 24 200,.bin 24 .mul 24 4,.bin 24 .add 24 3]

def copyOp : List Prim := [.bin 3 .sub 2 1,.bin 4 .add 22 3,.load 4 4,
  .bin 4 .add 23 4,.load 4 4,.bin 3 .add 24 3,.store 3 4]

def copy : Cmd := .seq (straight prepare) (each 38 (straight copyOp))

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColActive
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {n M m N k R : ℕ} {s a z : Data} {E : Events M m N}
    {S : Finset (Fin M)} {b : Fin M → ℕ} {D : RowPartition S b k}
def scanActive := Cmd.seq Events.scan copy

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColMachine
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n R : ℕ} {F J good : Finset (Fin M)} {δ : Fin M → ℝ} {s z : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
local notation "B" => (Bins.plan L α w rep r)
local notation "E" => (event L rep J (Plan.cuts B (Hpar n)))
def command := Cmd.seq arrange scanActive

structure Tables (n : ℕ) (s : Data) {G : Type} (A : Plan M G) (good : Finset (Fin M)) : Prop where
  ends : ∀ i<A.N, s.mem (localEnd n i)=blockOf A.N (A.cuts (Hpar n)) i
  ids : ∀ i<A.N, s.mem (numberAddr n i)=blockNo (A.cuts (Hpar n)) i
  blockSize : ∀ b<A.N, s.mem (blockCount n b)=(A.cols (Hpar n) digitRounds b).card
  parts : ∃ k, ∃ D : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k,
    PartitionAt s n D ∧ (∀ i, D.id i<A.N) ∧
      ∀ i, s.mem (destination n i.val)=(A.cols (Hpar n) digitRounds (D.id i)).card

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColOrder
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n : ℕ} {F J : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
local notation "B" => (Bins.plan L α w rep r)
local notation "C" => (Plan.cuts B (Hpar n))
local notation "E" => (event L rep J C)
abbrev Order {G : Type} (A : Plan M G) (n : ℕ) :=
  ∀ b, (A.cols (Hpar n) digitRounds b) ≃ Fin (A.cols (Hpar n) digitRounds b).card

def pivotAddress (n i : ℕ) := 30*n^5+(Bins.record n i+1)

def repAddress (n i t : ℕ) := 30*n^5+(Bins.record n i+(2+t))

local notation "Cols" => (allCols L rep J C)
def Numbered (n : ℕ) (s : Data) (L : Bins.Layout (Bins.enumTimes F) δ)
    (sub : J⊆F) {α : Fin M → Fin M → ℚ} {w : J → ℕ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)} {r : ℕ}
    (e : Order (Bins.plan L α w rep r) n) :=
  ∀ b, ∀ x : ((Bins.plan L α w rep r).cols (Hpar n) digitRounds b),
    s.mem (seen n (name L sub x.val))=(e b x).val+1

end XYSort.RAM.Cut.Columns
end

-- Solutions.BlockDrawSetup
section
namespace XYSort.RAM.BlockDraw
open MS
variable {n : ℕ} {s : Data}
def setupOps : List Prim :=
  [.bin 24 .mul 5 5,.bin 2 .mul 0 0,.bin 3 .mul 2 2,.bin 4 .mul 3 0,
   .const 5 200,.bin 23 .mul 5 4,.bin 22 .add 23 2,.const 5 201,.bin 21 .mul 5 4,
   .bin 20 .add 21 2,.bin 18 .add 20 2,.const 5 3,.bin 5 .mul 5 2,.const 6 4,
   .bin 5 .div 5 6,.bin 19 .add 3 5,.const 16 0,.const 17 1]

def init := Cmd.seq Request.root (.seq (.bin 25 .add 6 9)
  (.seq Request.denCmd (.seq Request.logCmd (straight setupOps))))

end XYSort.RAM.BlockDraw
end

-- Solutions.BlockDrawLoop
section
namespace XYSort.RAM.BlockDraw
open Finset MS
variable {n M : ℕ} {F : Family M} {s z : Data}
def drawOps : List Prim :=
  [.bin 2 .sub 13 1,.bin 2 .add 16 2,.bin 3 .add 19 2,.load 3 3,
   .bin 3 .rem 3 15,.bin 2 .add 18 2,.store 2 3]

def draws := rangeLoop 13 14 1 (straight drawOps)

end XYSort.RAM.BlockDraw
end

-- Solutions.BlockDrawRow
section
namespace XYSort.RAM.BlockDraw
open Finset MS
variable {n M : ℕ} {F : Family M} {s z : Data}
def prepare : List Prim :=
  [.bin 2 .sub 17 1,.bin 3 .add 23 2,.load 15 3,.bin 3 .add 22 2,.load 14 3,
   .bin 14 .mul 14 25,.bin 14 .mul 14 24,
   .bin 3 .add 21 2,.bin 4 .add 18 16,.store 3 4,
   .bin 3 .add 20 2,.store 3 14,.const 13 1]

def row := Cmd.seq (straight prepare) (.seq draws (.bin 16 .add 16 14))

end XYSort.RAM.BlockDraw
end

-- Solutions.BlockDraw
section
namespace XYSort.RAM.BlockDraw
open MS Finset
set_option exponentiation.threshold 1100
variable {n M : ℕ} {F : Family M} {s z : Data}
def sample := Cmd.seq init (rangeLoop 17 38 1 row)

end XYSort.RAM.BlockDraw
end

-- Solutions.ColFamily
section
namespace XYSort.RAM.Cut.Columns
open Finset Blocks Signed Filter
variable {n M k : ℕ} {P Q : Fin M → IndexPair n} {good : Finset (Fin M)} {G : Finset (Fin M)}
noncomputable def family {I : Type} (n : ℕ) (A : Plan M I) (c : Fin M → I → ℤ)
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k) : Family M :=
  ⟨k,R.m,fun i => (A.cols (Hpar n) digitRounds (R.id i)).card,
    R.row,fun i j => A.matrix (Hpar n) digitRounds (R.id i) c (R.row i j)⟩

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColPhysical
section
namespace XYSort.RAM.Cut.Columns
open Blocks MS Finset Filter
variable {M k : ℕ} {G : Type} {good : Finset (Fin M)}
    (n : ℕ) (A : Plan M G) (c : Fin M → G → ℤ)
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k)
    (e : Order A n)
noncomputable def perm : (family n A c R).Order :=
  fun i => (e (R.id i)).symm.trans (A.index (Hpar n) digitRounds (R.id i))

noncomputable abbrev physical := (family n A c R).shuffle (perm n A c R e)

end XYSort.RAM.Cut.Columns
end

-- Solutions.PColData
section
namespace XYSort.RAM.PCols
open MS BlockDraw Finset Cut
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
def mark (n x : ℕ) := 260*n^5+x

def col (n i : ℕ) := 261*n^5+i

def block (n i : ℕ) := 262*n^5+i

def dir (n i : ℕ) := 263*n^5+i

def listAddr (n j : ℕ) := 265*n^5+j

def Marked (s : Data) (D : Model n M k) :=
  (∀ x<n^2, s.mem (mark n x) = if ∃ j, D.block j=x then 1 else 0) ∧
  (∀ j : Fin k, s.mem (col n j.val)=D.column j+1 ∧ s.mem (block n j.val)=D.block j)

structure Ready (s : Data) (D : Model n M k) : Prop where
  marked : Marked s D
  offsets : ∀ i : Fin D.F.ℓ, s.mem (dir n i.val)=if ∃ j, D.block j=D.id i then 1+D.off i.val else 0
  times : ∀ t : Fin D.total, s.mem (listAddr n t.val)=(D.time t).val

end XYSort.RAM.PCols
end

-- Solutions.GramPrefix
section
namespace XYSort.RAM.Gram
variable {M k q : ℕ}
def delta (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) (i : ℕ) (hi : i≤k) : ℤ :=
  (Matrix.of fun a b : Fin i =>
    ∑ j, g (e (Fin.castLE hi a)) j * g (e (Fin.castLE hi b)) j).det

def bits (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) (i : ℕ) (hi : i≤k) :=
  Nat.log 2 (delta g e i hi).toNat

end XYSort.RAM.Gram
end

-- Solutions.GramChron
section
namespace XYSort.RAM.Gram
open Blocks Finset Matrix InnerProductSpace
variable {M k q : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def euclid (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) (i : Fin k) :=
  PivotBasis.euclid q (ratRows g (e i))

end XYSort.RAM.Gram
end

-- Solutions.GramBits
section
namespace XYSort.RAM.Gram
open Blocks Finset Matrix InnerProductSpace
variable {M k q n : ℕ} {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
def weight (n : ℕ) (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) (i : Fin k) :=
  (10*ell n+6+bits g e i.val i.isLt.le-bits g e (i.val+1) i.isLt)/2

end XYSort.RAM.Gram
end

-- Solutions.GramBudget
section
namespace XYSort.RAM.Gram
open Blocks Finset InnerProductSpace
variable {M k q n : ℕ} {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    {good J : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
def weights (n : ℕ) (g : Fin M → Fin q → ℤ) (J : Finset (Fin M)) (i : J) :=
  weight n g (J.orderEmbOfFin rfl) ((J.orderIsoOfFin rfl).symm i)

end XYSort.RAM.Gram
end

-- Solutions.PColCount
section
namespace XYSort.RAM.PCols
open Blocks Finset BlockDraw
open scoped Classical
variable {M k n q : ℕ} {G : Type} [Fintype G] {A : Plan M G}
  {g : Fin M → Fin q → ℤ} {good : Finset (Fin M)} {time : G → Fin M} {c : Fin M → G → ℤ}
def liveLimit (n q : ℕ) :=
  (q+((9*(q*(5*ell n+3)))*Hpar n)*(digitRounds*2^digitDepth n))*Hpar n*(ell n)^2

end XYSort.RAM.PCols
end

-- Solutions.PColModel
section
namespace XYSort.RAM.PCols
open Finset BlockDraw Cut Cut.Columns Blocks
open scoped Classical
variable {n M k q : ℕ} {G : Type} {good : Finset (Fin M)}
    {A : Plan M G} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
    {e : Order A n} {y : (physical n A c R e).Tape n}
    {rank : A.P → ℕ}
def pkey (n : ℕ) (A : Plan M G) (j : A.P) :
    A.cols (Hpar n) digitRounds (A.block (Hpar n) j) :=
  ⟨Sum.inl j,mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩))⟩

noncomputable def model (n : ℕ) (A : Plan M G) (c : Fin M → G → ℤ)
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k)
    (e : Order A n) (y : (physical n A c R e).Tape n) (rank : A.P → ℕ) : Model n M A.P.card :=
  ⟨physical n A c R e,y,R.id,A.P.orderEmbOfFin rfl,
   fun j => A.bin (A.P.orderEmbOfFin rfl j),
   fun j => A.block (Hpar n) (A.P.orderEmbOfFin rfl j),
   fun j => rank (A.P.orderIsoOfFin rfl j),
   fun j => (e _ (pkey n A (A.P.orderIsoOfFin rfl j))).val⟩

end XYSort.RAM.PCols
end

-- Solutions.SignedAdd
section
namespace XYSort.RAM.FP
open MS DV
def addInit : List Prim := [.const 2 0,.bin 3 .sub 35 1,.const 4 2]

def addOps : List Prim :=
  [.bin 5 .add 39 2,.load 5 5,.bin 6 .add 45 2,.load 6 6,
   .bin 5 .add 5 6,.bin 5 .add 5 37,.bin 6 .rem 5 4,
   .bin 37 .div 5 4,.bin 5 .add 46 2,.store 5 6]

def addition : Cmd := .seq (straight addInit) (rangeLoop 2 3 1 (straight addOps))

end XYSort.RAM.FP
end

-- Solutions.SignedRound
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {n p a b e c k : ℕ} {s : Data} {x y : ℤ}
def arith (sub : Bool) := Cmd.seq (.const 37 0) (if sub then subtract else addition)

variable (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
def truncateOps : List Prim :=
  [.bin 39 .add 39 36,.load 37 39,.bin 39 .add 39 1]

def truncate := Cmd.seq (straight truncateOps) addition

end XYSort.RAM.FP
end

-- Solutions.SignedExtend
section
namespace XYSort.RAM.FP
open MS DV
def Fits (p : ℕ) (x : ℤ) := -(2:ℤ)^(p-1) ≤ x ∧ x < 2^(p-1)

variable {n e p k j : ℕ} {x : ℤ} {s z : Data}
def signOps : List Prim :=
  [.bin 5 .add 46 35,.bin 4 .sub 5 1,.load 4 4,.bin 3 .add 5 36,.bin 3 .sub 3 1]

def sign := Cmd.seq (straight signOps) (rangeLoop 5 3 1 (.store 5 4))

end XYSort.RAM.FP
end

-- Solutions.SignedAccumulate
section
namespace XYSort.RAM.FP
open MS DV
def fused := Cmd.seq truncate (.seq (.bin 36 .add 36 1) sign)

end XYSort.RAM.FP
end

-- Solutions.SignedUpdate
section
namespace XYSort.RAM.FP
open MS
inductive Update where
  | add | sub | shift

namespace Update
def op (u : Update) : Cmd :=
  match u with
  | .add => arith false
  | .sub => arith true
  | .shift => fused

end Update
end XYSort.RAM.FP
end

-- Solutions.SignedPack
section
namespace XYSort.RAM.FP
open MS DV
variable {n a p m i : ℕ} {s z : Data}
def packStart : List Prim := [.const 2 0,.bin 3 .sub 73 1]

def packStep : List Prim := [.bin 4 .div 2 72,.bin 4 .mul 4 72,.bin 5 .add 74 2,
  .bin 4 .add 5 4,.load 4 4,.store 5 4]

def pack := Cmd.seq (straight packStart) (rangeLoop 2 3 1 (straight packStep))

end XYSort.RAM.FP
end

-- Solutions.SignedMatrix
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM.Multi Finset
abbrev MatZ (S : Scheme) (d : ℕ) := Matrix (Vec S.n d) (Vec S.n d) ℤ

variable {S : Scheme} {d p m a b o u K n : ℕ} {s z : Data} {A B : MatZ S d}
def product (cmd : Cmd) := Cmd.seq cmd pack

structure Enough (S : Scheme) (K d m r : ℕ) : Prop where
  hk : 2≤K
  hd : 0<d
  hm : 0<m
  size : 4*((2*K)^m)^3+2 < r
  room : S.D^d*scale K^m*(S.n^d*((2*K)^m)^2)<r
  extra : 2*((2*K)^m*(S.n^d*((2*K)^m)^2))+2<r

def productCost (S : Scheme) (K d m : ℕ) := charge S K d m + (2+((6+3)*(S.R^d*K^m)+2))

end XYSort.RAM.FP
end

-- Solutions.SignedRect
section
namespace XYSort.RAM.FP
open XYSort.Fast MS
def Rect {x y : ℕ} (s : Data) (p a r c : ℕ) (A : Matrix (Fin x) (Fin y) ℤ) :=
  ∀ i j, Code s p (a+i.val*r+j.val*c) (A i j)

def rectCost (S : Scheme) (d p : ℕ) := (100*(d+1)+100)*S.R^d*p

end XYSort.RAM.FP
end

-- Solutions.SignedGrid
section
namespace XYSort.RAM.FP
open MS
structure Grid where
  a : ℕ
  r : ℕ
  c : ℕ

namespace Grid
variable {x y n : ℕ} {s z : Data}
def fetch (d r : ℕ) : List Prim := [.bin d .mul 32 (r+1),.bin d .add r d,
  .bin 34 .mul 33 (r+2),.bin d .add d 34]

end Grid
namespace Update
variable {x y q p k : ℕ} {a b e : Grid} {s z : Data}
def indexOps : List Prim := [.bin 32 .div 48 55,.bin 33 .rem 48 55,
  .bin 35 .add 50 9,.bin 36 .add 51 9]

def prepare := Cmd.seq (straight indexOps) (.seq (straight (Grid.fetch 39 56))
  (.seq (straight (Grid.fetch 45 59)) (straight (Grid.fetch 46 62))))

end Update
end XYSort.RAM.FP
end

-- Solutions.PivotGramDot
section
namespace XYSort.RAM.PJ.GP
open Matrix Finset MS Pivot.Project
variable {n q p a b : ℕ} [NeZero p]
def dotOps : List Prim :=
  [.bin 8 .add 11 6,.load 8 8,.bin 10 .add 12 6,.load 10 10,
   .bin 8 .mul 8 10,.bin 4 .add 4 8,.bin 4 .rem 4 23]

def dot := Cmd.seq (straight dotInit) (rangeLoop 6 7 1 (straight dotOps))

def dotTime (q : ℕ) := 3+((7+3)*q+2)

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramRaw
section
namespace XYSort.RAM.PJ.GP
open Matrix Finset MS Pivot.Project
variable {n q p a b k N : ℕ} [NeZero p] {s v : Data}
def addressOps : List Prim :=
  [.bin 11 .div 2 25,.bin 12 .rem 2 25,.bin 11 .mul 11 22,.bin 12 .mul 12 22,
   .bin 11 .add 24 11,.bin 12 .add 24 12]

def gram := tabulate 27 26 (.seq (straight addressOps) dot)

def gramTime (k q : ℕ) := tabTime (k*k) (6+dotTime q)

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramSign
section
namespace XYSort.RAM.PJ.GP
open FP MS
variable {n p Q a c l r b : ℕ} {x : ℤ} {s z : Data}
def readOps : List Prim := [.bin 6 .rem 2 140,.bin 7 .div 2 140,.bin 7 .add 29 7,
  .load 7 7,.bin 10 .add 7 7,.bin 10 .div 10 23]

def invertOps : List Prim := [.bin 8 .sub 23 1,.bin 8 .sub 8 7]

def readCmd := Cmd.seq (straight readOps) (.ifLE 1 10 (straight invertOps) (.bin 8 .add 7 9))

def upperOps : List Prim := [.bin 6 .sub 6 30,.bin 4 .shr 8 6,.bin 4 .add 4 10,
  .const 5 2,.bin 4 .rem 4 5]

def zeros : List Prim := [.const 4 0,.const 4 0,.const 4 0,.const 4 0]

def shiftCmd := Cmd.ifLE 30 6 (straight upperOps) (straight zeros)

def encode := tabulate 27 28 (.seq readCmd shiftCmd)

def encodeTime (L Q : ℕ) := tabTime (L*Q) (9+6)

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramLaunch
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix
variable {n p Q a d b L k q N : ℕ}
def startOps : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.bin 23 .mul 2 2,
   .const 24 24,.bin 24 .mul 24 2,.const 26 25,.bin 26 .mul 26 2,
   .bin 22 .add 81 9,.bin 25 .add 141 9,.bin 27 .mul 141 141]

def launch := Cmd.seq (straight startOps) gram

def launchTime (k q : ℕ) := 11+gramTime k q

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramMarshal
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix
variable {n p Q a d b k q N src len dst shift : ℕ} [NeZero p] {s z : Data}
def marshalOps (src len dst shift : ℕ) : List Prim :=
  [.bin 27 .mul 141 len,.bin 27 .mul 27 140,.bin 28 .add dst 9,
   .bin 29 .add src 9,.bin 30 .add shift 9]

def marshal (src len dst shift : ℕ) := Cmd.seq (straight (marshalOps src len dst shift)) encode

def marshalTime (k q Q : ℕ) := 5+encodeTime (k*q) Q

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramRAM
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix Cross Signed Gap.OpMap
variable {n q M k w b a d : ℕ}
def build := Cmd.seq rawP (.seq launch (.seq (marshal 24 81 143 9) (marshal 26 141 144 142)))

def buildTime (n k q w : ℕ) := rawPCost n q k +
  (launchTime k q+(marshalTime k q w+marshalTime k k w))

noncomputable def pivot (g : Fin M → Fin q → ℤ) (J : Finset (Fin M)) : Matrix (Fin J.card) (Fin q) ℤ :=
  Matrix.of fun i => g (J.orderEmbOfFin rfl i)

end XYSort.RAM.PJ.GP
end

-- Solutions.GramPrecision
section
namespace XYSort.GramBatch
open Matrix Schur
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def accuracy (h : ℕ) := 3*h+6

end
end XYSort.GramBatch
end

-- Solutions.SchurNumerators
section
namespace XYSort.RAM.FP
open Matrix Projection Schur
noncomputable section
abbrev SquareZ (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

end
end XYSort.RAM.FP
end

-- Solutions.GramExact
section
namespace XYSort.GramBatch
open Matrix Schur RAM.FP
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {a l d h k b : ℕ}
def bits (k h : ℕ) := requiredBits (accuracy h) (h+1) (depth k)

end
end XYSort.GramBatch
end

-- Solutions.GramCertified
section
namespace XYSort.GramBatch
open Matrix Schur RAM.FP
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n d q k M : ℕ}
def height (n q : ℕ) := 100*(q+1)*ell n

def gramZ (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) : SquareZ k :=
  Matrix.of fun i j => ∑ u, g (e i) u * g (e j) u

end
end XYSort.GramBatch
end

-- Solutions.PColExact
section
namespace XYSort.RAM.PCols
open Finset Blocks Matrix PJ.GP GramBatch
variable {n M q m : ℕ} {good J : Finset (Fin M)}
    {g : Fin M → Fin q → ℤ} {α : Fin M → Fin M → ℚ}
noncomputable def kernel (g : Fin M → Fin q → ℤ) (J : Finset (Fin M)) :=
  (pivot g J)ᵀ * (gramZ g (J.orderEmbOfFin rfl)).adjugate

noncomputable def den (g : Fin M → Fin q → ℤ) (J : Finset (Fin M)) :=
  Gram.delta g (J.orderEmbOfFin rfl) J.card le_rfl

def ratioHeight (n q : ℕ) := 200*(q+1)*ell n

end XYSort.RAM.PCols
end

-- Solutions.SchurDispatch
section
namespace XYSort.RAM.FP
open MS
variable {n t u v : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {s z w : Data} {c d : Cmd}
def Timed {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (c : Cmd) (s z : Data) (b : ℕ) :=
  ∃ t ≤ b, ∀ tape, Exec P X Y tape c s t z

structure Branches where
  leaf : Cmd
  push : Cmd
  right : Cmd
  join : Cmd

namespace Branches
def loop (B : Branches) := Cmd.whileLE 120 123
  (.ifLE 120 9 (.ifLE 122 1 B.leaf B.push) (.ifLE 120 1 B.right B.join))

end Branches
end XYSort.RAM.FP
end

-- Solutions.SchurStack
section
namespace XYSort.RAM.FP.Stack
open MS
structure Link where
  tag : ℕ
  base : ℕ
  order : ℕ

def returnOps : List Prim :=
  [.bin 2 .add 121 1,.bin 3 .add 2 1,.load 120 121,.load 121 2,.load 122 3]

def pop := straight returnOps

variable {a n l d : ℕ} {B : Link}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def saveOps (tag : ℕ) : List Prim :=
  [.const 3 tag,.store 2 3,.bin 4 .add 2 1,.store 4 121,.bin 4 .add 4 1,.store 4 122]

def offset (right : Bool) := if right then 4 else 2

def tag (right : Bool) := if right then 2 else 1

def descendStart (right : Bool) : List Prim :=
  [.const 2 (offset right),.bin 2 .mul 2 127,.bin 2 .add 121 2,.bin 5 .div 122 123]

def descendEnd (right : Bool) : List Prim :=
  [.const 120 0,.bin 121 .add 2 9,if right then .bin 122 .sub 122 5 else .bin 122 .add 5 9]

def descend (right : Bool) := Cmd.seq (straight (descendStart right))
  (.seq (straight (saveOps (tag right))) (straight (descendEnd right)))

end XYSort.RAM.FP.Stack
end

-- Solutions.SignedRectMap
section
namespace XYSort.RAM.FP.Update
open MS
variable {n x y q p k l : ℕ} {a b e : Grid} {s z : Data} {u : Update}
variable {A B C : Matrix (Fin x) (Fin y) ℤ}
def init : List Prim := [.const 48 0,.bin 49 .mul 54 55,.bin 49 .sub 49 1]

def run (u : Update) := Cmd.seq (straight init) (rangeLoop 48 49 1 (.seq prepare u.op))

def cost (x y q : ℕ) := 3+((16+(15*q+16)+3)*(x*y)+2)

end XYSort.RAM.FP.Update
end

-- Solutions.SignedRectDigit
section
namespace XYSort.RAM.FP
open XYSort.Fast FM MS Finset
def zipInit (S : Scheme) : List Prim :=
  [.const 2 0,.const 3 1,.const 4 1,.const 5 1,.const 6 S.n,.const 7 S.R]

def zipStep : List Prim :=
  [.bin 8 .div 20 4,.bin 8 .rem 8 6,.bin 8 .mul 6 8,.bin 10 .div 21 4,.bin 10 .rem 10 6,
   .bin 8 .add 10 8,.bin 8 .mul 8 5,.bin 2 .add 2 8,.bin 4 .mul 4 6,.bin 5 .mul 5 7]

def zipCmd (S : Scheme) :=
  Cmd.seq (straight (zipInit S)) (rangeLoop 3 52 1 (straight zipStep))

end XYSort.RAM.FP
end

-- Solutions.SignedRectMove
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM
variable {S : Scheme} {n x y p d a b r c : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def rectLocOps : List Prim :=
  [.bin 20 .div 43 72,.bin 21 .rem 20 55,.bin 20 .div 20 55,.bin 22 .rem 43 72]

def rectAddrOps : List Prim :=
  [.bin 23 .mul 20 57,.bin 23 .add 56 23,.bin 24 .mul 21 58,.bin 23 .add 23 24,
   .bin 23 .add 23 22,.bin 24 .mul 2 72,.bin 24 .add 59 24,.bin 24 .add 24 22]

def rectSend (rev : Bool) : List Prim :=
  [.load 25 (if rev then 24 else 23),.store (if rev then 23 else 24) 25]

def rectMove (S : Scheme) (rev : Bool) :=
  Cmd.seq (straight rectLocOps) (.seq (zipCmd S) (.seq (straight rectAddrOps) (straight (rectSend rev))))

end XYSort.RAM.FP
end

-- Solutions.SignedRectLoop
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM
variable {S : Scheme} {n x y p d a b r c : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def rectInit : List Prim :=
  [.const 43 0,.bin 44 .mul 54 55,.bin 44 .mul 44 72,.bin 44 .sub 44 1]

def rectLoop (S : Scheme) (rev : Bool) :=
  Cmd.seq (straight rectInit) (rangeLoop 43 44 1 (rectMove S rev))

def clearInit : List Prim := [.bin 23 .add 59 9,.bin 29 .add 53 9]

def clearFull := Cmd.seq (straight clearInit) emptyOut

end XYSort.RAM.FP
end

-- Solutions.SignedRectCopy
section
namespace XYSort.RAM.FP
open XYSort.Fast MS FM
variable {S : Scheme} {n x y p d a b r c : ℕ}
  {A : Matrix (Fin x) (Fin y) ℤ} {B : MatZ S d}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def toFull (S : Scheme) := Cmd.seq clearFull (rectLoop S false)

def fromFull (S : Scheme) := rectLoop S true

end XYSort.RAM.FP
namespace XYSort.RAM.FP
end XYSort.RAM.FP
end

-- Solutions.FastMatPower
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def setPower (base src dst : ℕ) :=
  Cmd.seq (straight [.const 2 1,.const 3 base,.const dst 1])
    (rangeLoop 2 src 1 (.bin dst .mul dst 3))

def matPowers (S : Scheme) (K : ℕ) :=
  Cmd.seq (setPower S.R 52 50) (.seq (setPower (2*K) 53 51)
    (.seq (setPower K 53 57) (.seq (setPower S.D 52 59) (setPower (scale K) 53 54))))

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatStart
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def matDims (R K : ℕ) : List Prim :=
  [.bin 59 .mul 59 54,.const 54 R,.const 55 (2*K),.const 56 K,
   .bin 58 .add 57 57,.const 71 3,.bin 71 .mul 71 50]

def matAddr : List Prim :=
  [.bin 2 .mul 54 54,.bin 61 .add 60 2,.bin 62 .add 61 2,.bin 63 .add 62 2,
   .bin 2 .mul 55 55,.bin 64 .add 63 2,.bin 69 .add 64 2,
   .bin 70 .add 69 51,.bin 68 .add 70 51]

def matStart (S : Scheme) (K : ℕ) :=
  Cmd.seq (matPowers S K) (.seq (straight (matDims S.R K)) (straight matAddr))

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatTables
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
variable {n : ℕ} {C : Layout} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
noncomputable def loadTables (S : Scheme) (K : ℕ) :=
  Cmd.seq (put 60 S.U) (.seq (put 61 S.V) (.seq (put 62 S.W)
    (.seq (put 63 (forward K)) (put 64 (back K)))))

end XYSort.RAM.FM.Multi
end

-- Solutions.FastMatProduct
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast MS
noncomputable def product (S : Scheme) (K : ℕ) :=
  Cmd.seq (matStart S K) (.seq (loadTables S K) matrix)

end XYSort.RAM.FM.Multi
end

-- Solutions.FastSlack
section
namespace XYSort.Fast
def depth (K l : ℕ) := max 1 (Nat.clog K l)

end XYSort.Fast
end

-- Solutions.FastMatRate
section
namespace XYSort.RAM.FM.Multi
open XYSort.Fast
open Filter Topology
noncomputable def dimCost (S : Scheme) (p : ℝ) :=
  ((S.n:ℝ)^p / ((S.n:ℝ)^p-S.R)) * (S.n:ℝ)^p

noncomputable def rateCost (S : Scheme) (K : ℕ) (p : ℝ) (q : ℕ) :=
  ((100*(S.R*S.R+(2*K)*(2*K))+2000:ℕ):ℝ) * dimCost S p * (K:ℝ)^(((q+1:ℕ):ℝ)/q)

end XYSort.RAM.FM.Multi
end

-- Solutions.SignedProductRoom
section
namespace XYSort.RAM.FP
open XYSort.Fast FM.Multi
def rankBase (S : Scheme) := max (S.D*S.n) (S.R*S.R)

def bitsBase (K : ℕ) := max (12*(2*K)^3) (scale K*(2*K)^2)

def productFactor (S : Scheme) (K : ℕ) :=
  Nat.clog 2 (rankBase S) + Nat.clog 2 (bitsBase K)

end XYSort.RAM.FP
end

-- Solutions.SignedGridMul
section
namespace XYSort.RAM.FP.GridMul
open XYSort.Fast MS FM.Multi
def size (S : Scheme) (K d m : ℕ) := 2*(S.R^d*K^m)+workspace S K d m

def cost (S : Scheme) (K d m : ℕ) := 40+3*rectCost S d (K^m)+productCost S K d m

def moveOps (i j g w : ℕ) : List Prim :=
  [.bin 52 .add 80 9,.bin 53 .add 86 9,.bin 54 .add i 9,.bin 55 .add j 9,
   .bin 56 .add g 9,.bin 57 .add (g+1) 9,.bin 58 .add (g+2) 9,.bin 59 .add 87 w,.bin 72 .add 85 9]

def kernelOps : List Prim :=
  [.bin 52 .add 80 9,.bin 53 .add 81 9,.bin 65 .add 87 9,.bin 66 .add 87 86,
   .bin 67 .add 87 9,.bin 60 .add 66 86,.bin 72 .add 85 9,.bin 73 .add 86 9,.bin 74 .add 87 9]

def left (S : Scheme) := Cmd.seq (straight (moveOps 82 83 88 9)) (toFull S)

def right (S : Scheme) := Cmd.seq (straight (moveOps 83 84 91 86)) (toFull S)

def result (S : Scheme) := Cmd.seq (straight (moveOps 82 84 94 9)) (fromFull S)

noncomputable def kernel (S : Scheme) (K : ℕ) :=
  Cmd.seq (straight kernelOps) (FP.product (FM.Multi.product S K))

noncomputable def mul (S : Scheme) (K : ℕ) :=
  Cmd.seq (left S) (.seq (right S) (.seq (kernel S K) (result S)))

end XYSort.RAM.FP.GridMul
end

-- Solutions.SignedGridDepth
section
namespace XYSort.RAM.FP.GridMul
open XYSort.Fast MS
def measureInit (S : Scheme) : List Prim :=
  [.const 100 1,.const 101 S.R,.bin 101 .mul 101 124,.const 2 S.n,
    .const 3 S.n,.const 4 S.R,.bin 5 .sub 122 1]

def measureStep : List Prim := [.bin 100 .add 100 1,.bin 101 .mul 101 4,.bin 2 .mul 2 3]

def measureLoop := Cmd.whileLE 2 5 (straight measureStep)

def measure (S : Scheme) := Cmd.seq (straight (measureInit S)) measureLoop

def measureCost (d : ℕ) := 7+(5*(d-1)+2)

end XYSort.RAM.FP.GridMul
end

-- Solutions.SchurArena
section
namespace XYSort.RAM.FP.Stack
open MS XYSort.Fast
structure Arena where
  S : Scheme
  K : ℕ
  m : ℕ
  D : ℕ
  b : ℕ
  step : ℕ
  zero : ℕ
  scratch : ℕ
  limit : ℕ

namespace Arena
def q (C : Arena) := C.K^C.m

def B (C : Arena) := (2*C.K)^C.m

def d (C : Arena) (l : ℕ) := Fast.depth C.S.n l

def slot (C : Arena) (a j : ℕ) := a+j*C.step

def work (C : Arena) (l : ℕ) := GridMul.size C.S C.K (C.d l) C.m

def Fits (C : Arena) (R : ℕ) : Prop :=
  2≤C.K ∧ 0<C.m ∧ 8*C.b+16≤C.q ∧ 0<C.D ∧ C.limit<R ∧
  3+C.D*C.D*C.q+12*C.q+3*C.B+2*((2*C.K)*(2*C.K)) ≤ C.step ∧
  ∀ l, 0<l → l≤C.D → Enough C.S C.K (C.d l) C.m R ∧ C.scratch+C.work l≤C.limit

structure Room (C : Arena) (R a r l : ℕ) : Prop where
  fixed : C.Fits R
  pos : 0<l
  dim : l≤C.D
  lo : C.zero+C.q≤a
  hi : C.slot a (4*r+10)≤C.scratch

end Arena
end XYSort.RAM.FP.Stack
end

-- Solutions.SchurTraversal
section
namespace XYSort.RAM.FP.Stack
open MS
variable {n r l t a i : ℕ} {s z v : Data} {C : Arena}
  {P : Program} {X Y : Fin n → ℝ} {B : Link} {M : SquareZ l}
structure Ops where
  scalar : Cmd
  left : Cmd
  right : Cmd
  combine : Cmd

def Ops.machine (O : Ops) : Branches :=
  ⟨.seq O.scalar pop,.seq O.left (descend false),.seq O.right (descend true),.seq O.combine pop⟩

def inside (C : Arena) (l : ℕ) :=
  2000 + 10 * GridMul.cost C.S C.K (C.d l) C.m + 10 * Update.cost l l C.q +
    3 * GridMul.measureCost (C.d l)

def leafTime (C : Arena) := 100 + 2*DV.divCost C.K C.m

def treeTime (C : Arena) : ℕ → ℕ → ℕ
  | 0,_ => leafTime C+11
  | r+1,l => if l≤1 then leafTime C+11 else
      3*inside C l+60 + treeTime C r (l/2) + treeTime C r (l-l/2)

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurRegisters
section
namespace XYSort.RAM.FP.Stack
open MS
def feed (d : ℕ) : List ℕ → Cmd
  | [] => .skip
  | r::rs => .seq (.bin d .add r 9) (feed (d+1) rs)

variable {n R d i x : ℕ} {s z : Data} {src vals : List ℕ}
structure Pins where
  a : ℕ
  r : ℕ
  c : ℕ

def rowPins (j : ℕ) : Pins := ⟨j,131,124⟩

def zeroPins : Pins := ⟨129,9,9⟩

def Pins.transpose (p : Pins) : Pins := ⟨p.a,p.c,p.r⟩

structure MulPins where
  x : ℕ
  y : ℕ
  z : ℕ
  A : Pins
  B : Pins
  O : Pins

def MulPins.setup (m : MulPins) := feed 80 [100,125,m.x,m.y,m.z,124,101,130,
  m.A.a,m.A.r,m.A.c,m.B.a,m.B.r,m.B.c,m.O.a,m.O.r,m.O.c]

structure MapPins where
  p : ℕ
  k : ℕ
  x : ℕ
  y : ℕ
  A : Pins
  B : Pins
  O : Pins

def MapPins.setup (m : MapPins) := feed 50 [m.p,m.k,9,9,m.x,m.y,
  m.A.a,m.A.r,m.A.c,m.B.a,m.B.r,m.B.c,m.O.a,m.O.r,m.O.c]

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurCalls
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n x y z l p k r a : ℕ} {g h o : Grid} {s v : Data}
noncomputable def MulPins.run (p : MulPins) (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq p.setup (GridMul.mul S K)

def MapPins.run (p : MapPins) (u : Update) := Cmd.seq p.setup u.run

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurOffsets
section
namespace XYSort.RAM.FP.Stack
open MS
def pointerOps : List Prim :=
  [.const 2 3,.bin 110 .add 121 2,.bin 111 .add 110 127,.bin 112 .add 111 127,
   .bin 113 .add 112 127,.bin 114 .add 113 127,.bin 115 .add 114 127,.bin 116 .add 115 127,
   .bin 117 .add 116 127,.bin 118 .add 117 127]

def offsetOps : List Prim :=
  [.bin 102 .div 122 123,.bin 103 .sub 122 102,.bin 2 .add 126 126,.bin 3 .add 2 2,
   .bin 106 .sub 2 1,.bin 107 .sub 124 2,.bin 108 .sub 3 1,.bin 109 .sub 124 3]

def tileOps : List Prim :=
  [.bin 2 .mul 102 124,.bin 3 .mul 102 131,.bin 97 .add 110 2,.bin 98 .add 97 3,
   .bin 99 .add 111 2,.bin 104 .add 111 3,.bin 105 .add 104 2]

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurSetup
section
namespace XYSort.RAM.FP.Stack
open MS XYSort.Fast
variable {C : Arena} {n a l r t R : ℕ} {s z : Data}
def prepare (S : Scheme) := Cmd.seq (GridMul.measure S)
  (.seq (straight offsetOps) (.seq (straight pointerOps) (straight tileOps)))

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurActions
section
namespace XYSort.RAM.FP.Stack
open MS
variable {C : Arena} {n x y z a l r i j k R t w p m : ℕ} {g h o : Grid} {s v : Data}
def mapTime (C : Arena) (l : ℕ) := 15+Update.cost l l C.q

def mulTime (C : Arena) (l : ℕ) := 17+GridMul.cost C.S C.K (C.d l) C.m

def setupTime (C : Arena) (l : ℕ) := GridMul.measureCost (C.d l)+25

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurDescent
section
namespace XYSort.RAM.FP.Stack
open MS
def copyLeft : MapPins := ⟨124,9,102,102,rowPins 110,zeroPins,rowPins 112⟩

def getT : MulPins := ⟨102,102,103,rowPins 113,rowPins 97,rowPins 116⟩

def getN : MapPins := ⟨124,9,102,103,zeroPins,rowPins 116,rowPins 112⟩

def getD : MulPins := ⟨103,102,103,(rowPins 97).transpose,rowPins 112,rowPins 117⟩

def getW : MapPins := ⟨107,106,103,103,rowPins 117,rowPins 98,rowPins 114⟩

def leftCmd (S : Fast.Scheme) := Cmd.seq (prepare S) (copyLeft.run .add)

noncomputable def rightCmd (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (prepare S) (.seq (getT.run S K) (.seq (getN.run .sub)
    (.seq (getD.run S K) (getW.run .shift))))

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurJoinProducts
section
namespace XYSort.RAM.FP.Stack
open MS
def getF : MulPins := ⟨102,103,103,rowPins 112,rowPins 115,rowPins 116⟩

def getG : MulPins := ⟨103,103,102,rowPins 115,(rowPins 112).transpose,rowPins 117⟩

def getH : MulPins := ⟨102,103,102,rowPins 116,(rowPins 112).transpose,rowPins 118⟩

noncomputable def joinProducts (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (prepare S) (.seq (getF.run S K) (.seq (getG.run S K) (getH.run S K)))

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurJoin
section
namespace XYSort.RAM.FP.Stack
open MS
def getTL : MapPins := ⟨109,108,102,102,rowPins 118,rowPins 113,rowPins 111⟩

def getTR : MapPins := ⟨107,106,102,103,rowPins 116,zeroPins,rowPins 99⟩

def getBL : MapPins := ⟨107,106,103,102,rowPins 117,zeroPins,rowPins 104⟩

def getBR : MapPins := ⟨124,9,103,103,rowPins 115,zeroPins,rowPins 105⟩

def joinUpdates := Cmd.seq (getTL.run .shift) (.seq (getTR.run .shift)
  (.seq (getBL.run .shift) (getBR.run .add)))

noncomputable def combineCmd (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (joinProducts S K) joinUpdates

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurScalarMachine
section
namespace XYSort.RAM.FP.Stack
open MS XYSort.Fast
variable {a R r n : ℕ} {C : Arena} {M : SquareZ 1}
def scalarOps : List Prim :=
  [.const 2 3,.bin 53 .add 121 2,.bin 54 .add 121 127,.bin 54 .add 54 123,
   .bin 52 .sub 54 124,.const 3 8,.bin 3 .mul 3 124,.bin 48 .add 54 3,
   .bin 2 .mul 2 128,.bin 49 .add 48 2,.bin 50 .add 125 9,.bin 51 .add 124 9,
   .bin 64 .add 126 9]

noncomputable def scalar (K : ℕ) := Cmd.seq (straight scalarOps) (DV.leaf K)

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurRAM
section
namespace XYSort.RAM.FP.Stack
open MS
noncomputable def body (S : Fast.Scheme) (K : ℕ) : Ops :=
  ⟨scalar K,leftCmd S,rightCmd S K,combineCmd S K⟩

def root := Cmd.seq (.bin 2 .add 121 9) (straight (saveOps 3))

noncomputable def inverse (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq root (body S K).machine.loop

variable {n a r l : ℕ} {C : Arena} {M : SquareZ l}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def runtime (C : Arena) (r l : ℕ) := 7+(treeTime C r l+2)

end XYSort.RAM.FP.Stack
end

-- Solutions.SchurRate
section
namespace XYSort.RAM.FP.Stack
open Fast FM.Multi
noncomputable section
variable {C : Arena} {l r q K L : ℕ} {p : ℝ}
def exponent (q : ℕ) := ((q+1:ℕ):ℝ)/q

def scalarFactor (K : ℕ) := 120+2*((100*K*K+1300)*(20+3*K))

def fixedCost (S : Scheme) (K : ℕ) (p : ℝ) (q : ℕ) :=
  (scalarFactor K:ℝ)*(K:ℝ)^exponent q+600*rateCost S K p q

end
end XYSort.RAM.FP.Stack
end

-- Solutions.WLSGrid
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection
noncomputable section
abbrev AugZ (m q : ℕ) := Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℤ

variable {ι κ : Type} {m q a b u i : ℕ}
def inputZ (F : Fin m → Fin q → ℝ) (a : ℕ) :=
  (Matrix.of F).map fun x => round (x*2^(inputBits m a))

def grams (m q : ℕ) : GramInverse q :=
  fun i M => Schur.solve i i (2*inputBits m i+entryBits m i) M

def gbits (m q i : ℕ) := Schur.dyadicBits q i i (2*inputBits m i+entryBits m i)

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSAdvance
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection
noncomputable section
variable {m q a b u i v j : ℕ}
def factorBits (m a : ℕ) := a+TrialParams.exponent m

def extra (m a i : ℕ) :=
  2*(entryBits m (32*i)+1+factorBits m a*i)+entryBits m i+1

def ibits (m q a i : ℕ) := Schur.dyadicBits (m+q) i i (extra m a i)

def inverter (m q a : ℕ) : Inverter m q :=
  fun i M => Schur.inverseApprox finSumFinEquiv i i (extra m a i) M

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSExecute
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection TrialParams
noncomputable section
variable {m q a H r : ℕ}
def grid (m a r : ℕ) := entryBits m (bits a (2^r))

def middle (a r : ℕ) := inverseBits (bits a (2^r)) (2^r)

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSTrial
section
namespace XYSort.RAM.FP.WLS
open Matrix NormalSolve Projection TrialParams
noncomputable section
variable {m q n B H a T : ℕ}
def length (m B H : ℕ) := 512*B*H*2^TrialParams.exponent m

def finalBits (a T B : ℕ) := inverseBits (a+10*B) (padded T)

def startBits (m n B H : ℕ) := bits (30*ell n) (padded (length m B H))

def actual (F : Fin m → Fin q → ℝ) (n B H : ℕ) :=
  trial (grams m q) (inverter m q (30*ell n)) F n B (H:ℝ)

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSBoard
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {n a l i j k p r u v : ℕ} {s z : Data} {R : ℕ} {A B O : SquareZ l}
def pins (j : ℕ) (trans : Bool) := if trans then (rowPins (110+j)).transpose else rowPins (110+j)

def prodPins (i j k : ℕ) (x y : Bool) : MulPins :=
  ⟨122,122,122,pins i x,pins j y,rowPins (110+k)⟩

def sumPins (i j k : ℕ) (x y : Bool) : MapPins :=
  ⟨124,9,122,122,pins i x,pins j y,rowPins (110+k)⟩

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSForm
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {n a l m q u v : ℕ} {s z : Data} {Q : AugZ m q} {d : Fin m → ℤ}
def formTime (C : Arena) (l : ℕ) := 4*mulTime C l+3*mapTime C l

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSInvert
section
namespace XYSort.RAM.FP.WLS
open Stack MS
noncomputable section
def call := Cmd.seq (.const 2 3) (.bin 121 .sub 117 2)

def resume := Cmd.seq (.const 120 0) (.bin 121 .add 132 9)

def invert (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq call (.seq (Stack.inverse S K) (.seq resume (Stack.prepare S)))

def invertTime (C : Arena) (l : ℕ) := 4+runtime C (Schur.depth l) l+setupTime C l

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSKernel
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {n a l m q u v i k e b j : ℕ} {s z : Data} {M : SquareZ l}
  {Q : AugZ m q} {d : Fin m → ℤ}
def postTime (C : Arena) (l : ℕ) := 2*mulTime C l+mapTime C l

def updateTime (C : Arena) (l : ℕ) := formTime C l+(invertTime C l+postTime C l)

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSClock
section
namespace XYSort.RAM.FP.WLS
open Stack
def Clean (c : Cmd) := ClockSafe c ∧ ClockDeterministic c

end XYSort.RAM.FP.WLS
end

-- Solutions.WLSBlockSpec
section
namespace XYSort.RAM.FP.WLS.Block
open NormalSolve MS Filter
noncomputable section
def inputAt (n : ℕ) := n^50

def inputScratch (n : ℕ) := n^52

def limit (n : ℕ) := n^69

def inputFrac (n m B H : ℕ) := inputBits m (startBits m n B H)

def inputWidth (n m B H : ℕ) := B+inputFrac n m B H+2

def outputWidth (B : ℕ) := 11*B+3

def Fixed (j : ℕ) := j<2 ∨ j=9 ∨ (177≤j ∧ (j<181 ∨ 185<j) ∧ j≠189 ∧ j≠190 ∧ j<300)

def Keep (s z : Data) := ∀ j, Fixed j → z.reg j=s.reg j

def Frame (n : ℕ) (s z : Data) :=
  ∀ i, i < inputAt n ∨ limit n ≤ i → z.mem i=s.mem i

structure Ask (s : Data) (n B m q H : ℕ) : Prop where
  base : Base n s
  height : s.reg 177=H
  addr : s.reg 181=inputAt n
  width : s.reg 182=inputWidth n m B H
  bits : s.reg 183=B
  frac : s.reg 184=inputFrac n m B H
  scratch : s.reg 185=inputScratch n
  rows : s.reg 186=m
  cols : s.reg 187=q

variable {m q n : ℕ}
def FitsInput (F : Fin m → Fin q → ℝ) (B : ℕ) := ∀ i j, |F i j|≤(2:ℝ)^B

def Oracle (U : Program) (X Y : Fin n → ℝ) (c : Cmd) (I : Data → Prop)
    (F : Fin m → Fin q → ℝ) (D : ℝ) (H cost : ℕ) :=
  ∀ B, ell n≤B → B≤2*minorBits n D → ∀ s, I s → Ask s n B m q H →
  ∃ z, Timed U X Y c s z cost ∧ Keep s z ∧ Frame n s z ∧ z.reg 183=B ∧
    (z.reg 189=0 ↔ FitsInput F B) ∧
    (FitsInput F B → Rect z (inputWidth n m B H) (inputAt n)
      (q*inputWidth n m B H) (inputWidth n m B H) (inputZ F (startBits m n B H)))

def Dense (s : Data) (t B : ℕ) (y : Fin q → ℤ) :=
  ∀ j : Fin q, Code s (outputWidth B) (t+j.val*outputWidth B) (y j)

structure Returned (n : ℕ) (s z : Data) (t B : ℕ) (y : Fin q → ℤ) : Prop where
  keep : Keep s z
  flag : z.reg 140=1
  bits : z.reg 141=B
  frame : ∀ i, (i < inputAt n ∨ limit n ≤ i) → (i<t ∨ t+q*outputWidth B ≤ i) → z.mem i=s.mem i
  value : Dense z t B y

structure Sizes (n m q H : ℕ) (D : ℝ) (active : Bool) : Prop where
  pos : 0<q
  columns : q≤m
  height : H=Hpar n
  rows : (m:ℝ)≤(n:ℝ)^(507/1000:ℝ)
  small : active=false → (m:ℝ)≤(n:ℝ)^(1/100:ℝ)
  bits : (minorBits n D:ℝ)≤(n:ℝ)^(52/100:ℝ)

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.AllReady
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve
open scoped Classical
variable {M n : ℕ} {F : Family M}
noncomputable section
def active {G : Type} (A : Blocks.Plan M G) (n b : ℕ) : Bool := decide (hasPivot A n b)

def price (n k : ℕ) (F : Family M) (y : F.Tape n) (live : Fin F.ℓ → Bool) (i : Fin F.ℓ) :=
  let m := BlockDraw.count n F i
  PCols.oracleCost n k (inputWidth n m (2*bits F n y i) (Hpar n)) m (F.q i) (live i)

structure Ready (n q k g Q : ℕ) (F : Family M) (ids : Fin F.ℓ → ℕ) (s : Data) : Prop where
  base : Base n s
  len : s.reg 38=F.ℓ
  gaps : s.reg 35=g
  dim : s.reg 81=q
  wide : s.reg 140=Q
  piv : s.reg 141=k
  log : s.reg 168=ell n
  height : s.reg 177=Hpar n
  ratio : s.reg 191=PCols.ratioHeight n q
  labels : ∀ i : Fin F.ℓ, s.mem (Cut.aid n i.val)=ids i
  cols : ∀ i : Fin F.ℓ, s.mem (Cut.Columns.destination n i.val)=F.q i

structure Holds (n q k Q : ℕ) (F : Family M) (ids : Fin F.ℓ → ℕ) (s : Data)
    (i : Fin F.ℓ) (z : Data) : Prop where
  low : ∀ j, j<320*n^5 → z.mem j=s.mem j
  idx : z.reg 180=i.val
  lab : z.reg 188=ids i
  ratio : z.reg 191=PCols.ratioHeight n q
  piv : z.reg 192=k
  wide : z.reg 193=Q
  pos : z.reg 194=BlockDraw.off n F i.val

def Available (U : Program) (X Y : Fin n → ℝ) (cmd : Cmd) (q k Q : ℕ)
    (F : Family M) (y : F.Tape n) (ids : Fin F.ℓ → ℕ) (live : Fin F.ℓ → Bool) (s : Data) :=
  ∀ i : Fin F.ℓ, Block.Oracle U X Y cmd (Holds n q k Q F ids s i) (F.sampled y i)
    (minorRatio (F.sampled y i)) (Hpar n) (price n k F y live i)

end
end XYSort.RAM.AllBlocks
end

-- Solutions.ScaleBlocks
section
namespace XYSort.RAM.AllBlocks
open Filter Finset
set_option exponentiation.threshold 6000
noncomputable def unit (n : ℕ) := (n:ℝ)^(1/1000:ℝ)

end XYSort.RAM.AllBlocks
end

-- Solutions.WLSResize
section
namespace XYSort.RAM.FP.WLS
open Stack MS
noncomputable section
def resize (S : Fast.Scheme) (src : ℕ) := Cmd.seq (.bin 122 .add src 9) (Stack.prepare S)

variable {n a l q R : ℕ} {C : Arena} {M : SquareZ q} {s z : Data}
variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def gramInvTime (C : Arena) (l q : ℕ) :=
  1+setupTime C q+(invertTime C q+(1+setupTime C l))

end
end XYSort.RAM.FP.WLS
end

-- Solutions.GramCopy
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch
noncomputable section
variable {C : Arena} {n a k l j x y r t d b i R : ℕ} {s z : Data} {g : Grid} {A : SquareZ l}
def copyPins (src dest : ℕ) : MapPins := ⟨124,9,122,122,rowPins src,zeroPins,rowPins (110+dest)⟩

def copy (src dest : ℕ) := (copyPins src dest).run .add

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramInvert
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C : Arena} {n a k l j x y r t d h i R : ℕ} {s z : Data} {g : Grid} {A : SquareZ l}
def launch (S : Fast.Scheme) (K src : ℕ) := Cmd.seq (copy src 7) (invert S K)

def launchCost (C : Arena) (l : ℕ) := mapTime C l+invertTime C l

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramPair
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a k l j x y r t d h i R : ℕ} {s z : Data}
def outer (S : Fast.Scheme) (K : ℕ) := Cmd.seq (launch S K 110) (copy 118 1)

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramShift
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R : ℕ} {s z : Data} {M N : SquareZ l}
def dropPins : MapPins := ⟨133,134,122,122,rowPins 113,zeroPins,rowPins 112⟩

def scaleDown (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq ((prodPins 2 8 3 false false).run S K) (dropPins.run .shift)

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramPut
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p : ℕ} {s z : Data} {u v : ℤ}
def putPins : MapPins := ⟨124,9,122,122,rowPins 112,zeroPins,rowPins 151⟩

def put := putPins.run .add

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramAccumulate
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d : ℕ} {s z : Data} {u v w : ℤ}
def accumulate (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (resize S 1) (.seq (scaleDown S K) put)

def accCost (C : Arena) := 1+setupTime C 1+(mulTime C 1+mapTime C 1+mapTime C 1)

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramInitBounds
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
def chunk (n : ℕ) := (rootCeil n 10)^3

def capFactor (S : Fast.Scheme) (K : ℕ) := max 70 (3*productFactor S K+10)

def arena (S : Fast.Scheme) (K n q k : ℕ) : Arena :=
  let b := bits k (height n q)
  ⟨S,K,Fast.depth K (8*b+16),k,b,n^8,n^6,n^11,n^11+3*(n+1)^(3*productFactor S K)⟩

def origin (C : Arena) := C.zero+C.q

structure InitSpace (S : Fast.Scheme) (K n q k R : ℕ) : Prop where
  hn : 5000≤n
  par : 2≤K
  kb : K≤n
  order : 0<k
  dim : k≤q
  source : q≤2*n
  prec : 8*bits k (height n q)+16 ≤ n^2
  word : n^11<R
  slot : (arena S K n q k).Room R (origin (arena S K n q k)) (Schur.depth k+2) k
  wide : 200*(q+1)*ell n+32 ≤ (arena S K n q k).q
  small : (arena S K n q k).q ≤ n^3
  bound : (arena S K n q k).B ≤ n^6
  area : 313*n^5+k*q*(arena S K n q k).q ≤ n^6

end XYSort.RAM.FP.GB
end

-- Solutions.AllEstimates
section
namespace XYSort.RAM.AllBlocks
open MS FP WLS Block Finset NormalSolve Blocks Filter PCols Cross
open scoped Classical
noncomputable section
set_option exponentiation.threshold 4000
variable {M n l q k : ℕ} {F : Family M} {live : Fin F.ℓ → Bool} {y : F.Tape n}
def hot (F : Family M) (live : Fin F.ℓ → Bool) := univ.filter fun i => live i=true

structure Estimate (n k : ℕ) (F : Family M) (y : F.Tape n) (live : Fin F.ℓ → Bool) : Prop where
  piv : (k:ℝ) ≤ unit n^507
  num : F.ℓ ≤ 30002*n
  tot : (∑ i,F.q i) ≤ 30002*n
  rows : ((∑ i∈hot F live,BlockDraw.count n F i : ℕ):ℝ) ≤ unit n^507
  prec : ((∑ i∈hot F live,bits F n y i : ℕ):ℝ) ≤ unit n^509
  total : (∑ i,bits F n y i) ≤ 5000000*n*ell n
  sizes : ∀ i : Fin F.ℓ, Sizes n (BlockDraw.count n F i) (F.q i) (Hpar n)
    (minorRatio (F.sampled y i)) (live i)

end
end XYSort.RAM.AllBlocks
end

-- Solutions.GramInitLoops
section
namespace XYSort.RAM.FP.GB
open MS
variable {n K l : ℕ} {s z : Data}
def logInit : List Prim := [.bin 2 .sub 2 1,.bin 4 .add 3 3,.const 5 0,.const 6 1,.const 7 1]

def logBody : List Prim := [.bin 5 .add 5 1,.bin 6 .mul 6 3,.bin 7 .mul 7 4]

def logLoop := Cmd.seq (straight logInit) (.whileLE 6 2 (straight logBody))

def tenthInit : List Prim := [.const 5 0,.const 6 0,.bin 7 .sub 0 1]

def tenthBody : List Prim :=
  [.bin 5 .add 5 1,.bin 6 .mul 5 5,.bin 8 .mul 6 6,.bin 8 .mul 8 8,.bin 6 .mul 8 6]

def tenth := Cmd.seq (straight tenthInit) (.whileLE 6 7 (straight tenthBody))

end XYSort.RAM.FP.GB
end

-- Solutions.GramInitParams
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
def headOps : List Prim :=
  [.bin 156 .mul 5 5,.bin 156 .mul 156 5,.bin 146 .add 81 9,.bin 8 .mul 0 0,
   .bin 8 .mul 8 8,.bin 8 .mul 8 0,.const 10 28,.bin 10 .mul 10 8,
   .bin 10 .add 10 34,.load 141 10,.bin 2 .add 0 0,.const 3 2]

def depthOps : List Prim :=
  [.bin 8 .add 146 1,.const 2 100,.bin 8 .mul 2 8,.bin 8 .mul 8 5,
   .bin 2 .add 141 9,.const 3 2]

def bitsOps (K : ℕ) : List Prim :=
  [.bin 10 .add 8 1,.bin 10 .add 10 5,.bin 10 .add 10 1,
   .const 2 4,.bin 11 .mul 2 10,.const 2 3,.bin 12 .mul 2 8,.const 2 6,
   .bin 12 .add 12 2,.const 2 4,.bin 12 .add 12 2,.bin 12 .add 12 11,.bin 12 .add 12 5,
   .bin 11 .add 11 11,.const 2 8,.bin 11 .add 2 11,.bin 11 .mul 11 5,
   .bin 142 .add 12 11,.bin 2 .mul 2 142,.const 3 16,.bin 2 .add 2 3,.const 3 K]

end XYSort.RAM.FP.GB
end

-- Solutions.GramInitRegs
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
def tailOps : List Prim :=
  [.const 123 2,
   .bin 124 .add 6 9,
   .bin 125 .add 5 9,
   .bin 126 .add 142 9,
   .bin 128 .add 7 9,
   .bin 131 .mul 141 6,
   .bin 140 .add 6 9,
   .bin 133 .sub 6 142,
   .bin 134 .sub 142 1,
   .const 152 0,
   .const 154 0,
   .bin 155 .add 141 9,
   .bin 157 .sub 141 1,
   .bin 2 .mul 0 0,
   .bin 3 .mul 2 2,
   .bin 127 .mul 3 3,
   .bin 3 .mul 3 0,
   .bin 129 .mul 3 0,
   .bin 130 .mul 3 129,
   .bin 145 .add 130 9,
   .bin 132 .add 129 6,
   .const 4 3,
   .bin 144 .add 132 4,
   .const 4 313,
   .bin 143 .mul 4 3,
   .const 4 300,
   .bin 159 .mul 4 3]

end XYSort.RAM.FP.GB
end

-- Solutions.GramInit
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
def initial (_S : Fast.Scheme) (K : ℕ) := Cmd.seq tenth (.seq (straight headOps)
  (.seq logLoop (.seq (straight depthOps) (.seq logLoop (.seq (straight (bitsOps K))
    (.seq logLoop (straight tailOps)))))))

end XYSort.RAM.FP.GB
end

-- Solutions.GramPoint
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v : Data} {G : SquareZ k}
def pointOps : List Prim :=
  [.bin 150 .mul 152 131, .bin 150 .add 111 150, .bin 151 .mul 152 124,
   .bin 150 .add 150 151, .bin 151 .add 151 124, .bin 151 .add 159 151,
   .bin 153 .sub 154 152]

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramStep
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
def one (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (resize S 153) (.seq (launch S K 150) (accumulate S K))

def oneCost (C : Arena) (l : ℕ) := 1+setupTime C l+(launchCost C l+accCost C)

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramGroup
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
def renew := Cmd.seq (.bin 154 .add 152 156) (.ifLE 155 154 (.bin 154 .add 155 9) .skip)

def group (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq renew (.seq (resize S 154) (outer S K))

def groupCost (C : Arena) (d : ℕ) := 3+(1+setupTime C d+(launchCost C d+mapTime C d))

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramLoop
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Finset
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
def choose (S : Fast.Scheme) (K : ℕ) := Cmd.ifLE 154 152 (group S K) .skip

def advance (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (straight pointOps) (.seq (one S K) (.bin 152 .add 152 1))

def cycle (S : Fast.Scheme) (K : ℕ) :=
  Cmd.whileLE 152 157 (.seq (choose S K) (advance S K))

def groups (k d B : ℕ) := (k-d+B-1)/B

def large (C : Arena) (k : ℕ) := (Icc 1 k).sup (groupCost C)

def small (C : Arena) (B : ℕ) := (Icc 1 B).sup (oneCost C)

def fuel (C : Arena) (k B d i : ℕ) :=
  groups k d B * large C k + (k-i)*(small C B+12)+2

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramStart
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
def bootOps : List Prim := [.const 120 0,.bin 121 .add 132 9,.bin 122 .add 155 9]

def boot (S : Fast.Scheme) := Cmd.seq (straight bootOps) (Stack.prepare S)

def init (S : Fast.Scheme) := Cmd.seq (boot S) (.seq (.store 112 1) (.store 159 1))

end
end XYSort.RAM.FP.GB
end

-- Solutions.PivotTargetArgs
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix Fast
variable {S : Scheme} {n q k a d u K m N : ℕ} {s z : Data}
def targetViews : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 94 312,.bin 94 .mul 94 2,
   .bin 88 .add 143 9,.bin 89 .add 140 9,.bin 90 .mul 146 140,.bin 91 .add 112 9,
   .bin 92 .mul 141 140,.bin 93 .add 140 9,.bin 95 .mul 141 140,.bin 96 .add 140 9]

def targetParams : List Prim :=
  [.bin 80 .add 100 9,.bin 81 .add 125 9,.bin 82 .add 146 9,.bin 83 .add 141 9,
   .bin 84 .add 141 9,.bin 85 .add 140 9,.bin 86 .add 101 9,.bin 87 .add 145 9]

def targetArgs := Cmd.seq (straight targetViews) (straight targetParams)

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotTarget
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix Fast
variable {S : Scheme} {n q k a d u K m : ℕ}
noncomputable def target (S : Scheme) (K : ℕ) := Cmd.seq (.bin 122 .add 146 9)
  (.seq (GridMul.measure S) (.seq targetArgs (GridMul.mul S K)))

def targetTime (S : Scheme) (K m q : ℕ) :=
  1+(GridMul.measureCost (depth S.n q)+(21+GridMul.cost S K (depth S.n q) m))

end XYSort.RAM.PJ.GP
end

-- Solutions.GramPlace
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Finset Signed Gap.OpMap Matrix WLS
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {L : Vertex n → Fin q → ℤ} {J : Finset (Fin M)}
def place (S : Fast.Scheme) (K : ℕ) := Cmd.seq (initial S K) PJ.GP.build

def placeTime (n k q w : ℕ) := 100*n^2+PJ.GP.buildTime n k q w

end XYSort.RAM.FP.GB
end

-- Solutions.GramInitialize
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def determinants (S : Fast.Scheme) (K : ℕ) := Cmd.seq (init S) (cycle S K)

def detCost (C : Arena) (k B : ℕ) := 3+setupTime C k+2+fuel C k B 0 0

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramSpine
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
def diagPins : MapPins := ⟨124,9,122,153,⟨151,9,9⟩,zeroPins,⟨112,152,9⟩⟩

def putDiag := diagPins.run .add

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramFinal
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
def finalOps : List Prim :=
  [.bin 151 .mul 155 124,.bin 151 .add 159 151,.bin 152 .add 131 124,.const 153 1]

def clearSlot := (sumPins 0 0 2 false false).run .sub

def rebuild (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (resize S 155) (.seq (launch S K 110)
    (.seq clearSlot (.seq (straight finalOps) putDiag)))

def rebuildCost (C : Arena) (k : ℕ) :=
  1+setupTime C k+(launchCost C k+(mapTime C k+(4+mapTime C k)))

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramResult
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Matrix
noncomputable section
variable {C : Arena} {n a l j h i R p d k B : ℕ} {s z v y : Data} {G : SquareZ k}
def compute (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (determinants S K) (.seq (rebuild S K) (scaleDown S K))

def duration (C : Arena) (k B : ℕ) := detCost C k B + (rebuildCost C k+(mulTime C k+mapTime C k))

end
end XYSort.RAM.FP.GB
end

-- Solutions.AuxQuery
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Auxiliary
open scoped Classical
variable {n r t k K : ℕ} {s z : Data} {I : Type} [NeZero r]
  {E : Edges n r} {e : ℕ → I → ℤ}
def Tree (s : Data) (E : Edges n r) (e : ℕ → I → ℤ) (k : ℕ) :=
  UF.AtTime s (forest n) (Propose.enc n) (Auxiliary.lhs E) (Auxiliary.rhs E) e k

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxPush
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Auxiliary
open scoped Classical
variable {n r t k K : ℕ} {s z : Data} {I : Type} [NeZero r]
  {E : Edges n r} {e : ℕ → I → ℤ}
structure Stage (s : Data) (E : Edges n r) (e : ℕ → I → ℤ) (K k : ℕ) : Prop where
  input : Raw s E K
  pairs : UF.Pairs s (filtered n) (Propose.enc n) (Auxiliary.lhs E) (Auxiliary.rhs E) k
  tree : Tree s E e k

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxScan
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Auxiliary
variable {n r t K : ℕ} {s z : Data} {I : Type} [NeZero r]
  {E : Edges n r} {e : ℕ → I → ℤ}
structure Running (s : Data) (E : Edges n r) (e : ℕ → I → ℤ) (K t : ℕ) : Prop where
  stage : Stage s E e K (r*t)
  mark : ∀ j, j<t → s.mem (marks n+j)=witness E j
  off : s.reg 29=r*t

end XYSort.RAM.Gap.Aux
end

-- Solutions.AuxMachine
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross
variable {n M K : ℕ} {s z : Data} {I : Type} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n} {B : Batches tag P Q (lightR n) K}
    {E : Edges n (lightR n)}
def Built (z : Data) (B : Batches tag P Q (lightR n) K) :=
  z.reg 31=lightR n ∧ z.reg 35=K ∧
  ∀ [NeZero K], Running z B.auxEdges (Auxiliary.label B.gapUnit Batches.freshVar) K K

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceRank
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
variable {n K M : ℕ} {s : Data} {D : HeavyData n M K} {T : RoundTape n}
theorem src_lt (x : Source n K) : srcIdx x < 2*n+K := by
  rcases x with ⟨_|_,i⟩|j <;> simp [srcIdx] <;> omega

theorem src_inj : Function.Injective (srcIdx (n:=n) (K:=K)) := by
  rintro (⟨_|_,i⟩|i) (⟨_|_,j⟩|j) h <;> simp [srcIdx] at h ⊢ <;> omega

def before (S : Finset (Source n K)) (t : ℕ) :=
  (S.filter fun x => srcIdx x<t).card

theorem before_end (S : Finset (Source n K)) : before S (2*n+K)=S.card := by
  simp [before,src_lt]

theorem before_mono (S : Finset (Source n K)) : Monotone (before S) := by
  intro i j h
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,((mem_filter.mp hx).2).trans_le h⟩

theorem before_next (S : Finset (Source n K)) (x : Source n K) :
    before S (srcIdx x+1) = before S (srcIdx x) + if x ∈ S then 1 else 0 := by
  by_cases h : x∈S
  · have eq : (S.filter fun z => srcIdx z<srcIdx x+1) =
        insert x (S.filter fun z => srcIdx z<srcIdx x) := by
      ext z; simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨hz,lt⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with d|d
        · exact Or.inr ⟨hz,d⟩
        · exact Or.inl (src_inj d)
      · rintro (rfl|⟨hz,d⟩)
        · exact ⟨h,by omega⟩
        · exact ⟨hz,by omega⟩
    unfold before; rw [eq,card_insert_of_notMem (by simp),if_pos h]
  · have eq : (S.filter fun z => srcIdx z<srcIdx x+1) =
        (S.filter fun z => srcIdx z<srcIdx x) := by
      ext z;simp only [mem_filter]
      apply and_congr_right;intro hz
      have ne : srcIdx z ≠ srcIdx x := fun d => h (src_inj d ▸ hz)
      omega
    unfold before; rw [eq,if_neg h,add_zero]

theorem before_lt {S : Finset (Source n K)} {x : Source n K} (hx : x∈S)
    {t : ℕ} (lt : srcIdx x<t) : before S (srcIdx x) < before S t := by
  have le := before_mono S (show srcIdx x+1≤t from lt)
  rw [before_next,if_pos hx] at le;exact le

noncomputable def numbered (S : Finset (Source n K)) : Fin S.card ≃ ↥S :=
  (Equiv.ofBijective (fun x : ↥S => (⟨before S (srcIdx x.val),
      (before_lt x.property (src_lt x.val)).trans_eq (before_end S)⟩ : Fin S.card))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y h
      have eq : before S (srcIdx x.val)=before S (srcIdx y.val) := congrArg Fin.val h
      rcases lt_trichotomy (srcIdx x.val) (srcIdx y.val) with d|d|d
      · exact (ne_of_lt (before_lt x.property d) eq).elim
      · exact Subtype.ext (src_inj d)
      · exact (ne_of_lt (before_lt y.property d) eq.symm).elim,by simp⟩)).symm

end XYSort.RAM.Gap.Aux
end

-- Solutions.SourceFront
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (Request.spare n)}
structure Prepared (z : Data) (B : Batches tag P Q (lightR n) K)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) : Prop where
  base : Base n z
  count : z.reg 34=M
  out : Batch.Out z B
  ready : Propose.Ready z tag P Q D T
  main : Request.ForestAt z tag P Q T D hp
  built : Built z B
  sources : SourceMap z D T (numbered (Cross.sources D T))

end XYSort.RAM.Gap.Aux
end

-- Solutions.OperatorSetup
section
namespace XYSort.RAM.Gap.OpMap
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
def setupAux : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,
   .const 3 100,.bin 20 .mul 3 2,.const 3 15,.bin 24 .mul 3 2,.bin 25 .mul 50 54,
   .const 3 4,.bin 26 .mul 3 0,.bin 36 .add 50 9]

def setupMain : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,
   .const 3 101,.bin 20 .mul 3 2,.const 3 10,.bin 24 .mul 3 2,.const 3 4,
   .bin 25 .mul 3 53,.bin 26 .mul 3 0,.bin 36 .add 50 9]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.OperatorLayers
section
namespace XYSort.RAM.Gap.OpMap
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
noncomputable abbrev orderedSrc (D : HeavyData n M K) (T : RoundTape n) :=
  Aux.numbered (sources D T)

noncomputable def linearMap (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) (x : Vertex n) :=
  let p := proposals tag P Q D T
  project (orderedSrc D T) ((Forest.scan (left hp p) (right hp p)
    (fun k => (Cross.step hp p k).z) (4*M)).pot x)

end XYSort.RAM.Gap.OpMap
end

-- Solutions.GapMarkData
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
def start (n : ℕ) := 216*n^5

noncomputable def required (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) :=
  let p := proposals tag P Q D T
  Request.retained (left hp p) (right hp p) (fun k => (Cross.step hp p k).z)

end XYSort.RAM.Gap.Highlight
end

-- Solutions.GapMarkBody
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
def Flow (s z : Data) (n : ℕ) := ∀ i, i<20*n^5 → z.mem i=s.mem i

end XYSort.RAM.Gap.Highlight
end

-- Solutions.GapMarkFront
section
namespace XYSort.RAM.Gap.Highlight
open MS Signed Cross Finset OpMap
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
    {ξ : Fin M → Finset (Fin M)}
def Markers (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) (G : Finset (Fin M)) :=
  required tag P Q D T hp ⊆ G ∧ G.card ≤ 10*n ∧
    ∀ i : Fin M, s.mem (start n+i.val) = if i∈G then 1 else 0

end XYSort.RAM.Gap.Highlight
end

-- Solutions.RecoverySpace
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
noncomputable def goodRows (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) :=
  accepted tag P Q (left hp (proposals tag P Q D T)) (right hp (proposals tag P Q D T))

noncomputable def transforms (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) :=
  let p := proposals tag P Q D T
  formula (Forest.scan (left hp p) (right hp p) (fun k => (Cross.step hp p k).z) (4*M))

noncomputable abbrev inputs (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) :=
  compactInputs P Q (transforms tag P Q D T hp) (sources D T)

noncomputable abbrev matrixRows (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) :=
  PJ.Row P Q (OpMap.output (linearMap tag P Q D T hp))

structure Selection (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n)
    (J : Finset (Fin M)) (α : Fin M → Fin M → ℚ) : Prop where
  system : System P Q D T (goodRows tag P Q D T hp) (Highlight.required tag P Q D T hp)
    (transforms tag P Q D T hp)
  basis : PivotBasis (ratRows (inputs tag P Q D T hp)) (goodRows tag P Q D T hp) J α
  order : PivotBasis (ratRows (matrixRows tag P Q D T hp)) (goodRows tag P Q D T hp) J α

end XYSort.RAM.Request
end

-- Solutions.Recovered
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
structure Recovered (U : Program) (s : Data) (B : Batches tag P Q (lightR n) K)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) (G J : Finset (Fin M))
    (α : Fin M → Fin M → ℚ) : Prop where
  base : Base n s
  count : s.reg 34=M
  «variables» : s.reg 81=(sources D T).card
  selection : Selection tag P Q D T hp J α
  chosen : Propose.Chosen B D
  prep : ∃ y, Aux.Prepared y B D T hp ∧ Highlight.Flow y s n
  compiled : Compiled s tag P Q (linearMap tag P Q D T hp)
  links : Links s tag P Q
  gaps : Highlight.Markers s tag P Q D T hp G
  pivots : PJ.Output s n J
  marks : Bins.Markers U n s G J
  status : ∀ t : Fin M, s.mem (12*n^5+t.val)=0 ↔ t∈goodRows tag P Q D T hp
  fits : ∀ t : Fin M, s.mem (12*n^5+t.val)<radix U n
  small : (sources D T).card≤2*n
  «meta» : s.mem (20*n^5)=K ∧ s.mem (20*n^5+1)=lightR n ∧
    s.mem (20*n^5+2)=(sources D T).card ∧ s.mem (20*n^5+3)=M
  fresh : ∀ i, 20*n^5+4≤ i → (i<21*n^5 ∨ 30*n^5≤ i) → (i<100*n^5 ∨ 102*n^5≤ i) →
    (i<216*n^5 ∨ 216*n^5+M≤ i) → s.mem i=0

end XYSort.RAM.Request
end

-- Solutions.GramHigh
section
namespace XYSort.RAM.Gram
open MS Finset
variable {n M k q Q a b : ℕ} {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    {s z : Data} {P : Program}
def scanOps : List Prim := [.bin 3 .sub 2 1,.bin 4 .add 6 3,.load 4 4]

def bit := Cmd.seq (straight scanOps) (.ifLE 4 9 .skip (.bin 5 .add 3 9))

def scan := rangeLoop 2 140 1 bit

end XYSort.RAM.Gram
end

-- Solutions.GramSetup
section
namespace XYSort.RAM.Gram
open MS Finset
variable {n M k q Q R : ℕ} {s z : Data}
def setup : List Prim := [
  .bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 12 29,.bin 12 .mul 12 2,
  .const 13 229,.bin 13 .mul 13 2,.const 14 300,.bin 14 .mul 14 2,
  .const 10 10,.bin 10 .mul 10 5,.const 3 6,.bin 10 .add 10 3,.const 16 2,.const 7 0,.const 11 1]

def init := Cmd.seq Request.logCmd (straight setup)

end XYSort.RAM.Gram
end

-- Solutions.GramWrite
section
namespace XYSort.RAM.Gram
open MS Finset
variable {n M k q Q R : ℕ} {s z : Data} {e : Fin k → Fin M} {g : Fin M → Fin q → ℤ}
def prep : List Prim := [.bin 6 .mul 11 140,.bin 6 .add 14 6,.const 2 1,.const 5 0]

def save : List Prim := [.bin 2 .sub 11 1,.bin 2 .add 12 2,.load 2 2,.bin 2 .add 13 2,
  .bin 3 .add 10 7,.bin 3 .sub 3 5,.bin 3 .div 3 16,.store 2 3,.bin 7 .add 5 9]

def step := Cmd.seq (.seq (straight prep) scan) (straight save)

end XYSort.RAM.Gram
end

-- Solutions.GramMachine
section
namespace XYSort.RAM.Gram
open MS Finset Blocks
variable {n M k q Q : ℕ} {s z : Data} {e : Fin k → Fin M} {g : Fin M → Fin q → ℤ}
    {good J : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
def sweep := rangeLoop 11 141 1 step

def cmd := Cmd.seq init sweep

end XYSort.RAM.Gram
end

-- Solutions.DigitHeap
section
namespace XYSort.RAM.Paths
open MS Finset
variable {n m t a d : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {C : Context P X Y m t} {s z : Data} {w : ℝ}
def heap (t : ℕ) := rangeLoop 16 22 1 (node t)

end XYSort.RAM.Paths
end

-- Solutions.DigitStart
section
namespace XYSort.RAM.Paths
open MS Endpt
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {rep : ℕ → Fin m → Fin m}
def setupList : List Prim :=
  [.bin 18 .add 20 9,.bin 19 .add 20 17,.bin 19 .sub 19 1,
   .bin 22 .add 21 21,.bin 22 .sub 22 1,.const 16 1]

def initLabels := Cmd.seq (straight setupList) (rangeLoop 18 19 1 (.store 18 1))

end XYSort.RAM.Paths
end

-- Solutions.DigitSave
section
namespace XYSort.RAM.Paths
open MS Endpt
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n}
def saveList (t : ℕ) : List Prim :=
  [.bin 7 .add 18 17,.load 7 7,.const 8 (2+t),.bin 7 .add 7 8,.load 8 18,.store 7 8]

def save (t : ℕ) :=
  Cmd.seq (.bin 18 .add 20 9) (rangeLoop 18 19 1 (straight (saveList t)))

end XYSort.RAM.Paths
end

-- Solutions.DigitRound
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {ε w : ℝ}
def execRound (t : ℕ) := Cmd.seq initLabels (.seq (heap t) (save t))

def roundCharge (t : ℕ) := 200+10*queryCost t

end XYSort.RAM.Paths
end

-- Solutions.DigitRounds
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {ε w : ℝ}
def rounds : ℕ → Cmd
  | 0 => .skip
  | t+1 => .seq (rounds t) (execRound t)

def charge : ℕ → ℕ
  | 0 => 0
  | t+1 => charge t + roundCharge t

end XYSort.RAM.Paths
end

-- Solutions.BinCutPrep
section
namespace XYSort.RAM.Bins
open MS Finset
set_option exponentiation.threshold 1100
variable {n M q : ℕ} {P : Program} {s z : Data} {good J F : Finset (Fin M)}
    {δ : Fin M → ℝ} {L : Layout (enumTimes F) δ}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ}
def prep := Cmd.seq Request.root (.seq (.bin 37 .add 6 9) (.seq Request.denCmd
  (.seq Request.logCmd (.bin 38 .add 5 9))))

end XYSort.RAM.Bins
end

-- Solutions.BinReady
section
namespace XYSort.RAM.Bins
open MS Finset Endpt GapQueries Blocks
set_option exponentiation.threshold 1100
variable {n M q : ℕ} {P : Program} {s z : Data} {good J G F : Finset (Fin M)}
    {δ : Fin M → ℝ} {L : Layout (enumTimes F) δ}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ}
    {U V : Fin M → Cell n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {g : Fin M → Fin q → ℤ} {c : Fin M → ↥(G∪J) → ℤ} {u : Fin q → ℝ}
def solveAux (body : Cmd) := Cmd.seq (pipeline body) (.seq prep Cut.choose)

def solveAuxCost (d : ℕ) := pipelineCost d+5120

def solve := solveAux (Paths.rounds digitRounds)

def solveCost := solveAuxCost (Paths.charge digitRounds)

end XYSort.RAM.Bins
end

-- Solutions.GramPlan
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed
set_option exponentiation.threshold 1100
variable {n M K W q : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program}
def formPlan := Cmd.seq Gram.cmd Bins.solve

structure AfterGram (n W : ℕ) (s v : Data) (g : Fin M → Fin q → ℤ)
    (J : Finset (Fin M)) : Prop where
  base : Base n v
  rows : v.reg 34=M
  width : v.reg 140=W
  count : v.reg 141=J.card
  preserve : ∀ j, (j<21*n^5 ∨ (28*n^5≤j ∧ j<30*n^5) ∨ 216*n^5≤j ∧ j<236*n^5) → v.mem j=s.mem j
  code : ∀ i (hi : i≤J.card), FP.Code v W (300*n^5+i*W) (Gram.delta g (J.orderEmbOfFin rfl) i hi)

noncomputable abbrev formWeights (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) (J : Finset (Fin M)) :=
  Gram.weights n (matrixRows tag P Q D T hp) J

noncomputable abbrev signedInputs (X Y : Fin n → ℝ) (ε : ℝ) (t : Signed.Input n) :=
  if t.1 then perturbY Y ε t.2 else perturbX X ε t.2

end XYSort.RAM.Request
end

-- Solutions.GramDirect
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Finset Signed Gap.OpMap Matrix WLS
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {L : Vertex n → Fin q → ℤ} {J : Finset (Fin M)}
noncomputable section
def restoreRows : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 3 20,.bin 2 .mul 3 2,
    .const 3 3,.bin 2 .add 2 3,.load 34 2]

def direct (S : Fast.Scheme) (K : ℕ) := Cmd.seq (place S K)
  (.seq (compute S K) (.seq (PJ.GP.target S K) (straight restoreRows)))

def directTime (C : Arena) (n k q : ℕ) := placeTime n k q C.q +
  (duration C k (chunk n)+(PJ.GP.targetTime C.S C.K C.m q+8))

def DirectFrame (n : ℕ) (s z : Data) :=
  ∀ j, (j<24*n^5 ∨ 26*n^5≤j) → (j<100*n^5 ∨ 102*n^5≤j) →
    (j<300*n^5 ∨ 301*n^5≤j ∧ j<312*n^5) → z.mem j=s.mem j

def Target (z : Data) (n w : ℕ) (g : Fin M → Fin q → ℤ) (J : Finset (Fin M)) :=
  Rect z w (312*n^5) (J.card*w) w
    ((PJ.GP.pivot g J)ᵀ * (GramBatch.gramZ g (J.orderEmbOfFin rfl)).adjugate)

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramRank
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Finset Signed Gap.OpMap Matrix WLS
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {L : Vertex n → Fin q → ℤ} {J : Finset (Fin M)}
noncomputable section
def rankOps : List Prim :=
  [.bin 140 .mul 0 0,.bin 2 .mul 140 140,.bin 2 .mul 2 0,.const 3 28,.bin 3 .mul 3 2,
   .bin 3 .add 3 34,.load 141 3,.const 3 300,.bin 2 .mul 3 2,.const 125 0]

def splitRank (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (straight rankOps) (.ifLE 141 9 (.store 2 1) (direct S K))

def fullWidth (S : Fast.Scheme) (K n q k : ℕ) :=
  if k=0 then n^2 else (arena S K n q k).q

def fullDepth (S : Fast.Scheme) (K n q k : ℕ) :=
  if k=0 then 0 else (arena S K n q k).m

def splitTime (S : Fast.Scheme) (K n q k : ℕ) :=
  12 + if k=0 then 0 else directTime (arena S K n q k) n k q

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramRate
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch FM.Multi Finset
noncomputable section
variable {C : Arena} {n a l j h i R p d k B t L : ℕ}
def factor (S : Fast.Scheme) (K t : ℕ) :=
  |fixedCost S K (12/5) t| + 200*|rateCost S K (12/5) t|

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramTime
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch FM.Multi Filter Cross
noncomputable section
variable {C : Arena} {n k q B L K : ℕ}
def gramFactor (S : Fast.Scheme) (K : ℕ) := ⌈5*factor S K 100⌉₊

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramPriced
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Filter Cross
noncomputable section
def directFactor (S : Fast.Scheme) (K : ℕ) := 100008+2*gramFactor S K

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramArchive
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Finset Signed Gap.OpMap Matrix WLS Cross GapQueries
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {L : Vertex n → Fin q → ℤ} {J : Finset (Fin M)} {W m : ℕ}
noncomputable section
def archive : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 3 301,.bin 2 .mul 3 2,
    .store 2 140,.bin 2 .add 2 1,.store 2 125]

structure Backup (n W m : ℕ) (z : Data) (tag : Fin M → Fin (matchingCount n))
    (P Q : Fin M → IndexPair n) (L : Vertex n → Fin q → ℤ) (J : Finset (Fin M)) : Prop where
  width : z.mem (301*n^5)=W
  depth : z.mem (301*n^5+1)=m
  compiled : Compiled z tag P Q L
  target : Target z n W (PJ.Row P Q (Gap.OpMap.output L)) J
  dets : ∀ i (hi : i≤J.card), Code z W (300*n^5+i*W)
    (Gram.delta (PJ.Row P Q (Gap.OpMap.output L)) (J.orderEmbOfFin rfl) i hi)
  size : (J.card+1)*W≤2*n^2
  areas : q*J.card*W≤4*n^3

end
end XYSort.RAM.FP.GB
end

-- Solutions.ColSample
section
namespace XYSort.RAM.Cut.Columns
open MS Blocks Finset Filter
variable {M n k : ℕ} {G : Type} {good : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {A : Plan M G} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
    {e : Order A n} {s : Data}
set_option exponentiation.threshold 1100
def Generalizes (D : Family M) (n : ℕ) (y : D.Tape n) :=
  ∀ x, D.meets n x y → (∑ i, (D.errors x i).card) ≤ M/Hpar n

structure DrawOK (n : ℕ) : Prop where
  fit : ∀ {M : ℕ} {F : Family M} {P Q : Fin M → IndexPair n},
    M≤n^2 → F.Reduces P Q → (∑ i, F.q i)≤30002*n → BlockDraw.Bounds n F
  gen : ∀ {M : ℕ} {F : Family M} {P Q : Fin M → IndexPair n},
    M≤n^2 → F.Reduces P Q → ∃ bad : Finset (F.Tape n),
      (bad.card : ℝ) / Fintype.card (F.Tape n) ≤ 1 / (n:ℝ)^8 ∧
      ∀ y ∉ bad, Generalizes F n y

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColCanonical
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M : ℕ} {s : Data} {good : Finset (Fin M)} {G : Type} {B : Plan M G}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
end XYSort.RAM.Cut
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n R : ℕ} {F J good : Finset (Fin M)} {δ : Fin M → ℝ} {s z : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
local notation "B" => (Bins.plan L α w rep r)
local notation "E" => (event L rep J (Plan.cuts B (Hpar n)))
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
def Canonical (n : ℕ) (s : Data) {G : Type} (A : Plan M G) (good : Finset (Fin M)) :=
  ∃ bound : ∀ i∈A.kept n (Hpar n) good, A.block (Hpar n) i<A.N,
    let D := partition bound
    PartitionAt s n D ∧ (∀ i, D.id i<A.N) ∧
      ∀ i, s.mem (destination n i.val)=(A.cols (Hpar n) digitRounds (D.id i)).card

end XYSort.RAM.Cut.Columns
namespace XYSort.RAM.Cut.Columns
end XYSort.RAM.Cut.Columns
end

-- Solutions.RecoveryReduction
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
open Endpt
/-- The chronological pivot list and all gap markers have been fixed before
drawing the block samples. The solver receives the independent final quarter. -/
def FitsRecovered (body : Cmd) (d f e : ℕ) : Prop :=
  ClockSafe body ∧ ClockDeterministic body ∧
  ∀ᶠ n : ℕ in atTop, ∀ (U : Program), f ≤ U.factor → ∀ (M : ℕ), M ≤ sampleLength n →
    ∀ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
      (∀ i j, tag i=tag j → P i=P j → i=j) →
      (∀ i j, tag i=tag j → Q i=Q j → i=j) →
      ∀ (X Y : Fin n → ℝ) (ε : ℝ), Perturbation X Y queryArity ε →
      let a := fun t : Input n => if t.1 then perturbY Y ε t.2 else perturbX X ε t.2
      (∀ i, 0 < gap P Q a i) → Monotone (gap P Q a) →
      ∀ T : RoundTape n, Useful tag P Q T →
      ∀ (K : ℕ) (B : Batches tag P Q (lightR n) K) (D : HeavyData n M K) (hp : 0<n)
        (G J : Finset (Fin M)) (α : Fin M → Fin M → ℚ), HeavyOK tag P Q (lightR n) D →
      (∃ s, Recovered U s B D T hp G J α) →
      ∃ bad : Finset (BlockDraw.Coins U n),
        (bad.card:ℝ) / Fintype.card (BlockDraw.Coins U n) ≤ (e:ℝ)/(n:ℝ)^5 ∧
        ∀ v ∉ bad, ∀ s, Recovered U s B D T hp G J α → BlockDraw.Seed v s →
        ∀ (tape : ℕ → Fin (radix U n)),
        ∃ t ≤ d*budget n, ∃ z, Exec U X Y tape body s t z ∧
          ∃ A B, RowOutput P Q s z A B

end XYSort.RAM.Request
end

-- Solutions.GramPhase
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Cross GapQueries Endpt
set_option exponentiation.threshold 1100
noncomputable def setupTimeFactor (S : Fast.Scheme) (K : ℕ) := directFactor S K+5020+Bins.solveCost

noncomputable def buildPlan (S : Fast.Scheme) (K : ℕ) :=
  Cmd.seq (splitRank S K) (.seq (straight archive) Request.formPlan)

structure Phase (S : Fast.Scheme) (K n : ℕ) (U : Program) : Prop where
  hn : 2^1000≤n
  hf : capFactor S K≤U.factor
  cap : n^11<radix U n
  nb : S.n≤n
  hc : matchingCount n≤n
  win : Cut.J n≤Hpar n
  few : sourceLimit n≤2*n
  arity : queryArity*n^2<radix U n
  draw : Cut.Columns.DrawOK n
  sp : BlockDraw.Space U n
  init : ∀ {q k}, q≤2*n → 0<k → k≤q → InitSpace S K n q k (radix U n)
  rate : ∀ q k, q≤sourceLimit n → 0<k → k≤q →
      directTime (arena S K n q k) n k q ≤ directFactor S K*n^2 ∧
      (k+1)*(arena S K n q k).q ≤ 2*n^2
  small : 100000*ell n^2≤n

end XYSort.RAM.FP.GB
end

-- Solutions.GramPin
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
def boosts := Cmd.seq root (.seq (.bin 177 .add 6 9) (.seq denCmd
  (.seq logCmd (.bin 168 .add 5 9))))

def pushDims : List Prim :=
  [.bin 160 .add 34 9,.bin 161 .add 35 9,.bin 162 .add 38 9,.bin 163 .add 81 9,
    .const 2 200,.bin 191 .add 81 1,.bin 191 .mul 2 191,.bin 191 .mul 191 168]

def popDims : List Prim :=
  [.bin 34 .add 160 9,.bin 35 .add 161 9,.bin 38 .add 162 9,.bin 81 .add 163 9]

end
end XYSort.RAM.Request
end

-- Solutions.DigitPure
section
namespace XYSort.RAM.Paths
open MS
open scoped Classical
variable {n m t k K : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {C : Context P X Y m t} {f : Fin m → ℕ}
abbrev Label (m : ℕ) := Fin m ⊕ ℕ

def bestAt (v : Fin m → ℝ) (hi : Bool) (S : Set (Fin m)) (i : Fin m) :=
  i ∈ S ∧ ∀ j ∈ S, ¬ better hi (v i) (v j) ∧ (v i=v j → i≤j)

noncomputable def winner (v : Fin m → ℝ) (hi : Bool) (S : Set (Fin m)) (i : Fin m) :=
  if e : ∃ j, bestAt v hi S j then e.choose else i

noncomputable def advance (v : Fin m → ℝ) (K k : ℕ) (F : Fin m → Label m) (i : Fin m) :=
  if F i=Sum.inr k then
    let l := winner v false {j | F j=Sum.inr k} i
    let u := winner v true {j | F j=Sum.inr k} i
    if K≤k then Sum.inl l else Sum.inr (if v l+v u < v i+v i then k+k+1 else k+k)
  else F i

noncomputable def states (v : Fin m → ℝ) (K : ℕ) : ℕ → Fin m → Label m
  | 0 => fun _ => Sum.inr 1
  | j+1 => advance v K (1+j) (states v K j)

noncomputable def pickOne (K : ℕ) (v : Fin m → ℝ) (i : Fin m) :=
  Sum.elim id (fun _ => i) (states v K (2*K-1) i)

end XYSort.RAM.Paths
end

-- Solutions.DigitFixed
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {ε w : ℝ}
noncomputable def reduced (k : ℕ) (δ : Fin m → ℝ) : ℕ → Fin m → ℝ
  | 0 => δ
  | t+1 => fun i => reduced k δ t i - reduced k δ t (pickOne (2^k) (reduced k δ t) i)

noncomputable def repChoice (k : ℕ) (δ : Fin m → ℝ) (t : ℕ) := pickOne (2^k) (reduced k δ t)

end XYSort.RAM.Paths
end

-- Solutions.GramToPlan
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
abbrev reps (n : ℕ) {F : Finset (Fin M)} (L : Bins.Layout (Bins.enumTimes F) δ) :=
  Bins.picked (fun _ => Paths.repChoice) n L

abbrev chosenPeriod (n : ℕ) {F : Finset (Fin M)} (L : Bins.Layout (Bins.enumTimes F) δ)
    (w : J → ℕ) (good : Finset (Fin M)) :=
  Cut.period n L.N (Cut.W L.bin w) good L.bin

abbrev scheme (n : ℕ) {F : Finset (Fin M)} (L : Bins.Layout (Bins.enumTimes F) δ)
    (α : Fin M → Fin M → ℚ) (w : J → ℕ) (good : Finset (Fin M)) :=
  Bins.plan L α w (reps n L) (chosenPeriod n L w good)

abbrev SavedGram (S : Fast.Scheme) (H : ℕ) (z : Data) (tag : Fin M → Fin (matchingCount n))
    (P Q : Fin M → IndexPair n) (D : HeavyData n M K) (T : RoundTape n)
    (hp : 0<n) (J : Finset (Fin M)) :=
  Backup n (fullWidth S H n (sources D T).card J.card)
    (fullDepth S H n (sources D T).card J.card) z tag P Q (linearMap tag P Q D T hp) J

end
end XYSort.RAM.Request
end

-- Solutions.PColLocation
section
namespace XYSort.RAM.PCols
open Finset BlockDraw Cut Cut.Columns Blocks
open scoped Classical
variable {M n q k r : ℕ} {F J good : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {g : Fin M → Fin q → ℤ}
structure Site (n : ℕ) (s : Data) {G : Type} (A : Plan M G) (e : Order A n) (rank : A.P → ℕ) : Prop where
  piv : PJ.Output s n A.P
  size : A.N≤n^2
  num : ∀ j, rank j<n^2
  bins : ∀ t : Fin M, s.mem (223*n^5+t.val)=A.bin t
  id : ∀ i<A.N, s.mem (243*n^5+i)=blockNo (A.cuts (Hpar n)) i
  pos : ∀ j : A.P, s.mem (217*n^5+j.val.val)=1+rank j
  ptr : ∀ j, s.mem (219*n^5+rank j)=Bins.record n (rank j)
  col : ∀ j, s.mem (pivotAddress n (rank j))=(e _ (pkey n A j)).val+1

section
end
end XYSort.RAM.PCols
end

-- Solutions.GramParts
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
def SurveyFrame (n : ℕ) (s z : Data) :=
  ∀ j, j<24*n^5 ∨ (26*n^5≤j ∧ j<30*n^5) ∨ (102*n^5≤j ∧ j<200*n^5) ∨
    (202*n^5≤j ∧ j<214*n^5) ∨ (215*n^5≤j ∧ j<217*n^5) ∨ (247*n^5≤j ∧ j<300*n^5) ∨
    (302*n^5≤j ∧ j<312*n^5) → z.mem j=s.mem j

abbrev selectedPlan (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) (G J : Finset (Fin M))
    (α : Fin M → Fin M → ℚ) (L : Bins.Layout (Bins.enumTimes (G∪J)) δ) :=
  scheme n L α (formWeights tag P Q D T hp J) (goodRows tag P Q D T hp)

structure Surveyed (S : Fast.Scheme) (H : ℕ) (s z : Data) (tag : Fin M → Fin (matchingCount n))
    (P Q : Fin M → IndexPair n) (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n)
    (G J : Finset (Fin M)) (α : Fin M → Fin M → ℚ) (L : Bins.Layout (Bins.enumTimes (G∪J)) δ)
    (e : Order (selectedPlan tag P Q D T hp G J α L) n) : Prop where
  base : Base n z
  rows : z.reg 34=M
  frame : SurveyFrame n s z
  keep : SavedGram S H z tag P Q D T hp J
  built : Bins.Built n z L
  rep : Bins.Reps n z L (reps n L)
  weights : ∀ i<L.N, z.mem (230*n^5+i)=(selectedPlan tag P Q D T hp G J α L).W i
  tab : Cut.Columns.Tables n z (selectedPlan tag P Q D T hp G J α L) (goodRows tag P Q D T hp)
  nums : Numbered n z L (show J⊆G∪J from subset_union_right) (α:=α)
    (w:=formWeights tag P Q D T hp J) (rep:=reps n L)
    (r:=chosenPeriod n L (formWeights tag P Q D T hp J) (goodRows tag P Q D T hp)) e
  canon : Canonical n z (selectedPlan tag P Q D T hp G J α L) (goodRows tag P Q D T hp)

end
end XYSort.RAM.Request
end

-- Solutions.GramFetch
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
def fetchGram : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 3 20,.bin 3 .mul 3 2,
    .const 4 2,.bin 3 .add 3 4,.load 81 3,
    .const 3 28,.bin 3 .mul 3 2,.bin 3 .add 3 34,.load 141 3,
    .const 3 301,.bin 3 .mul 3 2,.load 140 3,.bin 3 .add 3 1,.load 147 3,.bin 172 .add 36 9]

end
end XYSort.RAM.Request
end

-- Solutions.GramSample
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
structure Sampled (S : Fast.Scheme) (H : ℕ) (s z : Data) (tag : Fin M → Fin (matchingCount n))
    (P Q : Fin M → IndexPair n) (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n)
    (G J : Finset (Fin M)) (α : Fin M → Fin M → ℚ) (L : Bins.Layout (Bins.enumTimes (G∪J)) δ)
    {l : ℕ} (rowsPart : RowPartition ((selectedPlan tag P Q D T hp G J α L).kept n (Hpar n)
      (goodRows tag P Q D T hp)) ((selectedPlan tag P Q D T hp G J α L).block (Hpar n)) l)
    (e : Order (selectedPlan tag P Q D T hp G J α L) n)
    (y : (physical n (selectedPlan tag P Q D T hp G J α L)
      (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n) : Prop where
  survey : Surveyed S H s z tag P Q D T hp G J α L e
  part : PartitionAt z n rowsPart
  widths : ∀ i, z.mem (Cut.Columns.destination n i.val)=
    ((selectedPlan tag P Q D T hp G J α L).cols (Hpar n) digitRounds (rowsPart.id i)).card
  input : Valid (selectedPlan tag P Q D T hp G J α L) n (Hpar n) (digitDepth n) digitRounds
    (goodRows tag P Q D T hp) Subtype.val (inputs tag P Q D T hp)
    (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
  bins : z.reg 172=L.N
  source : z.reg 81=(sources D T).card
  rank : z.reg 141=J.card
  width : z.reg 140=fullWidth S H n (sources D T).card J.card
  depth : z.reg 147=fullDepth S H n (sources D T).card J.card
  reduced : (physical n (selectedPlan tag P Q D T hp G J α L)
    (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Reduces P Q
  bounds : BlockDraw.Bounds n (physical n (selectedPlan tag P Q D T hp G J α L)
    (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e)
  total : (∑ i, (physical n (selectedPlan tag P Q D T hp G J α L)
    (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).q i)≤30002*n
  gen : Generalizes (physical n (selectedPlan tag P Q D T hp G J α L)
    (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e) n y
  calls : ∀ i, BlockDraw.Produced y z i

def sampleStage := Cmd.seq BlockDraw.sample (straight fetchGram)

end
end XYSort.RAM.Request
end

-- Solutions.PColRead
section
namespace XYSort.RAM.PCols
open MS Finset
variable {n M k : ℕ} {D : Model n M k} {s z : Data}
def readOps : List Prim := [
  .bin 3 .sub 2 1,.bin 4 .mul 0 0,.bin 4 .mul 4 4,.bin 4 .mul 4 0,.const 5 29,.bin 5 .mul 5 4,
  .bin 5 .add 5 3,.load 5 5,.const 6 223,.bin 6 .mul 6 4,.bin 6 .add 6 5,.load 6 6,.const 7 243,
  .bin 7 .mul 7 4,.bin 7 .add 7 6,.load 6 7,.const 7 217,.bin 7 .mul 7 4,.bin 7 .add 7 5,
  .load 7 7,.bin 7 .sub 7 1,.const 8 219,.bin 8 .mul 8 4,.bin 8 .add 8 7,.load 8 8,.const 10 30,
  .bin 10 .mul 10 4,.bin 8 .add 8 1,.bin 8 .add 10 8,.load 8 8]

end XYSort.RAM.PCols
end

-- Solutions.PColMark
section
namespace XYSort.RAM.PCols
open MS Finset
variable {n M k : ℕ} {D : Model n M k} {s z : Data}
def writeOps : List Prim := [
  .const 10 260,.bin 10 .mul 10 4,.bin 11 .add 10 6,.store 11 1,.bin 10 .add 10 4,
  .bin 11 .add 10 3,.store 11 8,.bin 10 .add 10 4,.bin 11 .add 10 3,.store 11 6]

def visit := Cmd.seq (straight readOps) (straight writeOps)

def markers := Cmd.seq (.const 2 1) (rangeLoop 2 141 1 visit)

end XYSort.RAM.PCols
end

-- Solutions.PColCopy
section
namespace XYSort.RAM.PCols
open MS BlockDraw Cut
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
def copyOps : List Prim := [.bin 2 .sub 10 1,.bin 2 .add 12 2,.load 2 2,
  .bin 2 .add 13 2,.load 2 2,.bin 3 .add 14 142,.store 3 2,.bin 142 .add 142 1]

def copy := rangeLoop 10 11 1 (straight copyOps)

end XYSort.RAM.PCols
end

-- Solutions.PColDir
section
namespace XYSort.RAM.PCols
open MS BlockDraw Cut
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
def dirOps : List Prim := [
      .bin 2 .sub 25 1,.bin 3 .mul 0 0,.bin 4 .mul 3 3,.bin 4 .mul 4 0,
      .const 5 240,.bin 5 .mul 5 4,.bin 5 .add 5 2,.load 5 5,
      .const 6 263,.bin 6 .mul 6 4,.bin 6 .add 6 2,.const 7 260,
      .bin 7 .mul 7 4,.bin 7 .add 7 5,.load 7 7,.bin 8 .add 2 9]

def openOps : List Prim := [
      .bin 2 .add 142 1,.store 6 2,.const 10 1,.const 12 201,
      .bin 12 .mul 12 4,.bin 12 .add 12 8,.bin 11 .add 12 3,.load 11 11,
      .load 12 12,.const 13 242,.bin 13 .mul 13 4,.bin 5 .mul 5 3,
      .bin 13 .add 13 5,.const 14 265,.bin 14 .mul 14 4]

end XYSort.RAM.PCols
end

-- Solutions.PColGather
section
namespace XYSort.RAM.PCols
open MS Finset BlockDraw
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
def one := Cmd.seq (straight dirOps) (.ifLE 7 9 (.store 6 9) (.seq (straight openOps) copy))

end XYSort.RAM.PCols
end

-- Solutions.PColList
section
namespace XYSort.RAM.PCols
open MS Finset BlockDraw
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
def pack := Cmd.seq (.const 25 1) (.seq (.const 142 0) (rangeLoop 25 38 1 one))

def gather := Cmd.seq markers pack

end XYSort.RAM.PCols
end

-- Solutions.PColRoom
section
namespace XYSort.RAM.PCols
open MS FP Fast FP.GB Cross Filter
variable {n K k q x p m N : ℕ} {S : Scheme}
structure Span (S : Scheme) (K n x q k m N : ℕ) : Prop where
  hn : 5000≤n
  rows : 0<x
  count : x≤n
  pos : 0<k
  dim : k≤q
  src : q≤2*n
  width : 0<K^m
  small : K^m≤n
  word : n^11<N
  enough : Enough S K (depth S.n (x+q)) m N
  area : n^6+GridMul.size S K (depth S.n (x+q)) m<N

end XYSort.RAM.PCols
end

-- Solutions.PColMarshal
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP
variable {n K k q x m : ℕ} {S : Scheme} {s z : Data}
def preOps : List Prim := [
      .bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.bin 23 .mul 2 2,
      .const 22 24,.bin 22 .mul 22 2,.const 144 310,.bin 144 .mul 144 2,
      .bin 148 .add 81 9,.bin 143 .add 141 9,.bin 141 .add 142 9,.bin 122 .add 142 81,
      .bin 124 .add 140 9]

def prepare := Cmd.seq (straight preOps) (marshal 22 148 144 9)

def preTime (x q w : ℕ) := 13+marshalTime x q w

end XYSort.RAM.PCols
end

-- Solutions.PColGrid
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP
variable {n K k q x m : ℕ} {S : Scheme}
local notation "d" => (depth (Scheme.n S) (x+q))
def gridOps : List Prim := [
      .bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.bin 80 .add 100 9,
      .bin 81 .add 147 9,.bin 82 .add 142 9,.bin 83 .add 148 9,.bin 84 .add 143 9,
      .bin 85 .add 140 9,.bin 86 .add 101 9,.bin 87 .mul 2 0,.const 88 310,
      .bin 88 .mul 88 2,.bin 89 .mul 148 140,.bin 90 .add 140 9,.const 91 312,
      .bin 91 .mul 91 2,.bin 92 .mul 143 140,.bin 93 .add 140 9,.const 94 311,
      .bin 94 .mul 94 2,.bin 95 .mul 143 140,.bin 96 .add 140 9]

noncomputable def product (S : Scheme) (K : ℕ) :=
  Cmd.seq (GridMul.measure S) (.seq (straight gridOps) (GridMul.mul S K))

def prodTime (S : Scheme) (K x q m : ℕ) := GridMul.measureCost (depth S.n (x+q))+
  (23+GridMul.cost S K (depth S.n (x+q)) m)

end XYSort.RAM.PCols
end

-- Solutions.PColProduct
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data}
noncomputable def execute (S : Scheme) (K : ℕ) :=
  Cmd.seq rawSamples (.seq prepare (product S K))

def executeTime (S : Scheme) (K n x q m : ℕ) :=
  rawSamplesCost n q x+(preTime x q (K^m)+prodTime S K x q m)

end XYSort.RAM.PCols
end

-- Solutions.PColSession
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data}
def saveOps : List Prim := [.bin 149 .add 34 9,.bin 150 .add 35 9,.bin 151 .add 38 9]

def restoreOps : List Prim := [.bin 34 .add 149 9,.bin 35 .add 150 9,.bin 38 .add 151 9,
  .bin 81 .add 148 9,.bin 141 .add 143 9]

noncomputable def session (S : Scheme) (K : ℕ) :=
  Cmd.seq (straight saveOps) (.seq (execute S K) (straight restoreOps))

def sessionTime (S : Scheme) (K n x q m : ℕ) := 3+(executeTime S K n x q m+5)

end XYSort.RAM.PCols
end

-- Solutions.PColBuild
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
noncomputable def build (S : Scheme) (K : ℕ) :=
  Cmd.seq gather (.ifLE 142 9 .skip (session S K))

def buildTime (S : Scheme) (K n x q m : ℕ) :=
  100*n^2 + if x=0 then 2 else 2+sessionTime S K n x q m

end XYSort.RAM.PCols
end

-- Solutions.PColFrozen
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset Filter Cross FP.GB
open Cut Cut.Columns Blocks
variable {n K k q x m M W T : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
structure DataAt (s : Data) (D : Model n M k) (W : ℕ)
    (d : ℤ) (N : Matrix (Fin D.total) (Fin k) ℤ) : Prop where
  ready : Ready s D
  den : 0<k → Code s W (300*n^5+k*W) d
  numbers : Rect s W (311*n^5) (k*W) W N

structure Fractions (D : Model n M k) (q : ℕ)
    (d : ℤ) (N : Matrix (Fin D.total) (Fin k) ℤ) : Prop where
  positive : 0<d
  small : d.natAbs<2^ratioHeight n q
  size : ∀ i j, (N i j).natAbs<2^ratioHeight n q
  col : ∀ i j, D.block j=D.id i → D.column j<D.F.q i
  quotient : ∀ i (act : D.live (D.id i)) (r : Fin (D.draws i)) (j : Fin k), D.block j=D.id i →
    ∀ x : Fin (D.F.q i), x.val=D.column j →
      (N (D.index i act r) j:ℝ)/d=D.F.sampled D.y i r x

def Frozen (s : Data) (D : Model n M k) (q W : ℕ) :=
  ∃ d N, Fractions D q d N ∧ DataAt s D W d N

section
end
end XYSort.RAM.PCols
end

-- Solutions.PColRate
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset Filter Cross FP.GB
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
set_option exponentiation.threshold 1300
noncomputable def buildFactor (S : Scheme) (K : ℕ) := 50120+gramFactor S K

end XYSort.RAM.PCols
end

-- Solutions.PColFinal
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset Filter Cross FP.GB
open Cut Cut.Columns Blocks
variable {n K k q m M W T : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
structure Admissible (S : Scheme) (K n : ℕ) : Prop where
  span : ∀ P : Program, capFactor S K≤P.factor →
    ∀ q k x, q≤sourceLimit n → 0<k → k≤q → 0<x → x≤liveLimit n q →
      Span S K n x q k (arena S K n q k).m (radix P n)
  cost : ∀ q k x, q≤sourceLimit n → k≤q → (0<x → 0<k) →
      x≤liveLimit n q → buildTime S K n x q (arena S K n q k).m ≤ buildFactor S K*n^2
  width : ∀ q k, q≤sourceLimit n → 0<k → k≤q → (arena S K n q k).q ≤ n

section
end
end XYSort.RAM.PCols
end

-- Solutions.GramPivot
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
structure Supported (S : Fast.Scheme) (H n : ℕ) (U : Program) : Prop extends Phase S H n U where
  ad : PCols.Admissible S H n
  live : ∀ u≤sourceLimit n, PCols.liveLimit n u≤n

end
end XYSort.RAM.Request
end

-- Solutions.DualAPI
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {R : ℕ → Fin q → ℤ} {G : Vertex n → Fin q → ℤ}
def slot (σ : Fin q ≃ ↥(sources D T)) (e : Fin g → Fin M) (j : Fin (q+g)) :
    MixedCoord n M K :=
  if h : j.val<q then .inl (σ ⟨_,h⟩).val else .inr (e ⟨j.val-q,by omega⟩)

noncomputable def fullMap (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) (e : Fin g → Fin M) (x : Vertex n) :=
  let p := proposals tag P Q D T
  (Forest.scan (left hp p) (right hp p) (fun k => (Cross.step hp p k).z) (4*M)).pot x ∘
    slot (orderedSrc D T) e

def extra (n h : ℕ) := h+32*n+1

def Double (s : Data) (h : ℕ) (R : ℕ → Fin q → ℤ) (G : Vertex n → Fin q → ℤ) :=
  ∃ (S : Forest.State (Vertex n) (Fin q)) (F : ℕ → Fin q → ℤ) (m k : ℕ),
  S.pot=G ∧ (∀ x ∈ roots S, ∀ i, S.pot x i=0) ∧ s.mem (sizePtr n h)=k ∧
    Built s h (Propose.enc n) S F m k univ ∧ ∃ U V : ℕ → Fin q → ℤ,
    Packets s n (packetBase n h) k R U ∧ Packets s n (extra n h) k R V ∧
    ∀ j<k, F (ticket s h j)=U j+V j

def Compiled (s : Data) (_tag : Fin M → Fin (matchingCount n)) (_P _Q : Fin M → IndexPair n)
    (G : Vertex n → Fin q → ℤ) : Prop :=
  ∃ U : Vertex n → Fin q → ℤ, Layer s (100*n^5) (bank q (fun _ : Vertex n => 0)) U ∧
    Double s (101*n^5) (bank q U) G

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualRead
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
def occ : List Prim :=
  [.bin 4 .mul 0 0,.bin 5 .mul 4 4,.const 6 3,.bin 6 .mul 6 5,
   .bin 6 .add 6 2,.load 6 6,.bin 6 .mul 6 4,.const 7 4,.bin 7 .mul 7 5,
   .bin 7 .add 7 6,.bin 7 .add 7 3,.load 19 7]

def gapOp : List Prim :=
  [.bin 4 .mul 0 0,.bin 4 .mul 4 4,.bin 4 .mul 4 0,.const 5 217,.bin 5 .mul 5 4,
   .bin 5 .add 5 19,.load 11 5,.bin 4 .div 11 11,.bin 4 .mul 55 4,.bin 11 .add 11 4]

def pick := Cmd.seq (straight occ) (straight gapOp)

def splitAux : List Prim :=
  [.bin 2 .div 47 36,.bin 3 .rem 47 36,.bin 4 .add 38 2,.bin 4 .add 32 4,
   .load 12 4,.const 13 1,.const 14 0]

def auxLabel := Cmd.seq (straight splitAux) pick

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualConsult
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
def choose := Cmd.seq (straight loadKey)
  (.ifLE 3 9 (.const 11 0) (.seq (.bin 3 .sub 3 1) pick))

def keepGap := Cmd.seq (straight gapOp) (.bin 20 .mul 47 11)

def endGap : List Prim := [.bin 12 .add 20 9,.bin 13 .sub 1 47,.const 14 1]

def gapHeavy := Cmd.seq keepGap (.seq keyChoice (.seq choose (straight endGap)))

def lightEnd : List Prim := [.const 12 0,.const 13 1,.const 14 0]

def gapLight := Cmd.seq (straight gapOp) (straight lightEnd)

def route := Cmd.ifLE 8 9 gapLight gapHeavy

def extraLabel := Cmd.seq (straight splitTicket)
  (.seq (straight Batch.loadOps) (.seq (straight hints) route))

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualLayers
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
variable {b a j r : ℕ} {cmd : Cmd} {l l' : ℕ → Vertex n} {ρ : ℕ → MixedCoord n M K → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
def shift : List Prim := [.const 2 16,.bin 2 .mul 2 0,.bin 44 .add 44 2,.bin 44 .add 44 1]

def compileBoth := Cmd.seq (compileLayer produce) (.seq (straight shift) (emit extraLabel))

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualSetup
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
def readMeta : List Prim :=
  [.bin 2 .mul 0 0,.bin 2 .mul 2 2,.bin 2 .mul 2 0,.const 3 20,.bin 3 .mul 3 2,
   .load 54 3,.bin 3 .add 3 1,.load 50 3,.bin 3 .add 3 1,.load 55 3,.bin 3 .add 3 1,
   .load 53 3,.bin 49 .add 55 35,.bin 51 .add 35 9,.bin 52 .add 38 9]

def putMeta : List Prim := [.bin 34 .add 53 9,.bin 35 .add 51 9,.bin 38 .add 52 9]

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualStages
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
def leftStage := Cmd.seq (straight setupAux) (compileLayer auxLabel)

def rightStage := Cmd.seq (straight setupMain) compileBoth

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualCompiler
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
def compile := Cmd.seq (straight readMeta) (.seq leftStage (.seq rightStage (straight putMeta)))

end XYSort.RAM.Gap.Dual
end

-- Solutions.GapColData
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw
variable {n M m h q p : ℕ} {s z : Data}
structure Guide (m : ℕ) where
  bin : Fin m → ℕ
  block : Fin m → ℕ
  repr : Fin m → ℕ → Fin m
  col : Fin m → ℕ → ℕ

def table (n : ℕ) := 248*n^5

def word (n r c : ℕ) := table n + (r*n^2+c)

structure Located (n : ℕ) (s : Data) (L : Guide m) : Prop where
  bins : ∀ i, s.mem (220*n^5+i.val)=L.bin i
  bin : ∀ i, L.bin i<n^2
  id : ∀ i, s.mem (243*n^5+L.bin i)=L.block i
  block : ∀ i, L.block i<n^2
  record : ∀ i : Fin m, s.mem (219*n^5+i.val)=Bins.record n i.val
  ptr : ∀ i t, t<digitRounds →
    s.mem (Bins.record n i.val+(2+t))=Bins.record n (L.repr i t).val
  num : ∀ i t, t<digitRounds →
    s.mem (Columns.repAddress n (L.repr i t).val t)=L.col i t+1
  col : ∀ i t, t<digitRounds → L.col i t<n^2

end XYSort.RAM.GCols
end

-- Solutions.GapColSelect
section
namespace XYSort.RAM.GCols
open MS Cut Finset
variable {n M m q p R b x : ℕ} {s z : Data} {L : Guide m}
def prepare : List Prim :=
  [.bin 3 .mul 0 0,.bin 3 .mul 3 3,.bin 3 .mul 3 0,.const 22 219,.bin 22 .mul 22 3,
   .const 23 220,.bin 23 .mul 23 3,.const 24 243,.bin 24 .mul 24 3,
   .const 25 30,.bin 25 .mul 25 3,.const 26 2500,.bin 27 .add 62 64]

def read : List Prim := [.bin 3 .sub 2 1,.bin 4 .div 3 26,.bin 5 .rem 3 26,.const 6 2,.bin 5 .add 6 5,
  .bin 6 .add 22 4,.load 6 6,.bin 6 .add 6 5,.load 6 6,.bin 6 .add 6 5,.bin 6 .add 25 6,.load 6 6,
  .bin 7 .add 23 4,.load 7 7,.bin 7 .add 24 7,.load 7 7,.bin 8 .add 27 4]

end XYSort.RAM.GCols
end

-- Solutions.GapColMatch
section
namespace XYSort.RAM.GCols
open MS Cut
variable {n m q p b x : ℕ} {s z : Data} {L : Guide m}
def testOps : List Prim := [.bin 3 .add 67 1,.bin 6 .sub 6 3,.bin 7 .sub 7 66]

def bump : List Prim := [.load 3 8,.bin 3 .add 3 1,.store 8 3]

def test := Cmd.seq (straight testOps) (.ifLE 6 9 (.ifLE 7 9 (straight bump) .skip) .skip)

def check := Cmd.seq (straight read) test

end XYSort.RAM.GCols
end

-- Solutions.DualGather
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
variable {n p b t x y a h k q j : ℕ} {s z : Data} {cmd : Cmd}
  {R F : ℕ → Fin q → ℤ} [NeZero p] {v : Fin q → ZMod p}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
def shiftExtra : List Prim := [.const 2 16,.bin 2 .mul 2 0,.bin 19 .add 19 2,.bin 19 .add 19 1]

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualForward
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
variable {n p q a h k d r j : ℕ} {s z : Data} {G B : Vertex n → Fin q → ℤ}
  {v : Fin q → ZMod p}
def lastPass := Cmd.seq (straight (selectOps false)) (.seq (loopOver 22 gather)
  (.seq (straight shiftExtra) (.seq (loopOver 22 gather) evalPath)))

def runBoth := Cmd.seq (evaluate true) lastPass

section
variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
end
def forwardCode := Cmd.seq (straight regsOps) (.seq clean (.seq (transfer false) (.seq runBoth finish)))

end XYSort.RAM.Gap.Dual
end

-- Solutions.GapColIndicate
section
namespace XYSort.RAM.GCols
open MS Cut Finset
variable {n m q p b x M : ℕ} {s z : Data} {L : Guide m}
def eraseOps : List Prim := [.bin 3 .sub 2 1,.bin 3 .add 62 3,.store 3 9]

def erase := each 61 (straight eraseOps)

def indicate := Cmd.seq (straight prepare) (.seq erase (each 68 check))

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
open Gap Cross Signed
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {G : Vertex n → Fin (q+m) → ℤ}
def project := Cmd.seq indicate Dual.forwardCode

end XYSort.RAM.GCols
end

-- Solutions.GapColEval
section
namespace XYSort.RAM.GCols
open PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
variable {n M q p a : ℕ} [NeZero p] {Φ : Input n → Fin q → ℤ}
  {P Q : Fin M → IndexPair n}
def pairOps (src : ℕ) : List Prim :=
  [.bin 4 .div src 0,.bin 5 .rem src 0,.bin 4 .add 62 4,.load 4 4,.bin 5 .add 0 5,
   .bin 5 .add 62 5,.load 5 5,.bin 4 .add 4 5,.bin 4 .rem 4 60]

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
def evaluate := Cmd.seq (straight (pairOps 16)) (.seq (.bin 6 .add 4 9)
  (.seq (straight (pairOps 17)) (straight [.bin 6 .add 6 60,.bin 6 .sub 6 4,.bin 6 .rem 6 60])))

end XYSort.RAM.GCols
end

-- Solutions.GapColRows
section
namespace XYSort.RAM.GCols
open MS Cut Gap BlockDraw
variable {M n m q p R b x j : ℕ} {s z : Data}
  {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {F : Family M} {y : F.Tape n} {ids : Fin F.ℓ → ℕ}
structure Samples (n : ℕ) (s : Data) {F : Family M} (y : F.Tape n)
    (ids : Fin F.ℓ → ℕ) : Prop where
  count : ∀ i : Fin F.ℓ, s.mem (Columns.destination n i.val)=F.q i
  block : ∀ i : Fin F.ℓ, s.mem (aid n i.val)=ids i
  draws : ∀ i, Produced y s i
  rows : ∀ i j, s.mem (elt n (ids i) j.val)=(F.row i j).val

def loadOps : List Prim := [.bin 3 .sub 74 1,.bin 3 .add 69 3,.load 3 3,
  .bin 3 .add 70 3,.load 3 3,.bin 20 .add 1 3]

def load : Cmd := .seq (straight Batch.setupOps) (.seq (straight loadOps) (straight Batch.loadOps))

end XYSort.RAM.GCols
end

-- Solutions.GapColLoop
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap
variable {n k j m q p M : ℕ} {s z : Data}
def loop (j k : ℕ) (body : Cmd) := Cmd.seq (.const j 1) (rangeLoop j k 1 body)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
variable {F : Family M} {i : Fin F.ℓ} {b x : ℕ} {ids : Fin F.ℓ → ℕ}
def storeOps : List Prim := [.bin 3 .sub 74 1,.bin 3 .mul 3 73,.bin 3 .add 72 3,.store 3 6]

end XYSort.RAM.GCols
end

-- Solutions.GapColFill
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap
variable {n k m q p M R x : ℕ} {s z : Data}
  {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {F : Family M} {y : F.Tape n} {ids : Fin F.ℓ → ℕ} {i : Fin F.ℓ}
  {Φ : Signed.Input n → Fin (q+m) → ℤ} {v : Fin (q+m) → ZMod p}
def oneRow := Cmd.seq load (.seq evaluate (straight storeOps))

def fill := loop 74 71 oneRow

end XYSort.RAM.GCols
end

-- Solutions.GapColMachine
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap Cross Signed
structure Model (n M m q : ℕ) where
  F : Family M
  y : F.Tape n
  ids : Fin F.ℓ → ℕ
  L : Guide m
  tag : Fin M → Fin (matchingCount n)
  P : Fin M → IndexPair n
  Q : Fin M → IndexPair n
  G : Vertex n → Fin (q+m) → ℤ

variable {n M m q p R : ℕ} {s v z : Data} {D : Model n M m q}
structure Files (D : Model n M m q) (s : Data) : Prop where
  rows : Samples n s D.y D.ids
  loc : Located n s D.L
  links : Links s D.tag D.P D.Q
  map : Dual.Compiled s D.tag D.P D.Q D.G

def col := Cmd.seq project fill

end XYSort.RAM.GCols
end

-- Solutions.GapColBlock
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap
variable {n M m q p R : ℕ} {s v z : Data} {D : Model n M m q}
def beginCol : List Prim := [.bin 67 .sub 77 1,.bin 72 .add 80 67]

def build := Cmd.seq (straight beginCol) col

def block := loop 77 78 build

end XYSort.RAM.GCols
end

-- Solutions.GapColStart
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap
variable {n M m q p : ℕ} {s v z : Data} {D : Model n M m q}
def init : List Prim :=
  [.bin 73 .mul 0 0,.bin 3 .mul 73 73,.bin 3 .mul 3 0,.bin 60 .mul 3 3,
   .bin 61 .add 55 35,.const 62 247,.bin 62 .mul 62 3,.bin 63 .add 62 9,
   .bin 64 .add 55 9,.bin 65 .add 35 9,.const 68 2500,.bin 68 .mul 65 68,
   .bin 76 .add 38 9,.const 81 240,.bin 81 .mul 81 3,.const 82 201,.bin 82 .mul 82 3,
   .bin 83 .add 82 73,.const 84 200,.bin 84 .mul 84 3,.bin 84 .add 84 73,
   .const 85 242,.bin 85 .mul 85 3,.bin 86 .add 83 73,.const 87 248,.bin 87 .mul 87 3]

def loadBlock : List Prim :=
  [.bin 3 .sub 75 1,.bin 66 .add 81 3,.load 66 66,.bin 69 .add 82 3,.load 69 69,
   .bin 70 .mul 66 73,.bin 70 .add 85 70,.bin 71 .add 83 3,.load 71 71,
   .bin 78 .add 84 3,.load 78 78,.bin 80 .sub 69 86,.bin 80 .mul 80 73,.bin 80 .add 87 80]

end XYSort.RAM.GCols
end

-- Solutions.GapColAssemble
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap
variable {n M m q p : ℕ} {s z : Data} {D : Model n M m q}
def nextBlock := Cmd.seq (straight loadBlock) block

def generate := Cmd.seq (straight init) (loop 75 76 nextBlock)

end XYSort.RAM.GCols
end

-- Solutions.GapColGuide
section
namespace XYSort.RAM.GCols
open MS Blocks Finset Cut Cut.Columns
open scoped Classical
variable {n M b : ℕ} {G : Type} {A : Plan M G} {e : Order A n}
def fixedKeyAux (u : ℕ) (A : Plan M G) (n : ℕ) (i : Listed A.m) (r : ℕ) (hr : r<u) :
    A.cols (Hpar n) u (blockNo (A.cuts (Hpar n)) i.1.val) :=
  ⟨A.chosen i r,mem_union_right _ (mem_biUnion.mpr ⟨i.1,mem_filter.mpr ⟨mem_univ _,rfl⟩,
    mem_biUnion.mpr ⟨r,mem_range.mpr hr,mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i.2))⟩⟩)⟩

abbrev fixedKey := @fixedKeyAux M G digitRounds

def ordinal (n : ℕ) (A : Plan M G) (e : Order A n) (i : Listed A.m) (r : ℕ) :=
  if h : r<digitRounds then (e _ (fixedKey A n i r h)).val else 0

variable {F J : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
local notation "B" => (Bins.plan L α w rep r)
local notation "C" => (Plan.cuts B (Hpar n))
noncomputable def guide (n : ℕ) (L : Bins.Layout (Bins.enumTimes F) δ)
    {α : Fin M → Fin M → ℚ} {w : J → ℕ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)} {r : ℕ}
    (e : Order (Bins.plan L α w rep r) n) : Guide F.card :=
  ⟨L.idx,fun i => blockNo ((Bins.plan L α w rep r).cuts (Hpar n)) (L.idx i),cell L rep,
    fun i => ordinal n (Bins.plan L α w rep r) e (back L i)⟩

end XYSort.RAM.GCols
end

-- Solutions.GapColMath
section
namespace XYSort.RAM.GCols
open MS Blocks Finset Cut Cut.Columns Gap Cross Signed
open scoped Classical
variable {n M b q p m a k : ℕ} {G : Type} {A : Plan M G} {t : Fin M} {c : Fin M → G → ℤ}
noncomputable def gapInt (A : Plan M G) (n a : ℕ) (c : Fin M → G → ℤ) (t : Fin M) (x : A.Coord) :=
  ∑ i ∈ A.gapTerms (Hpar n) t, ∑ r ∈ range a,
    if A.chosen i r=x then c t (A.e i) else 0

end XYSort.RAM.GCols
end

-- Solutions.GapColEntry
section
namespace XYSort.RAM.GCols
open MS Blocks Finset Cut Cut.Columns Gap Cross Signed
open scoped Classical
variable {n M b q p m a k : ℕ} {G : Type} {A : Plan M G} {t : Fin M}
    {good : Finset (Fin M)} {g : Fin M → Fin q → ℤ}
    {F J : Finset (Fin M)} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {U : Vertex n → Fin (q+F.card) → ℤ} {c : Fin M → F → ℤ}
local notation "B" => (Bins.plan L α w rep r)
local notation "H" => (Hpar n)
local notation "V" => Blocks.Valid B n H (digitDepth n) digitRounds good Subtype.val g c
noncomputable def model (n : ℕ) (L : Bins.Layout (Bins.enumTimes F) δ)
    {α : Fin M → Fin M → ℚ} {w : J → ℕ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)} {r : ℕ}
    (c : Fin M → F → ℤ) (R : RowPartition ((Bins.plan L α w rep r).kept n (Hpar n) good)
      ((Bins.plan L α w rep r).block (Hpar n)) k)
    (e : Order (Bins.plan L α w rep r) n)
    (y : (physical n (Bins.plan L α w rep r) c R e).Tape n)
    (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (U : Vertex n → Fin (q+F.card) → ℤ) : Model n M F.card q :=
  ⟨physical n (Bins.plan L α w rep r) c R e,y,R.id,guide n L e,tag,P,Q,U⟩

end XYSort.RAM.GCols
end

-- Solutions.GapColRun
section
namespace XYSort.RAM.GCols
open MS Blocks Finset Cut Cut.Columns Gap Cross Signed
open scoped Classical
variable {n M k q p m : ℕ} {G : Type} {good : Finset (Fin M)}
noncomputable def gapMatrix (n : ℕ) (A : Plan M G) (c : Fin M → G → ℤ)
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k)
    (e : Order A n) (y : (physical n A c R e).Tape n) (i : Fin k) :
    Matrix (Fin (BlockDraw.count n (physical n A c R e) i))
      (Fin (A.cols (Hpar n) digitRounds (R.id i)).card) ℤ :=
  Matrix.of fun j x => gapInt A n digitRounds c (R.row i (y i j)) ((e (R.id i)).symm x).val

end XYSort.RAM.GCols
end

-- Solutions.GramBoth
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
def both (S : Fast.Scheme) (H : ℕ) := Cmd.seq (PCols.build S H) (.seq Dual.compile
  (.seq (.seq boosts (straight pushDims)) (.seq GCols.generate (straight popDims))))

def bothFactor (S : Fast.Scheme) (H : ℕ) := PCols.buildFactor S H + 34000007013

def ColumnFrame (n : ℕ) (v z : Data) :=
  ∀ j, j<n^6 → (j<24*n^5 ∨ 25*n^5≤j) → (j<100*n^5 ∨ 102*n^5≤j) →
    (j<247*n^5 ∨ 249*n^5≤j) → (j<260*n^5 ∨ 266*n^5≤j) → (j<310*n^5 ∨ 312*n^5≤j) →
    z.mem j=v.mem j

structure Panel (_h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y) (z : Data) : Prop where
  frame : ColumnFrame n v z
  ready : AllBlocks.Ready n q₀ J.card (f₀).card wid₀ D₀ rowsPart.id z
  count : z.reg 34=M
  bins : z.reg 172=(A₀).N
  weights : ∀ i<(A₀).N, z.mem (230*n^5+i)=(A₀).W i
  site : PCols.Site n z A₀ e r₀
  pivots : PCols.Frozen z m₀ q₀ (a₀).q
  files : GCols.Files view₀ z
  gaps : ∀ i : Fin l, ∀ j : Fin (BlockDraw.count n D₀ i), ∀ x,
    z.mem (GCols.word n (BlockDraw.off n D₀ i.val+j.val) x.val)=
      ((GCols.gapMatrix n A₀ C₀ rowsPart e y i j x:ZMod (n^10))).val

end
end XYSort.RAM.Request
end

-- Solutions.GramDelivered
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
open Endpt
def Delivered (P Q : Fin M → IndexPair n) (s z : Data) :=
  ∃ a b : Fin n → ℤ, (∀ i, 0≤a i ∧ 0≤b i) ∧ Function.Injective (val a b) ∧
    (∀ p, intVals a b p<2^modelBits n) ∧
    (univ.filter fun i => sumRank a b (P i)<sumRank a b (Q i)).card ≤ lossLimit n M ∧
    (∀ j<sampleLength n, z.mem (1+4*n^2+j)=s.mem (1+4*n^2+j)) ∧
    Base n z ∧ z.reg 50=n^3 ∧ z.reg 43=n^4 ∧
    WT.inputArray z (n^4) (toListNat a) (toListNat b)

end XYSort.RAM.Request
end

-- Solutions.RatioSlide
section
namespace XYSort.RAM.Ratio
open FP MS PJ PJ.GP
variable {n p q k i a b : ℕ} {x : ℤ}
def clip := Cmd.ifLE 37 6 (.bin 6 .add 37 9) .skip

def fetchOps : List Prim := [.bin 7 .add 39 6,.load 4 7]

def slideBit := Cmd.ifLE 36 2 (.seq (.bin 6 .sub 2 36) (.seq clip (straight fetchOps))) (straight zeros)

def slide := tabulate 35 46 slideBit

end XYSort.RAM.Ratio
end

-- Solutions.RatioCalls
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n p q k a b e i j l m r w N : ℕ} {x y : ℤ} {s z v : Data}
def slideOps (i j l m r : ℕ) : List Prim :=
  [.bin 35 .add r 9,.bin 36 .add l 9,.bin 37 .sub j 1,.bin 39 .add i 9,.bin 46 .add m 9]

def copy (i j l m r : ℕ) := Cmd.seq (straight (slideOps i j l m r)) slide

def arithOps (i j l m : ℕ) : List Prim :=
  [.bin 35 .add m 9,.bin 39 .add i 9,.bin 45 .add j 9,.bin 46 .add l 9]

def combine (sub : Bool) (i j l m : ℕ) := Cmd.seq (straight (arithOps i j l m)) (arith sub)

end XYSort.RAM.Ratio
end

-- Solutions.RatioPins
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n N : ℕ} {s z : Data}
def digitsOps (K : ℕ) : List Prim :=
  [.bin 2 .add 88 83,.bin 2 .add 2 84,.bin 2 .add 2 2,.const 3 15,.bin 2 .add 2 3,.const 3 K]

def powers (K : ℕ) := Cmd.seq (straight (digitsOps K)) GB.logLoop

def slots : List Prim :=
  [.bin 89 .add 6 9,.bin 90 .add 5 9,.bin 91 .add 7 9,
   .bin 92 .add 87 89,.bin 93 .add 92 89,.bin 94 .add 93 89,
   .bin 95 .add 94 89,.bin 96 .add 95 89,.bin 97 .add 96 89]

def tails : List Prim :=
  [.const 2 14,.bin 2 .mul 2 89,.bin 98 .add 87 2,.const 2 3,.bin 2 .mul 2 91,.bin 99 .add 98 2,
   .const 2 2,.bin 100 .add 83 2,.bin 101 .add 84 1,.bin 102 .add 100 84,.bin 103 .add 97 1]

def setup (K : ℕ) := Cmd.seq (powers K) (.seq (straight slots) (straight tails))

end XYSort.RAM.Ratio
end

-- Solutions.RatioBias
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n N i r : ℕ} {x D : ℤ} {s z : Data}
def promote := Cmd.seq (copy 82 80 9 87 89) (copy 81 80 9 92 89)

def bias (i : ℕ) := Cmd.seq (copy 87 89 i 93 89) (combine false 93 92 95 89)

end XYSort.RAM.Ratio
end

-- Solutions.RatioGuard
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n p a : ℕ} {x D : ℤ} {s : Data}
def guardOps : List Prim :=
  [.bin 2 .sub 95 1,.load 2 2,.bin 3 .sub 96 1,.load 3 3,.bin 62 .add 2 3]

def check := Cmd.seq (bias 83) (.seq (combine true 93 92 94 89) (straight guardOps))

end XYSort.RAM.Ratio
end

-- Solutions.RatioDividend
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n p a : ℕ} {x D : ℤ} {s : Data}
def dividend := Cmd.seq (bias 100) (copy 95 89 101 96 89)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
def divOps : List Prim :=
  [.bin 48 .add 98 9,.bin 49 .add 99 9,.bin 50 .add 90 9,.bin 51 .add 89 9,
   .bin 52 .add 96 9,.bin 53 .add 87 9,.bin 54 .add 97 9]

end XYSort.RAM.Ratio
end

-- Solutions.RatioDivider
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n : ℕ} {x D : ℤ} {s : Data}
noncomputable def divider (K : ℕ) :=
  Cmd.seq (straight divOps) (.seq (DV.divide K) DV.adjust)

end XYSort.RAM.Ratio
end

-- Solutions.RatioFinish
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n : ℕ} {x D : ℤ} {s z : Data}
noncomputable def finish (K : ℕ) :=
  Cmd.seq dividend (.seq (divider K) (copy 103 102 9 86 85))

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
noncomputable def branch (K : ℕ) :=
  Cmd.ifLE 62 9 (.seq (finish K) (.const 109 0)) (.const 109 1)

end XYSort.RAM.Ratio
end

-- Solutions.RatioRun
section
namespace XYSort.RAM.Ratio
open FP MS PJ
noncomputable def run (K : ℕ) := Cmd.seq (setup K) (.seq promote (.seq check (branch K)))

end XYSort.RAM.Ratio
end

-- Solutions.PColRow
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z : Data}
     {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
def rowOps : List Prim := [
      .bin 2 .sub 160 1,.bin 3 .sub 161 1,.bin 4 .sub 163 1,.bin 5 .sub 164 1,
      .bin 6 .add 3 5,.bin 7 .mul 192 193,.bin 6 .mul 6 7,.bin 2 .mul 2 193,
      .const 81 311,.bin 81 .mul 81 162,.bin 81 .add 81 6,.bin 81 .add 81 2,
      .const 82 300,.bin 82 .mul 82 162,.bin 82 .add 82 7,.bin 6 .mul 187 182,
      .bin 6 .mul 5 6,.bin 4 .mul 4 182,.bin 86 .add 181 6,.bin 86 .add 86 4,
      .bin 80 .add 193 9,.bin 83 .add 183 9,.bin 84 .add 184 9,.bin 85 .add 182 9,
      .bin 87 .add 185 9,.bin 88 .add 191 9]

end XYSort.RAM.PCols.Trial
end

-- Solutions.PColCell
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z : Data}
     {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
def update := Cmd.ifLE 109 9 .skip (.const 190 1)

noncomputable def cell (K : ℕ) := Cmd.seq (straight rowOps) (.seq (Ratio.run K) update)

end XYSort.RAM.PCols.Trial
end

-- Solutions.PColColumn
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z v : Data}
     {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
noncomputable def column (K : ℕ) := rangeLoop 164 186 1 (cell K)

end XYSort.RAM.PCols.Trial
end

-- Solutions.PColVisit
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z v : Data}
     {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
def chooseOps : List Prim := [.bin 2 .sub 160 1,
  .const 3 262,.bin 3 .mul 3 162,.bin 3 .add 3 2,.load 3 3,
  .const 163 261,.bin 163 .mul 163 162,.bin 163 .add 163 2,.load 163 163,.const 164 1]

noncomputable def choose (K : ℕ) :=
  Cmd.seq (straight chooseOps) (.ifLE 3 188 (.ifLE 188 3 (column K) .skip) .skip)

end XYSort.RAM.PCols.Trial
end

-- Solutions.PColSweep
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z v : Data}
     {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
noncomputable def sweep (K : ℕ) := rangeLoop 160 192 1 (choose K)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
def initOps : List Prim :=
  [.const 190 0,.const 160 1,.bin 162 .mul 0 0,.bin 162 .mul 162 162,.bin 162 .mul 162 0,
   .const 161 263,.bin 161 .mul 161 162,.bin 161 .add 161 180,.load 161 161]

end XYSort.RAM.PCols.Trial
end

-- Solutions.PColRun
section
namespace XYSort.RAM.PCols.Trial
open MS FP Finset
variable {n k M : ℕ} {D : Model n M k} {i : Fin D.F.ℓ} {s z v : Data}
     {j : Fin k} {x : Fin (D.F.q i)} {r : Fin (D.draws i)}
noncomputable def run (K : ℕ) := Cmd.seq (straight initOps) (.ifLE 161 9 .skip (sweep K))

end XYSort.RAM.PCols.Trial
end

-- Solutions.GapColGuard
section
namespace XYSort.RAM.GCols
open MS PJ.GP FP
variable {n p Q B a : ℕ} {s z : Data} {x : ℤ} [NeZero p]
def shrink : List Prim := [.bin 4 .sub 4 1,.bin 4 .shr 4 183]

def under := Cmd.ifLE 1 4 (straight shrink) .skip

def mark := Cmd.ifLE 4 9 .skip (.const 189 1)

def inspect := Cmd.seq readCmd (.seq (.bin 4 .add 8 10) (.seq under mark))

end XYSort.RAM.GCols
end

-- Solutions.GapColLift
section
namespace XYSort.RAM.GCols
open MS PJ.GP FP
variable {n S c a p B u off R : ℕ} {s z : Data}
def liftInit : List Prim :=
  [.bin 22 .mul 0 0,.bin 3 .mul 22 22,.bin 3 .mul 3 0,.bin 23 .mul 3 3,
   .const 24 248,.bin 24 .mul 24 3,.bin 27 .add 182 9,.bin 30 .add 184 9,
   .bin 140 .add 182 9,.const 155 1,.bin 156 .mul 186 187,.const 189 0]

def liftAddr : List Prim :=
  [.const 2 0,.bin 3 .sub 155 1,.bin 4 .div 3 187,.bin 5 .rem 3 187,
   .bin 4 .add 194 4,.bin 4 .mul 4 22,.bin 4 .add 4 5,.bin 29 .add 24 4,
   .bin 28 .mul 3 27,.bin 28 .add 181 28]

def liftOne := Cmd.seq (straight liftAddr) (.seq inspect encode)

def lift := Cmd.seq (straight liftInit) (rangeLoop 155 156 1 liftOne)

end XYSort.RAM.GCols
end

-- Solutions.PColBridge
section
namespace XYSort.RAM.PCols
open MS FP WLS Trial Finset
variable {n M k : ℕ}  {s v w z : Data} {D : Model n M k} {i : Fin D.F.ℓ}
def finish := Cmd.ifLE 190 9 .skip (.const 189 1)

noncomputable def oracle (K : ℕ) := Cmd.seq GCols.lift (.seq (Trial.run K) finish)

end XYSort.RAM.PCols
end

-- Solutions.GramPost
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
local notation "live₀" => (fun i => AllBlocks.active A₀ n (rowsPart.id i))
local notation "ker₀" => (PCols.kernel g₀ J)
local notation "den₀" => (PCols.den g₀ J)
structure Post (h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y) (z : Data) : Prop
    extends Panel h z where
  sys : System P Q D T F₀ f₀ (transforms tag P Q D T hp)
  val : Valid A₀ n (Hpar n) (digitDepth n) digitRounds F₀ Subtype.val g₀ C₀
  mass : ∀ i∈F₀, Forest.mass (g₀ i)+Forest.mass (C₀ i)≤n^4
  estimate : AllBlocks.Estimate n J.card D₀ y live₀
  labels : ∀ i, rowsPart.id i<16*n
  span : (A₀).N≤14*n
  width : PCols.ratioHeight n q₀+2≤wid₀
  room : (J.card+1)*wid₀≤2*n^2
  areas : q₀*J.card*wid₀≤4*n^3
  positive : 0<den₀
  fit : FP.Fits wid₀ den₀
  fits : ∀ i j, FP.Fits wid₀ (ker₀ i j)
  denominator : FP.Code z wid₀ (300*n^5+J.card*wid₀) den₀
  kernel : FP.Rect z wid₀ (312*n^5) (J.card*wid₀) wid₀ ker₀

def FitsPanel (S : Fast.Scheme) (H : ℕ) (body : Cmd) (d f : ℕ) : Prop :=
  ClockSafe body ∧ ClockDeterministic body ∧
  ∀ᶠ n : ℕ in atTop, ∀ (U : Program), f ≤ U.factor → Supported S H n U →
    ∀ (M : ℕ), M ≤ n^2 → ∀ (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
      (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
      (K : ℕ) (B : Batches tag P Q (lightR n) K) (D : HeavyData n M K) (T : RoundTape n)
      (hp : 0<n) (G J : Finset (Fin M)) (α : Fin M → Fin M → ℚ)
      (δ : Fin M → ℝ) (L : Bins.Layout (Bins.enumTimes (G∪J)) δ) (l : ℕ)
      (rowsPart : RowPartition ((selectedPlan tag P Q D T hp G J α L).kept n (Hpar n)
        (goodRows tag P Q D T hp)) ((selectedPlan tag P Q D T hp G J α L).block (Hpar n)) l)
      (e : Order (selectedPlan tag P Q D T hp G J α L) n)
      (y : (physical n (selectedPlan tag P Q D T hp G J α L)
        (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n) (s v z : Data),
      Recovered U s B D T hp G J α →
      ∀ h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y, Post h z →
      AllBlocks.Available U X Y (PCols.oracle H) (sources D T).card J.card
        (fullWidth S H n (sources D T).card J.card)
        (physical n (selectedPlan tag P Q D T hp G J α L)
          (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e)
        y rowsPart.id (fun i => AllBlocks.active (selectedPlan tag P Q D T hp G J α L)
          n (rowsPart.id i)) z →
      ∃ t≤d*budget n, ∃ out, Exec U X Y tape body z t out ∧ Delivered P Q z out

end
end XYSort.RAM.Request
end

-- Solutions.WLSGramKernel
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {n a l m q u j : ℕ} {s : Data}
def projectTime (C : Arena) (l q : ℕ) := 4*mulTime C l+gramInvTime C l q+mapTime C l

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSLeafCore
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix Projection NormalSolve TrialParams
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C : Arena} {n a m q u b H : ℕ} {Q : AugZ m q}
def bias (m a u : ℕ) : ℤ :=
  2^u+(2^factorBits m a-(m:ℤ))*2^(u-a)-2^(u-a-1)

def cutoff (m a : ℕ) : ℤ := 2^factorBits m a + 2^a/3

def leafCoreTime (C : Arena) (m : ℕ) := mulTime C m+3*mapTime C m

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSLeafCount
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix Finset
noncomputable section
variable {C : Arena} {n a m q u b p r t : ℕ} {Q : AugZ m q}
def scanTime (m : ℕ) := 2+((7+3)*m+2)

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSLeaf
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix Finset
noncomputable section
variable {C : Arena} {n a m q u b H : ℕ} {Q : AugZ m q} {flag : Bool}
def leafTime (C : Arena) (m : ℕ) := leafCoreTime C m+(scanTime m+7)

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSEmit
section
namespace XYSort.RAM.FP.WLS.Emit
open Stack MS
noncomputable section
variable {n x y p : ℕ} {s z : Data} {g : Grid} {c : Cmd} {M : Matrix (Fin x) (Fin y) ℤ}
  {P : Program} {X Y : Fin n → ℝ}
def time (x y p : ℕ) := 6+(4+((9+(32+1)+3)*(x*y*p)+2))

end
end XYSort.RAM.FP.WLS.Emit
end

-- Solutions.WLSPaint
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {n a m q l k d e x y u v : ℕ} {s z : Data} {R : ℕ}
  {A : SquareZ l} {c : Cmd} {Q : AugZ m q}
def paintTime (C : Arena) (l : ℕ) := Emit.time l l C.q

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSPaintLeaf
section
namespace XYSort.RAM.FP.WLS
open Stack MS Matrix
noncomputable section
variable {C : Arena} {R n a b m q u H : ℕ} {s z : Data} {Q : AugZ m q} {flag : Bool}
def leafNodeTime (C : Arena) (m q : ℕ) :=
  1+setupTime C m+(4*paintTime C m+(leafTime C m+
    (2+(1+setupTime C (m+q)+paintTime C (m+q)))))

end
end XYSort.RAM.FP.WLS
end

-- Solutions.WLSTree
section
namespace XYSort.RAM.FP.WLS.Tree
open Stack MS Matrix Projection NormalSolve TrialParams
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q a H r b p : ℕ} {F : Fin m → Fin q → ℝ} {w : Vec m}
    {Q : AugZ m q} {flag : Bool} {d : Fin m → ℤ}
structure DataOK (m q a H : ℕ) : Prop where
  hm : 0<m
  hq : q≤m
  hp : 0<H
  big : (2*(m:ℝ)+1)*(1000*H)≤2^a

end
end XYSort.RAM.FP.WLS.Tree
end

-- Solutions.WLSPlan
section
namespace XYSort.RAM.FP.WLS.Tree
open Stack MS Matrix Projection NormalSolve
noncomputable section
structure Plan where
  S : Fast.Scheme
  K : ℕ
  m : ℕ
  q : ℕ
  a : ℕ
  H : ℕ
  height : ℕ
  start : ℕ
  step : ℕ
  zero : ℕ
  scratch : ℕ
  span : ℕ
  table : ℕ

namespace Plan
def L (D : Plan) := D.m+D.q

def level (D : Plan) (r : ℕ) := ibits D.m D.q D.a (middle D.a (r-1))

def mult (D : Plan) (r : ℕ) := Fast.depth D.K (8*D.level r+16)

def prec (D : Plan) (r : ℕ) := D.K^D.mult r

def board (D : Plan) (r b : ℕ) : Arena :=
  ⟨D.S,D.K,D.mult r,D.L,D.level r,D.step,D.zero,b+D.scratch,b+D.span⟩

def limit (D : Plan) := D.start+4*D.height*D.span+D.span

def Valid (D : Plan) (r b : ℕ) :=
  r≤D.height ∧ D.start≤b ∧ b+4*r*D.span+D.span≤D.limit

def baseOK (D : Plan) (R : ℕ) :=
  ∀ r b, D.Valid r b → (D.board r b).Room R b (Schur.depth D.L+2) D.L

structure Room (D : Plan) (R : ℕ) : Prop where
  numeric : DataOK D.m D.q D.a D.H
  fits : D.baseOK R
  top : D.limit<R
  k : 2≤D.K
  clock : 2^D.height<R
  count : D.m*(2*D.H)<R
  leafLo : 0≤bias D.m D.a (grid D.m D.a 0)
  leafHi : bias D.m D.a (grid D.m D.a 0)<R
  testHi : cutoff D.m D.a<R

end Plan
end
end XYSort.RAM.FP.WLS.Tree
end

-- Solutions.WLSSchedule
section
namespace XYSort.RAM.FP.WLS.Tree
open Stack MS Matrix Projection NormalSolve
noncomputable section
structure Cost where
  leaf : ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ
  join : ℕ → ℕ

def Cost.time (T : Cost) : ℕ → ℕ
  | 0 => T.leaf+6
  | r+1 => T.left r+6+T.time r+(T.right r+6)+T.time r+(T.join r+6)

namespace Plan
end Plan
end
end XYSort.RAM.FP.WLS.Tree
end

-- Solutions.WLSTransfer
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS Matrix Projection
noncomputable section
variable {D : Plan} {n r b j k R : ℕ} {s z v : Data} {flag : Bool} {right : Bool}
  {M : SquareZ D.L} {Q : AugZ D.m D.q}
def sendTime (D : Plan) (r : ℕ) := Emit.time D.L D.L (D.prec r)+17

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSBranches
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS Matrix Projection
noncomputable section
variable {D : Plan} {n r b R : ℕ} {s z : Data} {flag : Bool} {Q : AugZ D.m D.q}
  {link : Link} {d e : Fin D.m → ℤ}
def leafCost (D : Plan) := leafNodeTime (D.board 0 0) D.m D.q+9

def leftCost (D : Plan) (r : ℕ) :=
  let C := D.board (r+1) 0
  paintTime C D.L+(mapTime C D.L+D.sendTime r)

def rightCost (D : Plan) (r : ℕ) :=
  let C := D.board (r+1) 0
  paintTime C D.L+(3*paintTime C D.L+(updateTime C D.L+D.sendTime r))

def joinCost (D : Plan) (r : ℕ) :=
  let C := D.board (r+1) 0
  paintTime C D.L+(paintTime C D.L+(mulTime C D.L+9))

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSFields
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS
noncomputable section
def fields : List ℕ :=
  [122,124,125,126,127,128,129,130,131,133,134,136,137,142,143,144,145,146,147,148,149,152,153,
    154,155,156,157,158]

variable {n a R : ℕ} {s z : Data} {xs : List ℕ} {right : Bool}
def page (D : Plan) (r : ℕ) := D.table+256*2^r

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSBoot
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS
noncomputable section
variable {D : Plan} {n r b t j R : ℕ} {s z : Data} {flag right : Bool}
def bootTime (D : Plan) (r : ℕ) := 7+3*fields.length+(6+setupTime (D.board r 0) D.L)

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSMachine
section
namespace XYSort.RAM.FP.WLS.Tree.Plan
open Stack MS Matrix Projection
noncomputable section
def costs (D : Plan) : Cost :=
  ⟨D.bootTime 0+D.leafCost,fun r => D.bootTime (r+1)+D.leftCost r,
    fun r => D.bootTime (r+1)+D.rightCost r,fun r => D.bootTime (r+1)+D.joinCost r⟩

variable {D : Plan} {n r b t R : ℕ} {s z : Data} {flag : Bool}
variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
def time (D : Plan) := D.costs.time D.height+2

end
end XYSort.RAM.FP.WLS.Tree.Plan
end

-- Solutions.WLSWork
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Projection NormalSolve Tree Filter
noncomputable section
structure Config where
  S : Fast.Scheme
  K : ℕ
  fast : (S.R:ℝ)<(S.n:ℝ)^(12/5:ℝ)
  large : 8^1000≤K
  power : ∃ k : ℕ, K=2^k

def firstAt (n : ℕ) := n^55

def lastAt (n : ℕ) := n^60

def stackAt (n : ℕ) := n^64

def zeroAt (n : ℕ) := n^53

def tableAt (n : ℕ) := n^54

def stride (n : ℕ) := n^20

def scratch (n : ℕ) := n^25

def span (n : ℕ) := n^30

def plan (C : Config) (n m q B H : ℕ) : Plan :=
  ⟨C.S,C.K,m,q,30*ell n,H,Nat.clog 2 (length m B H),stackAt n,stride n,zeroAt n,
    scratch n,span n,tableAt n⟩

def arena (C : Config) (n l a b : ℕ) : Arena :=
  ⟨C.S,C.K,Fast.depth C.K (8*b+16),l,b,stride n,zeroAt n,a+scratch n,a+span n⟩

def first (C : Config) (n m q B H : ℕ) :=
  arena C n (m+q) (firstAt n) (gbits m q (startBits m n B H+6*B+4))

def last (C : Config) (n m q B H : ℕ) :=
  arena C n (m+q) (lastAt n) (ibits m q (30*ell n) (finalBits (30*ell n) (length m B H) B))

def stage (A : Arena) (l : ℕ) :=
  setupTime A l+paintTime A l+mapTime A l+mulTime A l+scanTime l

def work (C : Config) (n m q B H : ℕ) :=
  let G := first C n m q B H
  let F := last C n m q B H
  let D := plan C n m q B H
  let l := m+q
  (ell n+1)^2+stage G l+stage F l+paintTime (D.board D.height 0) l+
    projectTime G l q+updateTime F l+D.time+Emit.time q 1 (outputWidth B)

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSFormula
section
namespace XYSort.RAM.FP.WLS.Block
open MS
noncomputable section
structure Context where
  n : ℕ
  m : ℕ
  q : ℕ
  H : ℕ
  B : ℕ
  t : ℕ
  r : ℕ
  large : 32≤n
  rows : m≤n
  cols : q≤m
  height : H≤n
  bits : B≤2*n
  output : t≤n^50
  rank : r≤Nat.clog 2 (length m B H)

structure Src (x : Context) (s : Data) : Prop where
  base : Base x.n s
  r : s.reg 176=x.r
  H : s.reg 177=x.H
  t : s.reg 179=x.t
  B : s.reg 183=x.B
  m : s.reg 186=x.m
  q : s.reg 187=x.q

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCalcVars
section
namespace XYSort.RAM.FP.WLS.Block
open MS Projection NormalSolve TrialParams
noncomputable section
def Context.T (x : Context) := length x.m x.B x.H

def Context.l (x : Context) := x.m+x.q

def Context.h (x : Context) := Nat.clog 2 x.T

def Context.i (x : Context) := startBits x.m x.n x.B x.H

def Context.p (x : Context) := inputWidth x.n x.m x.B x.H

def Context.w (x : Context) := outputWidth x.B

namespace Calc
end Calc
end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSCalcBoard
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Projection NormalSolve Tree
noncomputable section
namespace Context
def D (C : Config) (x : Context) := plan C x.n x.m x.q x.B x.H

def G (C : Config) (x : Context) := first C x.n x.m x.q x.B x.H

def F (C : Config) (x : Context) := last C x.n x.m x.q x.B x.H

def R (C : Config) (x : Context) := (D C x).board x.h (stackAt x.n)

end Context
namespace Calc
end Calc
end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSTrialRoom
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Context NormalSolve
noncomputable section
def zwidth (C : Config) (x : Context) := (G C x).q+(F C x).q+(R C x).q

structure Room (C : Config) (x : Context) (N : ℕ) : Prop where
  pos : 0<x.q
  lo : ell x.n≤x.B
  rank : x.r=0
  dest : x.t+x.q*x.w≤ inputAt x.n
  top : limit x.n<N
  input : inputAt x.n+x.m*x.q*x.p≤zeroAt x.n
  zero : zeroAt x.n+zwidth C x<tableAt x.n
  table : (D C x).page x.h+256<firstAt x.n
  gram : (G C x).Room N (firstAt x.n) (Schur.depth x.l+2) x.l
  endG : (G C x).limit≤lastAt x.n
  final : (F C x).Room N (lastAt x.n) (Schur.depth x.l+2) x.l
  endF : (F C x).limit≤stackAt x.n
  tree : (D C x).Room N
  endD : (D C x).limit≤limit x.n

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.WLSOneTrial
section
namespace XYSort.RAM.FP.WLS.Block
open MS Stack Context NormalSolve
noncomputable section
def Input (x : Context) (s : Data) (M : Fin x.m → Fin x.q → ℝ) :=
  FitsInput M x.B ∧ Rect s x.p (inputAt x.n) (x.q*x.p) x.p (inputZ M x.i)

def Outcome (x : Context) (s z : Data) : Option (Fin x.q → ℤ) → Prop
  | none => Keep s z ∧ z.reg 140=0 ∧ z.reg 141=x.B ∧ Frame x.n s z
  | some y => Returned x.n s z x.t x.B y

def OneTrial (C : Config) (cmd : Cmd) (k w : ℕ) :=
  ∀ (x : Context) (P : Program) (X Y : Fin x.n → ℝ), w≤P.factor →
    Room C x (radix P x.n) → ∀ (s : Data), Src x s →
    ∀ M : Fin x.m → Fin x.q → ℝ, Input x s M →
    ∃ z, Timed P X Y cmd s z (k*work C x.n x.m x.q x.B x.H) ∧
      Outcome x s z (actual M x.n x.B x.H)

end
end XYSort.RAM.FP.WLS.Block
end

-- Solutions.GramSettled
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
open Cut Cut.Columns
def gather (S : Fast.Scheme) (H : ℕ) :=
  Cmd.seq (buildPlan S H) (.seq Cut.Columns.command sampleStage)

def gatherFactor (S : Fast.Scheme) (H : ℕ) := setupTimeFactor S H + 98218

def Gathered (S : Fast.Scheme) (H : ℕ) (s z : Data) (tag : Fin M → Fin (matchingCount n))
    (P Q : Fin M → IndexPair n) (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n)
    (G J : Finset (Fin M)) (α : Fin M → Fin M → ℚ) (δ : Fin M → ℝ) : Prop :=
  ∃ (L : Bins.Layout (Bins.enumTimes (G∪J)) δ) (l : ℕ) (R : RowPartition
    ((selectedPlan tag P Q D T hp G J α L).kept n (Hpar n) (goodRows tag P Q D T hp))
    ((selectedPlan tag P Q D T hp G J α L).block (Hpar n)) l) (e : Order (selectedPlan tag P Q D T hp G J α L) n), ∃ y,
    Sampled S H s z tag P Q D T hp G J α L R e y

end
end XYSort.RAM.Request
end


