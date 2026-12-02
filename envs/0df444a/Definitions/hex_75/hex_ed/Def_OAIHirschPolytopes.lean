-- Prove2me | Definitions.hex_75.hex_ed.Def_OAIHirschPolytopes
-- name    : OAIHirschPolytopes
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T19:48:08.045235+00:00
-- url     : https://prove2.me/theorems/75ede910-4273-5848-a67b-0f7960d4603e
-- title:
--   Simple rational polytopes, moves across low-dimensional faces, and the growth classes $n^{o(1)}$, $n^{\omega(1)}$ (OpenAI's Hirsch challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/Hirsch.lean` (openai/math, result family 380), copied unchanged, with the challenge's own Mathlib imports. The paper sets out its notions on p. 1: “The diameter is the maximum, over all pairs of vertices, of the length of a shortest path in the undirected vertex–edge graph. Our examples are *simple*, meaning that every vertex lies on exactly $d$ facets. We can even allow a move directly between any two vertices of a common face of dimension at most $s$. Write $\mathrm{dist}_s(v, w)$ for the minimum number of these moves, so that $\mathrm{dist}_1$ is the usual graph distance. For a positive function of $n$, the notations $n^{o(1)}$ and $n^{\omega(1)}$ mean that the ratio of its logarithm to $\log n$ tends to zero and to infinity, respectively.” Theorem 1.1 adds the objective, p. 1: “Moreover, there is a linear functional $x$ on each $P_n$, of positive range $\Delta x = \max_{P_n} x - \min_{P_n} x$”.
--
--   **Faces.** For a subset $P$ of a real vector space, a subset $F$ is a face (`IsFace`) if $F$ is convex and is an extreme subset of $P$: $F \subseteq P$, and whenever a point of $F$ lies in the open segment between two points of $P$, those points lie in $F$. The dimension of a set (`dim`) is the dimension of the linear span of its differences $x - y$. The facets of $P$ (`facets`) are the nonempty faces $F$ with $\dim F + 1 = \dim P$. $P$ is simple (`Simple`) if every extreme point of $P$ lies in exactly $\dim P$ facets.
--
--   **Inequality systems.** A system (`System`) assigns to each row $r$ a linear functional $a_r$ and a real number $b_r$; its body (`System.body`) is $\{x : b_r \le a_r(x) \text{ for all } r\}$.
--
--   **The move graph.** The vertices of $P$ (`Vertex`) are its extreme points. For $s \in \mathbb{N}$, `graph` is the graph on the vertices of $P$ in which $u \ne w$ are adjacent when some face of $P$ of dimension at most $s$ contains both.
--
--   **Polytopes.** A `Polytope` consists of a finite-dimensional real normed space with a basis, finitely many rows, and a system on them such that every $a_r$ takes rational values on the basis vectors, every $b_r$ is rational, and the body is compact and nonempty. The body need not be full-dimensional and the rows need not be irredundant. Its dimension (`Polytope.dimension`) is that of the body, its facet count (`Polytope.facetCount`) is the number of facets of the body as sets (not the number of rows), and `Polytope.dist` with parameter $s$ is the graph distance in the $s$-move graph, which by Mathlib's convention is $0$ between vertices that no walk joins.
--
--   **Objectives.** An `Polytope.Objective` is a linear functional $x$ together with a vertex at which $x$ attains its minimum over the body and a vertex at which it attains its maximum, the minimum being strictly smaller than the maximum. Its `Polytope.Objective.gap` between vertices $u, w$ is $|x(u) - x(w)|$ divided by the range $\max x - \min x$. An `Example` is a polytope together with an objective on it.
--
--   **Growth.** A sequence $s : \mathbb{N} \to \mathbb{N}$ is `Subpolynomial` if for every real $\varepsilon > 0$, $s(n) \le n^{\varepsilon}$ for all sufficiently large $n$, and `Superpolynomial` if for every real $e$, $n^{e} \le s(n)$ for all sufficiently large $n$.
--
--   *Formalization note.* `Subpolynomial` does not ask the sequence to be positive, while the paper defines $n^{o(1)}$ for a positive function; the statements that quantify over a move allowance assume it positive separately. The bundle does not define the diameter: the statements use Mathlib's `SimpleGraph.diam` of the move graph, which is $0$ for a disconnected graph, and state connectedness of the edge graph alongside. The polynomial Hirsch conjecture is likewise not a definition here; its negation is written out in the statement [`OAI.Geometry.Hirsch.not_polynomialHirsch`](https://prove2.me/theorems/6590f312-ed4b-50db-a549-750acade355b).
-- source:
--   OpenAI, Superpolynomial graph diameter of simple polytopes, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf, p. 1, §1 (diameter, simple rational polytopes, moves across faces, n^o(1) and n^ω(1)); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Hirsch.lean (result family 380), Apache License 2.0

import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Diam

/-! Face moves and diameter of bounded simple rational polytopes. -/

noncomputable section

open Set Filter Module

namespace OAI.Geometry.Hirsch

section Faces

variable {Space : Type} [AddCommGroup Space] [Module ℝ Space]

structure IsFace (body face : Set Space) : Prop where
  convex : Convex ℝ face
  extreme : IsExtreme ℝ body face

def dim (face : Set Space) : ℕ := finrank ℝ (vectorSpan ℝ face)

def facets (body : Set Space) : Set (Set Space) :=
  {face | IsFace body face ∧ face.Nonempty ∧ dim face + 1 = dim body}

def Simple (body : Set Space) : Prop :=
  ∀ point ∈ body.extremePoints ℝ, {face ∈ facets body | point ∈ face}.ncard = dim body

structure System (Space : Type) [AddCommGroup Space] [Module ℝ Space] (Row : Type) where
  normal : Row → Space →ₗ[ℝ] ℝ
  rhs : Row → ℝ

namespace System

variable {Row : Type} (sys : System Space Row)

def body : Set Space := {point | ∀ row, sys.rhs row ≤ sys.normal row point}

end System
end Faces

section Graph

variable {Space Row : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space]

abbrev Vertex (body : Set Space) := ↥(body.extremePoints ℝ)

def graph (body : Set Space) (moves : ℕ) : SimpleGraph (Vertex body) where
  Adj first last := first ≠ last ∧ ∃ face, IsFace body face ∧ dim face ≤ moves ∧
    first.val ∈ face ∧ last.val ∈ face
  symm := ⟨by rintro _ _ ⟨hn, face, hf, hd, hx, hy⟩; exact ⟨hn.symm, face, hf, hd, hy, hx⟩⟩
  loopless := ⟨fun _ hh => hh.1 rfl⟩

end Graph

structure Polytope where
  Space : Type
  [group : NormedAddCommGroup Space]
  [moduleSpace : NormedSpace ℝ Space]
  [finiteDim : FiniteDimensional ℝ Space]
  Coord : Type
  basis : Basis Coord ℝ Space
  Row : Type
  [finiteRow : Finite Row]
  sys : System Space Row
  rationalNormal : ∀ row coord, ∃ value : ℚ, sys.normal row (basis coord) = value
  rationalRhs : ∀ row, ∃ value : ℚ, sys.rhs row = value
  compact : IsCompact sys.body
  nonempty : sys.body.Nonempty

attribute [instance] Polytope.group Polytope.moduleSpace Polytope.finiteDim Polytope.finiteRow

namespace Polytope

variable (poly : Polytope)

abbrev body := poly.sys.body
abbrev V := Vertex poly.body
def dimension := dim poly.body
def facetCount := (facets poly.body).ncard
abbrev dist (moves : ℕ) := (graph poly.body moves).dist

structure Objective where
  lin : poly.Space →ₗ[ℝ] ℝ
  low : poly.V
  high : poly.V
  bounds : ∀ point ∈ poly.body, lin low.val ≤ lin point ∧ lin point ≤ lin high.val
  positive : lin low.val < lin high.val

def Objective.gap {poly : Polytope} (obj : poly.Objective) (first last : poly.V) : ℝ :=
  |obj.lin first.val - obj.lin last.val| / (obj.lin obj.high.val - obj.lin obj.low.val)

end Polytope

def Subpolynomial (seq : ℕ → ℕ) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∀ᶠ n : ℕ in atTop, (seq n : ℝ) ≤ (n : ℝ) ^ eps

def Superpolynomial (seq : ℕ → ℕ) : Prop :=
  ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ exponent ≤ (seq n : ℝ)

structure Example where
  poly : Polytope
  obj : poly.Objective

end OAI.Geometry.Hirsch


