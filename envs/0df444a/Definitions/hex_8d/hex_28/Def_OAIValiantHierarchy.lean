-- Prove2me | Definitions.hex_8d.hex_28.Def_OAIValiantHierarchy
-- name    : OAIValiantHierarchy
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T22:05:43.24218+00:00
-- url     : https://prove2.me/theorems/8d28d6dd-2ccd-531e-a0ab-29d84b0f807c
-- title:
--   Arithmetic formulas and branching programs, and the classes VF, VBP, VP, VNP (OpenAI's Valiant hierarchy challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/ArithmeticHierarchy.lean` (openai/math, result family 379), except the first namespace block of that file (circuits and the predicates `IsVP`, `IsVNP`), which is already published as `Def_OAIVPVNP` and is imported here. The rest is copied unchanged, with that import in place of `import Mathlib`; every definition of the challenge elaborates to the same term.
--
--   The paper (p. 1): “Over a field $F$, we write $\mathsf{VF}_F$ and $\mathsf{VBP}_F$ for the polynomial-size formula and branching-program classes. In all four classes the number of variables and the output degree are polynomially bounded in the family index.” And (p. 1): “Valiant’s class $\mathsf{VNP}$ allows this summation [33]. Membership in $\mathsf{VP}$ requires a polynomial-size circuit for the resulting polynomial itself.” Section 2 (p. 4): “All polynomials are formal and commutative. A circuit over $F$ uses binary addition, subtraction, and multiplication gates. Its size $s$ counts the operation gates. A formula is a circuit with a tree of gate occurrences. We allow an arbitrary affine form in the input variables at each leaf, free of charge. An ABP sums products of affine edge labels along source–sink paths in a directed acyclic graph. Its size counts both vertices and edges. These input conventions preserve the polynomial-size classes for families of polynomially bounded arity. We impose no bound on the degree of intermediate computations.” Then (p. 5): “Finally, a family in $\mathsf{VNP}_F$ has the form $f_n(X) = \sum_{b\in\{0,1\}^{p(n)}} g_n(b, X)$ for a polynomially bounded $p(n)$ and $(g_n) \in \mathsf{VP}_F$.”
--
--   **Polynomial bounds and p-families.** `PolynomiallyBounded f` says that there are $A, d, N$ with $f(n) \le A n^d$ for all $n \ge N$. A `Family F σ` is a sequence of formal polynomials $p_n \in F[X_i : i \in \sigma(n)]$ over a variable type $\sigma(n)$ for each $n$. With each $\sigma(n)$ finite, `PFamily p` says that both the number of variables $|\sigma(n)|$ and the total degree of $p_n$ are polynomially bounded. The bundle declares these as `OAI.Computability.VPVNP.PolynomiallyBounded`, `OAI.Computability.VPVNP.Family` and `OAI.Computability.VPVNP.PFamily`; `Def_OAIVPVNP` declares its own copies, with the same defining formulas (such as `OAI.Computability.VPVNP.Valiant.Project.PFamily`), and `IsVP` and `IsVNP` use those.
--
--   **Formulas.** An `Expression F Input` is a binary tree: its leaves are field constants or input variables, and its internal nodes are additions, subtractions and multiplications. Its `cost` is the number of internal nodes, so leaves are free, and `expressionPolynomial` is the formal polynomial it computes. `Formula F σ` is such an expression with variables indexed by $\sigma$, and `Formula.polynomial` its polynomial. A leaf is a single variable or constant: an affine form is built from operation nodes, which are counted.
--
--   **Affine labels and branching programs.** An `Affine F σ` is a constant $c$ and coefficients $a_i$, standing for the polynomial $c + \sum_i a_i X_i$. `Rows F σ m` lists a directed acyclic graph on $m$ vertices in topological order: it starts with a single vertex, and each further vertex comes with a finite list of edges, each from an earlier vertex and carrying an affine label (several edges from the same vertex are allowed). `edgeCount` counts the listed edges. `values` gives each vertex a polynomial: the first vertex has value $1$, and each later vertex has the sum, over its listed edges, of the value at the edge's starting vertex times the edge's label (so $0$ if its list is empty). An `ABP` is such a graph with $m$ vertices and a chosen sink vertex; its `size` is $m$ plus the number of edges, and its polynomial is the value at the sink. The paper (pp. 4–5): “A circuit can evaluate a branching program in topological order, summing at each vertex the value at each predecessor times the connecting edge label.”
--
--   **The classes.** `IsVF p`: $p$ is a p-family and there are formulas $f_n$ computing $p_n$ whose cost is polynomially bounded. `IsVBP p`: $p$ is a p-family and there are branching programs $g_n$ computing $p_n$ whose size is polynomially bounded. A `PolynomialFamily F` is a sequence of finite variable types (`OAI.Hierarchy.PolynomialFamily.varsAt`) together with a family of polynomials over them. For a field $F$:
--
--   - `VF F` and `VBP F` are the sets of polynomial families satisfying `IsVF` and `IsVBP`;
--   - `OAI.Hierarchy.Valiant.VP F` and `OAI.Hierarchy.Valiant.VNP F` are the sets of polynomial families satisfying the predicates `IsVP` and `IsVNP` of `Def_OAIVPVNP`: a p-family computed by tables of polynomially many binary gates, with variables and constants free; and a p-family obtained from a `VP` family by summing over all settings in $\{0,1\}$ of polynomially many witness variables.
--
--   **Differences from the paper's conventions.** The paper allows an arbitrary affine form at each leaf of a formula free of charge. Here the leaves of formulas, and the free inputs of circuits, are single variables and field constants; the paper says its “input conventions preserve the polynomial-size classes for families of polynomially bounded arity” (p. 4). The graph-polynomial, border-complexity and projection notions of the paper are not defined.
-- source:
--   OpenAI, Paths, trees and grids separate Valiant's hierarchy, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/paper.pdf, pp. 1, 4–5, §1 and §2 (arithmetic formulas, branching programs, circuits and the classes VF, VBP, VP, VNP); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ArithmeticHierarchy.lean (result family 379), Apache License 2.0

import Definitions.hex_ca.hex_5b.Def_OAIVPVNP

/-! # Strict inclusions of nonuniform arithmetic complexity classes -/

namespace OAI

namespace Computability.VPVNP

def PolynomiallyBounded (f : ℕ → ℕ) : Prop :=
  ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

variable {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- A sequence of formal polynomials over `F` whose variable type `σ n` may depend on the index
`n`. -/
abbrev Family (F : Type*) [CommSemiring F] (σ : ℕ → Type) :=
  (n : ℕ) → MvPolynomial (σ n) F

/-- Both the number of variables and the total degree of the indexed polynomials are
polynomially bounded in the family index. -/
def PFamily (p : Family F σ) : Prop :=
  PolynomiallyBounded (fun n => Fintype.card (σ n)) ∧
    PolynomiallyBounded (fun n => (p n).totalDegree)

end Computability.VPVNP

namespace MatrixMultiplication.Arithmetic

inductive Expression (F Input : Type*) where
  | constant : F → Expression F Input
  | input : Input → Expression F Input
  | add : Expression F Input → Expression F Input → Expression F Input
  | sub : Expression F Input → Expression F Input → Expression F Input
  | mul : Expression F Input → Expression F Input → Expression F Input

namespace Expression

variable {F Input : Type*}

def cost : Expression F Input → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add e f => e.cost + f.cost + 1
  | .sub e f => e.cost + f.cost + 1
  | .mul e f => e.cost + f.cost + 1

end Expression
end MatrixMultiplication.Arithmetic

namespace LinearAlgebra.SpectralBooks

open MatrixMultiplication.Arithmetic MvPolynomial
noncomputable section

variable {F I : Type*} [Field F]

def expressionPolynomial : Expression F I → MvPolynomial I F
  | .constant z => C z
  | .input i => X i
  | .add e f => expressionPolynomial e + expressionPolynomial f
  | .sub e f => expressionPolynomial e - expressionPolynomial f
  | .mul e f => expressionPolynomial e * expressionPolynomial f

end
end LinearAlgebra.SpectralBooks

namespace Hierarchy
universe u
open scoped BigOperators
noncomputable section

abbrev Formula (F : Type u) (σ : Type) := MatrixMultiplication.Arithmetic.Expression F σ

/-- The formal polynomial computed by the expression tree. -/
abbrev Formula.polynomial {F : Type*} {σ : Type} [Field F] (f : Formula F σ) : MvPolynomial σ F :=
  LinearAlgebra.SpectralBooks.expressionPolynomial f

/-- The independent scalar coefficients of an affine-linear edge label. -/
structure Affine (F : Type u) (σ : Type) where
  constant : F
  coeff : σ → F

namespace Affine
variable {F : Type*} {σ : Type} [CommSemiring F]

def polynomial [Fintype σ] (l : Affine F σ) : MvPolynomial σ F :=
  MvPolynomial.C l.constant + ∑ i, MvPolynomial.C (l.coeff i) * MvPolynomial.X i

end Affine

/-- A DAG in topological order. A row with no incoming edges has value zero. -/
inductive Rows (F : Type u) (σ : Type) : ℕ → Type u where
  | source : Rows F σ 1
  | snoc {n : ℕ} (prev : Rows F σ n) (edges : List (Fin n × Affine F σ)) : Rows F σ (n + 1)

namespace Rows
variable {F : Type*} {σ : Type}

def edgeCount : {n : ℕ} → Rows F σ n → ℕ
  | _, .source => 0
  | _, .snoc prev edges => prev.edgeCount + edges.length

def values [CommSemiring F] [Fintype σ] : {n : ℕ} → Rows F σ n → Fin n → MvPolynomial σ F
  | _, .source => fun _ => 1
  | _, .snoc prev edges =>
      Fin.lastCases ((edges.map (fun e => prev.values e.1 * e.2.polynomial)).sum) prev.values

end Rows

/-- A finite topologically ordered branching program with a designated sink. -/
structure ABP (F : Type u) (σ : Type) where
  vertices : ℕ
  rows : Rows F σ vertices
  sink : Fin vertices

def ABP.size {F : Type*} {σ : Type} (g : ABP F σ) : ℕ := g.vertices + g.rows.edgeCount

def ABP.polynomial {F : Type*} {σ : Type} [CommSemiring F] [Fintype σ] (g : ABP F σ) : MvPolynomial σ F :=
  g.rows.values g.sink

variable {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- Polynomial-size formulas computing the terms of a polynomial family. -/
def IsVF (p : Computability.VPVNP.Family F σ) : Prop :=
  Computability.VPVNP.PFamily p ∧ ∃ f : ∀ n, Formula F (σ n),
    (∀ n, (f n).polynomial = p n) ∧ Computability.VPVNP.PolynomiallyBounded (fun n => (f n).cost)

/-- Polynomial-size affine branching programs computing the terms of a polynomial family. -/
def IsVBP (p : Computability.VPVNP.Family F σ) : Prop :=
  Computability.VPVNP.PFamily p ∧ ∃ g : ∀ n, ABP F (σ n),
    (∀ n, (g n).polynomial = p n) ∧ Computability.VPVNP.PolynomiallyBounded (fun n => (g n).size)

end
end Hierarchy


namespace Hierarchy

/-- The variable set can change with the family index. The four class predicates
below impose the polynomial bounds on arity, degree and computational size. -/
structure PolynomialFamily (F : Type*) [Field F] where
  varsAt : ℕ → Type
  finiteVariables : ∀ n, Fintype (varsAt n)
  polynomials : Computability.VPVNP.Family F varsAt

attribute [instance] PolynomialFamily.finiteVariables

def VF (F : Type*) [Field F] : Set (PolynomialFamily F) := {p | IsVF p.polynomials}

def VBP (F : Type*) [Field F] : Set (PolynomialFamily F) := {p | IsVBP p.polynomials}

end Hierarchy
end OAI

namespace OAI
namespace Hierarchy
namespace Valiant

open Computability.VPVNP.Valiant.Project

/-- Polynomial families computed by polynomial-size exact circuits. -/
def VP (F : Type*) [Field F] : Set (PolynomialFamily F) :=
  {p | IsVP p.polynomials}

/-- Polynomial families obtained by Boolean summation of a VP verifier. -/
def VNP (F : Type*) [Field F] : Set (PolynomialFamily F) :=
  {p | IsVNP p.polynomials}

end Valiant
end Hierarchy
end OAI


