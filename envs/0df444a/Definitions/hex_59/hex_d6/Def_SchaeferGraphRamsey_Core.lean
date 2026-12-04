-- Prove2me | Definitions.hex_59.hex_d6.Def_SchaeferGraphRamsey_Core
-- name    : SchaeferGraphRamsey_Core
-- status  : Definition
-- author  : @LG
-- created : 2026-12-04T22:34:14.649021+00:00
-- url     : https://prove2.me/theorems/59d66199-b9db-5281-9517-797c8f79d745
-- title:
--   Finite graph encodings, two-colour copies, and arrowing languages
-- statement:
--   This module fixes labelled finite simple graphs, symmetric red-blue edge-colourings, ordinary and induced monochromatic copies, and the ordinary, strong, and fixed-star arrowing languages. A graph has vertex set $\{0,\ldots,n-1\}$ and a symmetric irreflexive Boolean adjacency matrix. Ordinary copies preserve edges but may have additional host edges; strong copies preserve both adjacency and nonadjacency in the host. The graph-triple language uses explicit unary orders and row-major adjacency-matrix bits, with malformed words excluded by the existential encoding predicate.
-- source:
--   Schaefer, Graph Ramsey Theory and the Polynomial Hierarchy, §2 Definitions 2.1–2.2 and §5 Corollary 5.3, https://doi.org/10.1006/jcss.2000.1729

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

namespace SchaeferGraphRamsey

/-- A finite simple graph with its vertices labelled by `Fin order`. -/
structure FiniteSimpleGraph where
  order : ℕ
  edge : Fin order → Fin order → Bool
  edge_irrefl : ∀ v, edge v v = false
  edge_symm : ∀ u v, edge u v = edge v u

/-- The finite alphabet for unary vertex counts, adjacency bits, and tuple separators. -/
inductive GraphSymbol where
  | vertex
  | matrixSep
  | noEdge
  | edge
  | itemSep
  | orderSep
  deriving DecidableEq

instance : Fintype GraphSymbol where
  elems := {GraphSymbol.vertex, GraphSymbol.matrixSep, GraphSymbol.noEdge,
    GraphSymbol.edge, GraphSymbol.itemSep, GraphSymbol.orderSep}
  complete := by intro x; cases x <;> simp

/-- Row-major adjacency-matrix bits for a finite graph. -/
def matrixCode (G : FiniteSimpleGraph) : List GraphSymbol :=
  (List.ofFn fun u : Fin G.order =>
    List.ofFn fun v : Fin G.order =>
      if G.edge u v = true then GraphSymbol.edge else GraphSymbol.noEdge).flatten

/-- Unary order followed by the adjacency matrix; the matrix has exactly `order` rows and columns. -/
def graphCode (G : FiniteSimpleGraph) : List GraphSymbol :=
  List.replicate G.order GraphSymbol.vertex ++ GraphSymbol.matrixSep :: matrixCode G

/-- A finite graph triple supplied to either decision problem. -/
structure RamseyInstance where
  host : FiniteSimpleGraph
  redPattern : FiniteSimpleGraph
  bluePattern : FiniteSimpleGraph

/-- Code of a graph triple; graph boundaries are explicit separators. -/
def tripleCode (I : RamseyInstance) : List GraphSymbol :=
  graphCode I.host ++ [GraphSymbol.itemSep] ++ graphCode I.redPattern ++
    [GraphSymbol.itemSep] ++ graphCode I.bluePattern

/-- Code of a variable host graph and a unary clique order, with a fixed pattern graph. -/
def hostOrderCode (F : FiniteSimpleGraph) (n : ℕ) : List GraphSymbol :=
  graphCode F ++ [GraphSymbol.itemSep] ++ List.replicate n GraphSymbol.vertex ++ [GraphSymbol.orderSep]

/-- A symmetric red-blue colouring of the host's vertex pairs. -/
def IsTwoColoring (F : FiniteSimpleGraph) (c : Fin F.order → Fin F.order → Bool) : Prop :=
  ∀ u v, c u v = c v u

/-- A copy preserves each pattern edge as a host edge of the specified colour. -/
def HasColorCopy (F G : FiniteSimpleGraph)
    (c : Fin F.order → Fin F.order → Bool) (color : Bool) : Prop :=
  ∃ f : Fin G.order → Fin F.order, Function.Injective f ∧
    ∀ u v, G.edge u v = true → F.edge (f u) (f v) = true ∧ c (f u) (f v) = color

/-- An induced monochromatic copy preserves both edges and nonedges of the pattern in the host. -/
def HasInducedColorCopy (F G : FiniteSimpleGraph)
    (c : Fin F.order → Fin F.order → Bool) (color : Bool) : Prop :=
  ∃ f : Fin G.order → Fin F.order, Function.Injective f ∧
    ∀ u v, (G.edge u v = true ↔ F.edge (f u) (f v) = true) ∧
      (G.edge u v = true → c (f u) (f v) = color)

/-- Ordinary arrowing: every symmetric red-blue edge-colouring contains a red pattern or a blue pattern. -/
def Arrows (F G H : FiniteSimpleGraph) : Prop :=
  ∀ c, IsTwoColoring F c → HasColorCopy F G c true ∨ HasColorCopy F H c false

/-- Strong arrowing: every colouring contains a red or blue copy induced in the host graph. -/
def StronglyArrows (F G H : FiniteSimpleGraph) : Prop :=
  ∀ c, IsTwoColoring F c → HasInducedColorCopy F G c true ∨ HasInducedColorCopy F H c false

/-- The complete graph on `n` labelled vertices. -/
def cliqueGraph (n : ℕ) : FiniteSimpleGraph where
  order := n
  edge := fun u v => if u = v then false else true
  edge_irrefl := by intro v; simp
  edge_symm := by intro u v; simp [eq_comm]

/-- The star whose centre is vertex zero and which has `p` leaves. -/
def starGraph (p : ℕ) : FiniteSimpleGraph where
  order := p + 1
  edge := fun u v => decide ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0))
  edge_irrefl := by intro v; simp
  edge_symm := by intro u v; simp [or_comm, and_comm]

/-- The language of valid graph-triple codes whose host arrows the two patterns ordinarily. -/
def arrowingLanguage : CookPvsNP.Lang GraphSymbol :=
  { s | ∃ I : RamseyInstance, s = tripleCode I ∧ Arrows I.host I.redPattern I.bluePattern }

/-- The language of valid graph-triple codes whose host strongly arrows the two patterns. -/
def strongArrowingLanguage : CookPvsNP.Lang GraphSymbol :=
  { s | ∃ I : RamseyInstance, s = tripleCode I ∧
      StronglyArrows I.host I.redPattern I.bluePattern }

/-- For fixed `p`, the host-and-clique-order language for strong star arrowing. -/
def strongStarCliqueLanguage (p : ℕ) : CookPvsNP.Lang GraphSymbol :=
  { s | ∃ F : FiniteSimpleGraph, ∃ n : ℕ,
      s = hostOrderCode F n ∧ StronglyArrows F (starGraph p) (cliqueGraph n) }

end SchaeferGraphRamsey


