-- Prove2me | Definitions.hex_24.hex_08.Def_ramsey_lb_core
-- name    : ramsey_lb_core
-- status  : Definition
-- author  : @LG
-- created : 2026-12-04T22:46:27.232484+00:00
-- url     : https://prove2.me/theorems/2408a3bb-fb10-51f4-86ca-d64309491159
-- title:
--   Ramsey-lower-bounds core: graphs, the clique function, the half-clique language, P/poly, and monotone circuits
-- statement:
--   ## Core definitions — from Ramsey extremality to circuit lower bounds
--
--   **Source question (verbatim, Portuguese).** *"Seria possível utilizar
--   propriedades extremas de homogeneidade, crescimento dos números de Ramsey e
--   construções combinatórias para estabelecer limites inferiores de complexidade
--   para problemas computacionais?"* — "Would it be possible to use extremal
--   properties of homogeneity, growth of Ramsey numbers, and combinatorial
--   constructions to establish complexity lower bounds for computational problems?"
--
--   The bundle models the two sides of the question on top of four published
--   platform frameworks:
--
--   * **Circuits and P/poly.** The published `ENP` model (bundle
--     `CircuitLowerBoundStatement`) gives `ENP.Circuit` (gate lists with a general
--     binary Boolean operation), `ENP.eval`, and `ENP.HasCircuits L s` — circuit
--     families of size `s n` deciding a language `L : List Bool → Prop` on every
--     input length. `RamseyLB.InPPoly L := ∃ d, ENP.HasCircuits L (fun n => n ^ d)`
--     is P/poly.
--   * **The monotone circuit model.** The published `NaturalProofs.Circuit α`
--     (bundle `NaturalProofs_Defs`) — and/or/not gates over input wires with
--     sharing, `Circuit.size` = number of gates — is the model of the Razborov and
--     Alon–Boppana lower bounds. `RamseyLB.IsMonoGate`/`IsMonoCircuit` carve out the
--     negation-free circuits. The same bundle carries the Razborov–Rudich
--     natural-proofs scaffold (`Constructive`, `Large`, `IsNatural`,
--     `UsefulAgainstPPoly`) that any successful attack on the goal must evade.
--   * **Ramsey numbers.** The published `AppliedComb.Ramsey` framework
--     (`IsRamseyBound m n N`, `ramseyNumber m n`) — extremal homogeneity for
--     2-colorings of edges.
--   * **Sunflowers.** The published `MinKCutII.Main` framework (`IsSunflower`,
--     `IsSunflowerBound d r N`, `sunNum d r`) — the extremal homogeneity of set
--     families (all pairwise intersections equal the core).
--
--   The added graph layer: `RamseyLB.Graph n := Fin n × Fin n → Bool` (adjacency
--   valuings), `RamseyLB.decAdj` (bit-string decoding), `RamseyLB.CliqueFun k n`
--   (the $k$-clique Boolean function), `RamseyLB.cliqueHalfLang` (the half-clique
--   language over bit strings, with $n = \lfloor\sqrt{|w|}\rfloor$ and
--   $k = n/2$).
-- source:
--   Research question: "Seria possível utilizar propriedades extremas de homogeneidade, crescimento dos números de Ramsey e construções combinatórias para estabelecer limites inferiores de complexidade para problemas computacionais?" — modeling layer over the published bundles ENP (CircuitLowerBoundStatement), NaturalProofs_Defs, AppliedComb_Ramsey_ramseyNumber, and MinKCutII_Main_Sunflower

import Mathlib
import Definitions.hex_76.hex_73.Def_CircuitLowerBoundStatement
import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
import Definitions.hex_c3.hex_f6.Def_AppliedComb_Ramsey_ramseyNumber
import Definitions.hex_45.hex_3c.Def_MinKCutII_Main_Sunflower

set_option autoImplicit false

/-!
# Ramsey methods for complexity lower bounds: core definitions

Formalizes the bridge between Ramsey-theoretic extremal combinatorics and Boolean
circuit lower bounds, against the published platform frameworks:

* `ENP` (published bundle `CircuitLowerBoundStatement`): `Lang := List Bool → Prop`,
  general Boolean circuits as gate lists (`ENP.Circuit`, `ENP.eval`), and
  `ENP.HasCircuits L s` — polynomial-size circuit families for a language, i.e.
  P/poly;
* `NaturalProofs` (published bundle `NaturalProofs_Defs`): the Razborov–Rudich
  circuit model `NaturalProofs.Circuit α` (a list of and/or/not gates over input
  wires with sharing, `Circuit.size`, `Circuit.eval`), Boolean functions
  `BoolFn n` and circuit-complexity *properties* (`Constructive`, `Large`,
  `IsNatural`, `UsefulAgainstPPoly`) — the natural-proofs barrier scaffold;
* `AppliedComb.Ramsey` (published bundle `AppliedComb_Ramsey_ramseyNumber`):
  `IsRamseyBound m n N` and the Ramsey number `ramseyNumber m n`;
* `MinKCutII.Main` (published bundle `MinKCutII_Main_Sunflower`): `IsSunflower`,
  `IsSunflowerBound d r N` and the sunflower number `sunNum d r`.

This bundle adds the graph/clique layer connecting the two worlds:

* a graph on `n` vertices is an adjacency function `RamseyLB.Graph n :=
  Fin n × Fin n → Bool`;
* `RamseyLB.CliqueFun k n` — the k-clique Boolean function (monotone, NP);
* `RamseyLB.cliqueHalfLang` — the half-clique language over bit strings (the
  NP-complete flavor of CLIQUE whose polynomial-size circuit status is the
  mission's open goal);
* `RamseyLB.InPPoly` — existence of polynomial-size circuit families in the
  published `ENP` model (P/poly);
* `RamseyLB.IsMonoGate` / `RamseyLB.IsMonoCircuit` — monotone
  (negation-free) circuits in the `NaturalProofs` model, the computational model
  of the Razborov / Alon–Boppana lower bounds.
-/

namespace RamseyLB

open NaturalProofs AppliedComb.Ramsey MinKCutII.Main

/-! ## Graphs, adjacency coding, and the clique function -/

/-- A graph on `n` vertices, given by its adjacency function (symmetry and
irreflexivity are *not* imposed: the clique function only reads `x (i, j)` for
distinct `i j`, so arbitrary `Bool`-valuings of the pairs are allowed as inputs,
which is what monotone circuits consume). -/
abbrev Graph (n : ℕ) := Fin n × Fin n → Bool

/-- Decoding of a bit string of length `n * n` (or longer) as the adjacency
matrix, row-major, of a graph on `n` vertices. -/
def decAdj (n : ℕ) (w : List Bool) : Graph n :=
  fun p => w.getD (p.1.val * n + p.2.val) false

/-- The `k`-clique Boolean function: `true` iff the graph `x` on `n` vertices
contains a set of `k` pairwise adjacent vertices. Monotone in `x` and the
Boolean function underlying the NP-complete CLIQUE problem. -/
def CliqueFun (k n : ℕ) (x : Graph n) : Bool :=
  decide (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x (i, j) = true)

/-- The half-clique language: bit strings of length `n * n` (with `n` its integer
square root) decoded as a graph, asking for a clique on `n / 2` vertices. This
is an NP-complete flavor of CLIQUE; deciding it without polynomial-size circuits
is the mission's goal theorem. -/
def cliqueHalfLang : ENP.Lang := fun w =>
  let n := Nat.sqrt w.length
  CliqueFun (n / 2) n (decAdj n w)

/-! ## P/poly in the published ENP circuit model -/

/-- A language has polynomial-size circuits (is in P/poly) in the published
`ENP` model: for some exponent `d`, every input length `n` is decided by a
circuit of at most `n ^ d` gates. -/
def InPPoly (L : ENP.Lang) : Prop :=
  ∃ d : ℕ, ENP.HasCircuits L (fun n => n ^ d)

/-! ## Monotone circuits in the published NaturalProofs model -/

/-- A gate of the published `NaturalProofs` model is monotone iff it is not a
negation (constants and the two binary gates are monotone operations). -/
def IsMonoGate {α : Type} : Gate α → Prop
  | .not _ => False
  | .and _ _ => True
  | .or _ _ => True

/-- A circuit is monotone (negation-free) when every one of its gates is
monotone. Monotone circuits compute exactly the monotone Boolean functions. -/
def IsMonoCircuit {α : Type} (C : Circuit α) : Prop :=
  ∀ g ∈ C.gates, IsMonoGate g

end RamseyLB


