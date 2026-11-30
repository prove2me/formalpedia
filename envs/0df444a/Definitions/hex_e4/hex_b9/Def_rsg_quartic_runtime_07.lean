-- Prove2me | Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
-- name    : rsg_quartic_runtime_07
-- status  : Definition
-- author  : @sirawit
-- created : 2026-11-30T17:25:13.90034+00:00
-- url     : https://prove2.me/theorems/e4b98085-8a65-59c0-b3a2-cbdeb2d54d4f
-- title:
--   Executable quartic graph and certificate compiler
-- statement:
--   Defines the effective graph, its emitted generators, the executable guard and step schedule, the graph and certificate encoders, and the predicates connecting the executable and typed constructions.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_f7.hex_e8.Def_rsg_quartic_runtime_06
import Mathlib
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Size
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Algebra.Group.Subgroup.Map
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticSufficiency

open RSGRecognition
open CubicGauge
open QuarticChannelLayout
open QuarticLiteralDirection
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticCanonicalWitness
open QuarticProfileKernel
open QuarticGraphColors
open QuarticGraphSteps
open QuarticPalette
open QuarticRootAction
open QuarticCanonicalResidual
open QuarticStepUniqueness (guards_marker)
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

abbrev PositionsAt (side : ℕ) := Positions (fun _ => posWidth side)

abbrev ProfilesAt (side : ℕ) := Profiles (fun _ => posWidth side) (fun _ => labWidth side)

def Satisfies (clauses : List (Clause side)) (w : Channel → Slot side → Bit) : Prop :=
  ∀ c ∈ clauses, ∃ j slot sign, c j = some (slot,sign) ∧ w j slot+(if sign then 1 else 0) = 1

def Representation (w : Channel → Slot side → Bit) (ε : Bit) (f : ProfilesAt side) : Prop :=
  ∀ i, ∃ b : Pos (width (fun _ => posWidth side) i), ∃ h ∈ (residual w).localSpace i,
    f i = ε•systemProfile w i+delta b (systemProfile w i)+h

end RSGPaper.QuarticSufficiency

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

noncomputable section

namespace RSGPaper.QuarticGraphReduction

open RSGRecognition
open QuarticGuardTable
open QuarticSufficiency
open QuarticCanonicalWitness
open QuarticGraphSize
open QuarticCanonicalProfiles
open QuarticGraphColors
open QuarticGraphSteps (binaryGeometry)
open QuarticUncoloredChart
open ColorRemovalAction
open ColorRemovalAutomorphisms

variable {side : ℕ}

def basePalette (clauses : List (Clause side)) :=
  QuarticPalette.palette (QuarticGuardTable.rules clauses)

abbrev labelDimension (side : ℕ) := 16*coloredExponent side

end RSGPaper.QuarticGraphReduction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable section

namespace RSGPaper.QuarticSATClauses

open RSGRecognition
open QuarticOccurrences
open QuarticSATWidth
open QuarticGraphSteps (Channel Bit)
open QuarticChannelLayout (Slot)

variable {φ : Formula}

abbrev ExpandedLiteral (φ : Formula) := Occurrence φ × Bool
abbrev ExpandedClause (φ : Formula) := List (ExpandedLiteral φ)

def original (φ : Formula) (i : Fin φ.length) : ExpandedClause φ :=
  List.ofFn fun j : Fin 3 => ((i,j),!(literal (i,j)).2)

def linkList (φ : Formula) : List (Occurrence φ × Occurrence φ) := QuarticEffectiveColoring.links φ

def equalize (p q : Occurrence φ) : List (ExpandedClause φ) :=
  [[(p,true),(q,false)],[(p,false),(q,true)]]

def allClauses (φ : Formula) : List (ExpandedClause φ) :=
  (List.ofFn (original φ)) ++ (linkList φ).flatMap (fun p => equalize p.1 p.2)

def color (φ : Formula) : Occurrence φ → Channel :=
  fun p => Fin.castLE (by decide : 5 ≤ 7) (QuarticEffectiveColoring.occurrenceColor φ p)

end RSGPaper.QuarticSATClauses

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

noncomputable section

namespace RSGPaper.QuarticSATEncoding

open RSGRecognition
open QuarticOccurrences
open QuarticSATWidth
open QuarticSATClauses
open QuarticGraphSteps (Channel Bit)
open QuarticChannelLayout (Slot)
open QuarticGuardTable (Clause)
open QuarticCanonicalWitness (NonemptyClauses)
open QuarticSufficiency (Satisfies)
open QuarticUncoloredChart (boolBit)

variable {φ : Formula}

def lookup (φ : Formula) (channel : Channel) : ExpandedClause φ → Option (Slot (side φ) × Bool)
  | [] => none
  | x::ys => if color φ x.1 = channel then some (slots φ x.1,x.2) else lookup φ channel ys

def guardClause (φ : Formula) (c : ExpandedClause φ) : Clause (side φ) :=
  fun channel => lookup φ channel c

def clauses (φ : Formula) : List (Clause (side φ)) := (allClauses φ).map (guardClause φ)

end RSGPaper.QuarticSATEncoding

end

section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

namespace RSGPaper.QuarticEffectiveGraph

open RSGRecognition
open QuarticGuardTable
open QuarticGraphReduction
open QuarticGraphSize
open QuarticCanonicalProfiles
open QuarticGraphSteps
open QuarticChannelLayout
open QuarticUncoloredChart
open QuarticCompiledPalette (VertexAt)
open ColorRemovalAction
open ColorRemovalAutomorphisms
open ColorRemovalGraph

variable {side : ℕ}

def operations (side : ℕ) : QuarticEffectiveGuards.Operations side where
  second := QuarticEffectiveSecond.profile (dataWidth side)
  second_correct := QuarticEffectiveSecond.profile_correct (dataWidth side)
  traces := QuarticEffectiveModel.triple
  traces_correct := QuarticEffectiveModel.triple_correct side
  direction := fun u => (QuarticEffectiveDirections.input u,0,1)
  direction_correct := funext (fun u => congrArg (fun v => (v,0,1)) (QuarticEffectiveDirections.input_correct u))
  secondCouple := QuarticEffectiveSecond.coupler side
  secondCouple_correct := QuarticEffectiveSecond.coupler_correct side
  tensor := QuarticEffectiveModel.tensor side
  tensor_correct := QuarticEffectiveModel.tensor_correct side
  auxiliaryCouple := QuarticEffectiveModel.auxiliary side
  auxiliaryCouple_correct := QuarticEffectiveModel.auxiliary_correct side

attribute [local irreducible] operations QuarticCompiledPalette.raw

abbrev numColors (clauses : List (Clause side)) : ℕ :=
  (QuarticEffectivePalette.keys (QuarticCompiledPalette.vertexList side)
    (QuarticCompiledPalette.raw (operations side) clauses)).length

def palette (clauses : List (Clause side)) : Palette (VertexAt side) (numColors clauses) :=
  QuarticCompiledPalette.palette (operations side) clauses

def plants (fuel : Word) (clauses : List (Clause side)) :
    Fin (numColors clauses) → Finset (Pos (labelDimension side)) :=
  ColorRemovalWordPlan.plants fuel (labelDimension side) (numColors clauses)

def graph (fuel : Word) (clauses : List (Clause side)) : SimpleGraph (ColorRemovalGraph.Vertex (VertexAt side) (labelDimension side)) :=
  ColorRemovalGraph.graph (palette clauses) (plants fuel clauses)

def chart (side : ℕ) : BinaryChart (ColorRemovalGraph.Vertex (VertexAt side) (labelDimension side)) :=
  extended (QuarticEffectiveChart.chart (posWidth side) (labWidth side)) (labelDimension side)

end RSGPaper.QuarticEffectiveGraph

end

section

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace RSGPaper.QuarticKernelRuntime

open EIGLinearSolve
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev Fixed := List (ℕ × Bool)
abbrev Input := Word × List Row
abbrev State := Input × Fixed

def pinnedRow (fuel : Word) (pin : ℕ × Bool) : Row :=
  (AffineSolver.unit fuel pin.1,pin.2)

def query (state : State) : Bool :=
  run state.1.1.length (state.1.2 ++ state.2.map (pinnedRow state.1.1))

def step (input : State × ℕ) : State :=
  let (s,i) := input
  let b := !query (s.1,(i,false)::s.2)
  (s.1,(i,b)::s.2)

def finish (s : State) : Fixed :=
  ((List.range s.1.1.length).foldl (fun a i => step (a,i)) s).2

def read (fixed : Fixed) (i : ℕ) : Bool :=
  let j := fixed.findIdx (fun p => decide (p.1 = i))
  (fixed[j]?.getD (0,false)).2

def pivotPins (fuel : Word) (i : ℕ) : Fixed :=
  (i,true)::(((List.range fuel.length).filter fun j => decide (j < i)).map fun j => (j,false))

def start (x : Input) (i : ℕ) : State := (x,pivotPins x.1 i)

def candidate (x : Input) (i : ℕ) : Word :=
  let fixed := finish (start x i)
  (List.range x.1.length).map (read fixed)

def generators (x : Input) : List Word :=
  ((List.range x.1.length).filter fun i => query (start x i)).map (candidate x)

end RSGPaper.QuarticKernelRuntime

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticLiftGenerators

open RSGRecognition
open ColorRemovalGraph
open ColorRemovalAction
open ColorRemovalGroup
open ColorRemovalAutomorphisms

variable {U : Type} {c t : ℕ}

def lift : Equiv.Perm U →* Equiv.Perm (Vertex U t) where
  toFun g := (1 : SideAction t).on g
  map_one' := SideAction.one_on
  map_mul' g h := by simpa only [one_mul] using SideAction.mul_on (1 : SideAction t) 1 g h

def generators (base : List (Equiv.Perm U)) (sides : List (SideAction t)) : List (Equiv.Perm (Vertex U t)) :=
  base.map lift ++ sides.map (fun a => a.on 1)

end RSGPaper.QuarticLiftGenerators

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticGeneratorEmit

open QuarticGraphSteps
open QuarticGraphColors
open QuarticPalette
open QuarticProfileKernel
open QuarticRootAction
open QuarticProfileMatrix
open QuarticEffectiveSteps
open QuarticLabelAction
open ColorRemovalAction
open RSGRecognition
open EIGLinearSystem
open EIGSiteChecks

def unpack {n : ℕ} (w : Word) (i : Fin n) : Bit := fromBool (w[i.val]?.getD false)

variable {d r : ℕ}

def kernelProfiles (fuel : Word) (E : Address (fun _ => d) (fun _ => r) ≃ Fin fuel.length)
    (R : Rules (fun _ => d) (fun _ => r)) (steps : List (Step (fun _ => d))) :
    List (Profiles (fun _ => d) (fun _ => r)) :=
  let system := equations E R steps (positions d)
  (QuarticKernelRuntime.generators (fuel,system.map row)).map fun w => (table E).symm (unpack w)

def coloredGenerators (fuel : Word) (E : Address (fun _ => d) (fun _ => r) ≃ Fin fuel.length)
    (R : Rules (fun _ => d) (fun _ => r)) (steps : List (Step (fun _ => d))) :
    List (Equiv.Perm (Vertex (fun _ => d) (fun _ => r))) :=
  QuarticGenerators.generators (positions d) (kernelProfiles fuel E R steps)

def sideActions (t : ℕ) : List (ColorRemovalGroup.SideAction t) :=
  [false,true].flatMap fun swap => (cubes t).flatMap fun left => (cubes t).map fun right =>
    ⟨swap,fun side => if side then right else left⟩

end RSGPaper.QuarticGeneratorEmit

end

section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

namespace RSGPaper.QuarticEffectiveExport

open RSGRecognition
open QuarticEffectiveGraph
open QuarticGraphReduction
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticGraphSteps
open QuarticEffectiveSteps
open QuarticProfileMatrix
open QuarticGraphColors
open QuarticChannelLayout
open QuarticLabelAction
open ColorRemovalAction
open QuarticCompiledPalette (VertexAt)

variable {side : ℕ}

abbrev TableWidth (side : ℕ) := tableWidth (posWidth side) (labWidth side)

def baseGenerators (clauses : List (Clause side)) (fuel : Word) (width : fuel.length = TableWidth side) :
    List (Equiv.Perm (VertexAt side)) :=
  QuarticGeneratorEmit.coloredGenerators fuel
    ((codedAddresses (posWidth side) (labWidth side)).trans (finCongr width.symm))
    (QuarticCompiledPalette.rules (operations side) clauses)
    (validSteps (QuarticCompiledPalette.directions (operations side)) clauses)

abbrev U (side : ℕ) := ColorRemovalGraph.Vertex (VertexAt side) (labelDimension side)

def generators (clauses : List (Clause side)) (fuel : Word) (width : fuel.length = TableWidth side) :
    List (Equiv.Perm (U side)) :=
  QuarticLiftGenerators.generators (baseGenerators clauses fuel width) (QuarticGeneratorEmit.sideActions (labelDimension side))

abbrev vertexCount (side : ℕ) := 2^((chart side).d+(chart side).r)

def numbered (clauses : List (Clause side)) (labels : Word) : SimpleGraph (Fin (vertexCount side)) :=
  QuarticVertexNumbers.graph (chart side) (graph labels clauses)

def numberedChart (side : ℕ) : BinaryChart (Fin (vertexCount side)) := QuarticVertexNumbers.chart (chart side)

def numberedGenerators (clauses : List (Clause side)) (fuel : Word) (width : fuel.length = TableWidth side) :
    List (Equiv.Perm (Fin (vertexCount side))) :=
  (generators clauses fuel width).map (QuarticVertexNumbers.vertexIndex (chart side)).permCongr

def adjacency (clauses : List (Clause side)) (labels : Word) (i j : Fin (vertexCount side)) : Bool :=
  let e := QuarticVertexNumbers.vertexIndex (chart side)
  let a := QuarticVertexNumbers.vertexIndex (QuarticEffectiveChart.chart (posWidth side) (labWidth side))
  ColorRemovalWordPlan.adjacent (palette clauses) (fun u v => decide ((a u).val = (a v).val))
    (fun c => ColorRemovalWordPlan.bins labels (labelDimension side) c.val) (e.symm i) (e.symm j)

theorem adjacency_correct (clauses : List (Clause side)) (labels : Word) (i j : Fin (vertexCount side)) :
    adjacency clauses labels i j = true ↔ (numbered clauses labels).Adj i j := by
  unfold adjacency
  apply ColorRemovalWordPlan.adjacent_correct
  intro x y
  rw [decide_eq_true_eq,Fin.val_inj]
  exact (QuarticVertexNumbers.vertexIndex _).injective.eq_iff

@[instance_reducible] def decAdj (clauses : List (Clause side)) (labels : Word) : DecidableRel (numbered clauses labels).Adj :=
  fun i j => decidable_of_iff (adjacency clauses labels i j = true) (adjacency_correct clauses labels i j)

def emit (clauses : List (Clause side)) (labels fuel : Word) (width : fuel.length = TableWidth side) : Word :=
  chartInstanceWord (numbered clauses labels) (decAdj clauses labels) (numberedChart side) ++
    permsWord (numberedGenerators clauses fuel width)

end RSGPaper.QuarticEffectiveExport

end

section

set_option autoImplicit false

namespace RSGPaper.SubexpTransfer

open RSGRecognition
open Turing
open SATNormalize
open TimeEnvelope
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open scoped commutatorElement

def JointFourthRootReduction : Prop :=
  ∃ (C : ℕ) (M : TM2ComputableAux Bool Bool) (build : Word → Word),
    ∀ φ : Formula,
      let T : ℝ := (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) *
        (((formulaWord φ).length : ℝ) + 1) ^ C
      RunsWithin id M build (formulaWord φ) T ∧
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
        (ch : BinaryChart (Fin n)) (gens : List (Equiv.Perm (Fin n))),
        build (formulaWord φ) = chartInstanceWord G adj ch ++ permsWord gens ∧ 2 ≤ n ∧
        (n : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
        G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
        IsPGroup 2 (GraphAut G) ∧ Subgroup.upperCentralSeries (GraphAut G) 4 = ⊤ ∧
        HasSystem G .vertex ∧ HasSystem G .edge ∧
        (∀ g ∈ GraphAut G, InChart ch g) ∧ Subgroup.closure {g | g ∈ gens} = GraphAut G ∧
        (IsRSG G ↔ Satisfiable φ)

def FasterRecognition (ε : ℝ) : Prop :=
  ∃ (C : ℕ) (M : TM2ComputableAux Bool Bool) (dec : Word → Bool),
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
      (ch : BinaryChart (Fin n)) (gens : List (Equiv.Perm (Fin n))),
      2 ≤ n → G.Connected → IsVertexTransitive G → G.IsBipartite → NoNontrivialModule G →
      IsPGroup 2 (GraphAut G) → Subgroup.upperCentralSeries (GraphAut G) 4 = ⊤ →
      HasSystem G .vertex → HasSystem G .edge →
      (∀ g ∈ GraphAut G, InChart ch g) → Subgroup.closure {g | g ∈ gens} = GraphAut G →
        (dec (chartInstanceWord G adj ch ++ permsWord gens) = true ↔ IsRSG G) ∧
        RunsWithin Computability.encodeBool M dec (chartInstanceWord G adj ch ++ permsWord gens)
          ((2 : ℝ) ^ ((C : ℝ) * Real.logb 2 n ^ (4 - ε)) * ((n : ℝ) + 1) ^ C)

end RSGPaper.SubexpTransfer

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticJointCompiler

open RSGRecognition
open QuarticPaddingPipeline
open QuarticPaddingMachine
open QuarticEffectiveExport
open QuarticSATWidth
open QuarticSATEncoding
open QuarticGraphReduction
open SubexpTransfer
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

def Correct (build : Accumulator → Word) : Prop :=
  ∀ φ : Formula, ∃ (labels table : Word) (width : table.length = TableWidth (side φ)),
    labels.length = 2^labelDimension (side φ) ∧
    build (padded (formulaWord φ)) = emit (clauses φ) labels table width

attribute [local irreducible] formulaSize

end RSGPaper.QuarticJointCompiler

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericField

open RSGRecognition
open EIGNumericRuntime
open EIGRawCoefficients
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly)
open QMCNumericRuntime (parser_take_poly)

abbrev Width := RSGRecognition.Word

def indices (w : Width) : List ℕ := List.range w.length

def bits (w : Width) (x : ℕ) : RSGRecognition.Word := (indices w).map x.testBit

def multiplyBit (w : Width) (a b k : ℕ) : Bool :=
  xorSum ((indices w).map fun i =>
    xorSum ((indices w).map fun j => decide (i+j = k) && a.testBit i && b.testBit j))

def doubleWidth (w : Width) : Width := w++w

def product (w : Width) (a b : ℕ) : ℕ :=
  OAI.MetricKMedian.Binary.Word.value ((indices (doubleWidth w)).map (multiplyBit w a b))

def power (w : Width) (i : ℕ) : ℕ := powerOfTwo (w.take i)

def monic (w : Width) (a : ℕ) : ℕ := a ^^^ powerOfTwo w

def candidateCodes (fuel : RSGRecognition.Word) (w : Width) : List ℕ :=
  boundedRange fuel (powerOfTwo w)

def noFactors (w : Width) (c : List ℕ) (a : ℕ) : Bool :=
  c.all fun x => c.all fun y => !(decide (product w x y = monic w a))

attribute [local irreducible] product monic

def modulus (fuel : Word) (w : Width) : ℕ :=
  let codes := candidateCodes fuel w
  let idx := codes.findIdx (noFactors w codes)
  if idx < codes.length then idx else 0

end RSGPaper.QuarticNumericField

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticNumericReduction

open RSGRecognition
open QuarticNumericField
open EIGNumericRuntime
open EIGRawCoefficients
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

def read (xs : Word) (i : ℕ) : Bool := xs[i]?.getD false

abbrev Toggle := ℕ × Bool

def toggle (xs : Word) (i : ℕ) (bit : Bool) : Word :=
  (indices xs).map fun k => if k=i then read xs k ^^ bit else read xs k

def toggleAll (xs : Word) (steps : List Toggle) : Word :=
  steps.foldl (fun a s => toggle a s.1 s.2) xs

def shiftSteps (width : Width) (lower degree : ℕ) : List Toggle :=
  (indices width).map fun i => (degree-width.length+i,lower.testBit i)

abbrev Step := Width × ℕ × ℕ

def pass (xs : Word) (step : Step) : Word :=
  let (width,lower,degree) := step
  if decide (width.length ≤ degree) && decide (degree < xs.length) && read xs degree then
    toggleAll (toggle xs degree true) (shiftSteps width lower degree)
  else xs

def reductionSteps (width : Width) (lower : ℕ) : List Step :=
  (indices width).map fun offset => (width,lower,2*width.length-1-offset)

def reduce (width : Width) (lower : ℕ) (xs : Word) : Word := (reductionSteps width lower).foldl pass xs

def multiplyMod (width : Width) (lower a b : ℕ) : ℕ :=
  let low := reduce width lower (bits (doubleWidth width) (product width a b))
  OAI.MetricKMedian.Binary.Word.value (low.take width.length)

end RSGPaper.QuarticNumericReduction

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericFieldOps

open RSGRecognition
open EIGNumericRuntime
open EIGRawCoefficients
open QuarticNumericField
open QuarticNumericReduction
open OAI.MetricKMedian.Binary.Automatic

def cube (w : Width) (modulus a : ℕ) : ℕ := multiplyMod w modulus (multiplyMod w modulus a a) a

def polar (w : Width) (modulus a b : ℕ) : ℕ :=
  (multiplyMod w modulus (multiplyMod w modulus a a) b) ^^^
    (multiplyMod w modulus a (multiplyMod w modulus b b))

def xorCodes (xs : List ℕ) : ℕ := xs.foldl (· ^^^ ·) 0

def squarefree (w : Width) (modulus a : ℕ) : ℕ :=
  cube w modulus a ^^^ xorCodes ((indices w).map fun i =>
    if a.testBit i then cube w modulus (power w i) else 0)

def trace (w : Width) (modulus a : ℕ) : Bool :=
  xorSum ((indices w).map fun i => (multiplyMod w modulus a (power w i)).testBit i)

end RSGPaper.QuarticNumericFieldOps

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericSAT

open RSGRecognition
open EIGNumericRuntime
open VIGSATParser
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_reverse_poly)

def addresses (cs : Clauses) : List ℕ :=
  List.range (((cs ++ cs) ++ cs).length)

def literal (cs : Clauses) (i : ℕ) : Literal :=
  let c := cs[i/3]?.getD ((0,false),(0,false),(0,false))
  let k := i%3
  if k=0 then c.1 else if k=1 then c.2.1 else c.2.2

def linked (cs : Clauses) (p q : ℕ) : Bool :=
  decide (p < q) && decide ((literal cs p).1 = (literal cs q).1) &&
    (addresses cs).all (fun r => !(decide (p < r) && decide (r < q) &&
      decide ((literal cs r).1 = (literal cs p).1)))

def edges (cs : Clauses) : List (ℕ × ℕ) :=
  (addresses cs).flatMap fun p => ((addresses cs).filter (linked cs p)).map fun q => (p,q)

def conflict (cs : Clauses) (p q : ℕ) : Bool :=
  !decide (p=q) && (decide (p/3=q/3) || (linked cs p q || linked cs q p))

abbrev Paint := List (ℕ × ℕ)

def available (cs : Clauses) (p : ℕ) (state : Paint) (c : ℕ) : Bool :=
  state.all fun q => !(conflict cs p q.1 && decide (q.2=c))

def choice (cs : Clauses) (p : ℕ) (state : Paint) : ℕ :=
  let first := (List.range 5).findIdx (available cs p state)
  if first < 5 then first else 0

abbrev PaintStep := Clauses × ℕ

def addColor (state : Paint) (step : PaintStep) : Paint :=
  (step.2,choice step.1 step.2 state)::state

def colorPlan (cs : Clauses) : List PaintStep := (addresses cs).reverse.map fun i => (cs,i)

def paint (cs : Clauses) : Paint := (colorPlan cs).foldl addColor []

def colorAt (s : Paint) (i : ℕ) : ℕ :=
  ((s.filter fun q => decide (q.1=i)).head?.getD (0,0)).2

abbrev RawGuardLiteral := ℕ × ℕ × Bool
abbrev RawGuardClause := List RawGuardLiteral

def codedLiteral (s : Paint) (i : ℕ) (negative : Bool) : RawGuardLiteral := (colorAt s i,i,negative)

def originalClause (cs : Clauses) (s : Paint) (i : ℕ) : RawGuardClause :=
  (List.range 3).map fun k =>
    let j := 3*i+k
    codedLiteral s j (!(literal cs j).2)

def equalityClauses (s : Paint) (p q : ℕ) : List RawGuardClause :=
  [[codedLiteral s p true,codedLiteral s q false],[codedLiteral s p false,codedLiteral s q true]]

def clauses (cs : Clauses) : List RawGuardClause :=
  let colors := paint cs
  ((List.range cs.length).map (originalClause cs colors)) ++
    ((edges cs).flatMap fun p => equalityClauses colors p.1 p.2)

end RSGPaper.QuarticNumericSAT

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticNumericSATCorrect

open RSGRecognition
open VIGSATParser
open QuarticNumericSAT
open QuarticOccurrences
open QuarticEffectiveColoring

def decode (side : ℕ) (c : RawGuardClause) : QuarticGuardTable.Clause side := fun j =>
  ((c.find? fun l => decide (l.1=j.val))).bind (fun l =>
    if h : l.2.1 < side^4 then some ((QuarticFiniteIndex.functionIndex side 4).symm ⟨l.2.1,h⟩,l.2.2) else none)

end RSGPaper.QuarticNumericSATCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericData

open RSGRecognition
open EIGNumericRuntime
open QuarticCompilerSizes
open QuarticNumericField
open QuarticChannelLayout
open QuarticFiniteIndex
open ChartNumericInput
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

def core (side group index : ℕ) : ℕ := group*(side+1)+index

def selector (side pair : ℕ) : ℕ := 4*(side+1)+pair

def aux (side pair copy index : ℕ) : ℕ := 4*(side+1)+6+(2*pair+copy)*(side+1)+index

def pairEnds : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def firstGroup (p : ℕ) : ℕ := (pairEnds[p]?.getD (0,1)).1

def secondGroup (p : ℕ) : ℕ := (pairEnds[p]?.getD (0,1)).2

def group (side i : ℕ) : ℕ :=
  let base := 4*(side+1)
  if i<base then i/(side+1)
  else if i<base+6 then firstGroup (i-base)
  else secondGroup (((i-(base+6))/(side+1))/2)

def isReal (side i : ℕ) : Bool := decide (i<4*(side+1)) && decide (i%(side+1)<side)

def coreWidth (side : ℕ) : ℕ := dataWidth side

def widthTokens (fuel : Word) (side : ℕ) : Word := fuel.take (coreWidth side)

def digit (side slot j : ℕ) : ℕ :=
  let power := if j=0 then 1 else if j=1 then side else if j=2 then side*side else side*side*side
  (slot/power)%side

def literalBit (side slot : ℕ) (negative : Bool) (i : ℕ) : Bool :=
  let coordinate := i%(side+1)
  let group := i/(side+1)
  decide (group<4) &&
    ((decide (coordinate<side) && decide (coordinate=digit side slot group)) ||
      (negative && decide (coordinate=side) && decide (group<3)))

def literal (w : Word) (side slot : ℕ) (negative : Bool) : ℕ :=
  OAI.MetricKMedian.Binary.Word.value ((indices (widthTokens w side)).map (literalBit side slot negative))

def excludeBit (side excluded word i : ℕ) : Bool :=
  !(decide (group side i=excluded)) && word.testBit i

def exclude (fuel : Word) (side selected word : ℕ) : ℕ :=
  OAI.MetricKMedian.Binary.Word.value ((indices (widthTokens fuel side)).map (excludeBit side selected word))

end RSGPaper.QuarticNumericData

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticNumericLayout

open RSGRecognition
open EIGNumericRuntime
open QuarticCompilerSizes
open QuarticChannelLayout
open BooleanMonomials
open ChartNumericInput
open OAI.MetricKMedian.Binary.Automatic

def slice (fuel : Word) (first width x : ℕ) : ℕ :=
  (x / cap fuel first) % cap fuel width

def splice (fuel : Word) (lowWidth low upper : ℕ) : ℕ := cap fuel lowWidth*upper+low

end RSGPaper.QuarticNumericLayout

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericProfile

open RSGRecognition
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticProfileMatrix
open QuarticGraphSteps
open QuarticEffectiveChart
open QuarticFiniteIndex
open ChartNumericInput
open OAI.MetricKMedian.Binary.Automatic

def factorCode : Factor → ℕ
  | .inl (j,c) => 2*j.val+c.toNat
  | .inr c => 14+c.toNat

def factorWidth (width index : ℕ) : ℕ := if index < 14 then width else 1

def factorStart (width index : ℕ) : ℕ := if index < 14 then index*width else 14*width+(index-14)

def factorValue (fuel : Word) (width index x : ℕ) : ℕ :=
  slice fuel (factorStart width index) (factorWidth width index) x

def tableAddress (fuel : Word) (d r factor p coordinate : ℕ) : ℕ :=
  let blockSize := cap fuel d*r
  if factor < 14 then factor*blockSize+p*r+coordinate else 14*blockSize+2*(factor-14)+p

end RSGPaper.QuarticNumericProfile

end

section

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace RSGPaper.QuarticNumericLists

open RSGRecognition
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly)
open QMCNumericRuntime (parser_reverse_poly)

variable {A : Type}

def equal [Inhabited A] [BEq A] (xs ys : List A) : Bool :=
  decide (xs.length=ys.length) && (List.range xs.length).all fun i =>
    xs[i]?.getD default == ys[i]?.getD default

def addUnique [BEq A] (old : List A) (a : A) : List A :=
  if old.any (a == ·) then old else a::old

def dedup [BEq A] (xs : List A) : List A := (xs.foldl addUnique []).reverse

end RSGPaper.QuarticNumericLists

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericPalette

open RSGRecognition
open EIGNumericRuntime
open EIGRawCoefficients
open QuarticCompilerSizes
open QuarticNumericLayout
open QuarticNumericProfile
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly boolEq_poly)
open QMCNumericRuntime (parser_take_poly)

abbrev Base := Word × ℕ × ℕ
abbrev Step := ℕ × List ℕ
abbrev Key := ℕ × Word
abbrev OptionalKey := Bool × Key
abbrev Difference := ℕ × ℕ

def posDim (x : Base) : ℕ := 14*x.2.1+2

def labDim (x : Base) : ℕ := 14*x.2.2+2

def vertices (x : Base) : List ℕ :=
  boundedRange x.1 (cap x.1 (posDim x+labDim x))

def decode (x : Base) (v : ℕ) : Difference :=
  let divisor := cap x.1 (labDim x)
  (v/divisor,v%divisor)

def support (x : Base) (p l : ℕ) : Bool :=
  (List.range 16).all fun i =>
    !(decide (factorValue x.1 x.2.1 i p=0)) || decide (factorValue x.1 x.2.2 i l=0)

def dot (width : Word) (a b : ℕ) : Bool :=
  xorSum ((List.range width.length).map fun i => a.testBit i && b.testBit i)

def labelFuel (x : Base) : Word := x.1.take (labDim x)

def evaluateRows (w : Word) (label : ℕ) (rows : List ℕ) : Word :=
  rows.map (dot w label)

def stepIndex (steps : List Step) (p : ℕ) : ℕ := steps.findIdx (fun step => decide (step.1=p))

def lookup (x : Base) (steps : List Step) (v : Difference) : OptionalKey :=
  let i := stepIndex steps v.1
  if i < steps.length then
    if support x v.1 v.2 then (true,v.1,evaluateRows (labelFuel x) v.2 ((steps[i]?.getD (0,[])).2))
    else (false,0,[])
  else (false,0,[])

def keyEq (a b : Key) : Bool := decide (a.1=b.1) && QuarticNumericLists.equal a.2 b.2

def computedKeys (x : Base) (ss : List Step) : List OptionalKey :=
  (vertices x).map (fun v => lookup x ss (decode x v))

def presentKeys (xs : List OptionalKey) : List Key := (xs.filter Prod.fst).map Prod.snd

def keys (x : Base) (ss : List Step) : List Key :=
  QuarticNumericLists.dedup (presentKeys (computedKeys x ss))

def classNumber (classes : List Key) (key : OptionalKey) : Bool × ℕ :=
  if key.1 then
    let i := classes.findIdx (keyEq key.2)
    (decide (i<classes.length),i)
  else (false,0)

end RSGPaper.QuarticNumericPalette

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticNumericDirections

open RSGRecognition
open EIGNumericRuntime
open QuarticNumericField
open QuarticNumericData
open QuarticCompilerSizes
open QuarticNumericLayout
open QuarticNumericPalette
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

abbrev Config := Word × ℕ × ℕ

def fieldSize (side : ℕ) : ℕ := 2*coreWidth side+3

def nativeSize (side : ℕ) : ℕ := 3*fieldSize side

def fieldTokens (fuel : Word) (side : ℕ) : Word := fuel.take (fieldSize side)

def config (fuel : Word) (side : ℕ) : Config := (fuel,side,modulus fuel (fieldTokens fuel side))

def inputNative (x : Config) (data : ℕ) : ℕ :=
  let width := fieldTokens x.1 x.2.1
  let removed := exclude x.1 x.2.1 0 data
  let a := QuarticNumericFieldOps.squarefree width x.2.2 data
  let b := QuarticNumericFieldOps.polar width x.2.2 data removed
  splice x.1 (2*fieldSize x.2.1) data (a ^^^ b)

def direction (x : Config) (data : ℕ) : ℕ :=
  inputNative x data + cap x.1 (2*nativeSize x.2.1)

def block (x : Config) (k p : ℕ) : ℕ := slice x.1 (k*fieldSize x.2.1) (fieldSize x.2.1) p

def dualBit (x : Config) (j a i : ℕ) : Bool :=
  let w := fieldTokens x.1 x.2.1
  dot w (QuarticNumericFieldOps.polar w x.2.2 j (power w i)) a

def dual (x : Config) (j a : ℕ) : ℕ :=
  OAI.MetricKMedian.Binary.Word.value ((indices (fieldTokens x.1 x.2.1)).map (dualBit x j a))

def secondProfile (x : Config) (p : ℕ) : ℕ :=
  let j := block x 0 p
  let a := block x 1 p
  let z := block x 2 p
  let w := fieldTokens x.1 x.2.1
  splice x.1 (fieldSize x.2.1) (dual x j a) (QuarticNumericFieldOps.squarefree w x.2.2 j ^^^ z)

end RSGPaper.QuarticNumericDirections

end

section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace RSGPaper.QuarticNumericChart

open RSGRecognition
open EIGNumericRuntime
open QuarticCompilerSizes
open QuarticNumericLayout
open ChartNumericInput
open QuarticVertexNumbers
open QuarticUncoloredChart
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

abbrev Shape := Word × ℕ × ℕ × ℕ

def posDim (x : Shape) : ℕ := 14*x.2.1+2

def labDim (x : Shape) : ℕ := 14*x.2.2.1+2

def sideDim (x : Shape) : ℕ := x.2.2.2

def codes (x : Shape) : List ℕ :=
  boundedRange x.1 (cap x.1 (posDim x+1+labDim x+sideDim x))

def position (x : Shape) (v : ℕ) : ℕ :=
  v / cap x.1 (labDim x+sideDim x)

def label (x : Shape) (v : ℕ) : ℕ :=
  v % cap x.1 (labDim x+sideDim x)

abbrev RawVertex := ℕ × ℕ × Bool × ℕ

def unflatten (x : Shape) (v : ℕ) : RawVertex :=
  let p := position x v
  let l := label x v
  (slice x.1 0 (posDim x) p,slice x.1 0 (labDim x) l,p.testBit (posDim x),
    slice x.1 (labDim x) (sideDim x) l)

def flatten (x : Shape) (v : RawVertex) : ℕ :=
  let p := splice x.1 (posDim x) v.1 v.2.2.1.toNat
  let l := splice x.1 (labDim x) v.2.1 v.2.2.2
  splice x.1 (labDim x+sideDim x) l p

def row (x : Shape) (v : ℕ) : Word :=
  QuarticNumericField.bits (x.1.take (posDim x+1)) (position x v) ++
    QuarticNumericField.bits (x.1.take (labDim x+sideDim x)) (label x v)

end RSGPaper.QuarticNumericChart

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace RSGPaper.QuarticNumericNative

open RSGRecognition
open EIGNumericRuntime
open QuarticNumericData
open QuarticNumericDirections
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticNumericPalette
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

def positionSize (side : ℕ) : ℕ := 2*nativeSize side+1

def tokens (x : Config) : Word := x.1.take (positionSize x.2.1)

def nativeTokens (x : Config) : Word := x.1.take (nativeSize x.2.1)

def unit (x : Config) (i : ℕ) : ℕ := cap x.1 i

def lower (x : Config) (p : ℕ) := slice x.1 0 (nativeSize x.2.1) p

def upper (x : Config) (p : ℕ) := slice x.1 (nativeSize x.2.1) (nativeSize x.2.1) p

def high (x : Config) (p : ℕ) : Bool := p.testBit (2*nativeSize x.2.1)

def assemble (x : Config) (u v : ℕ) (one : Bool) : ℕ :=
  splice x.1 (nativeSize x.2.1) u (splice x.1 (nativeSize x.2.1) v one.toNat)

def dotNative (x : Config) (p q : ℕ) : Bool := dot (nativeTokens x) p q

def pairing (x : Config) (p q : ℕ) : Bool := dot (tokens x) p q

def dataPart (x : Config) (p : ℕ) : ℕ := slice x.1 0 (coreWidth x.2.1) p

def masked (x : Config) (p : ℕ) : ℕ :=
  dataPart x p ^^^ exclude x.1 x.2.1 0 (dataPart x p)

def select (b : Bool) (n : ℕ) : ℕ := if b then n else 0

def profilePart (x : Config) (h : Bool) (a : ℕ) : ℕ := select h a ^^^ masked x a

attribute [local irreducible] assemble lower upper high masked dotNative select profilePart

def firstProfile (x : Config) (p : ℕ) : ℕ :=
  let u := lower x p
  let v := upper x p
  let h := high x p
  assemble x (profilePart x h v) (profilePart x h u) (dotNative x u v)

def polar (x : Config) (p q : ℕ) : ℕ :=
  let s := high x p
  let t := high x q
  let pu := lower x p
  let pv := upper x p
  let qu := lower x q
  let qv := upper x q
  assemble x (select s qv ^^^ select t pv) (select s qu ^^^ select t pu)
    (dotNative x pu qv ^^ dotNative x qu pv)

end RSGPaper.QuarticNumericNative

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticNumericModel

open RSGRecognition
open EIGNumericRuntime
open EIGRawCoefficients
open QuarticCompilerSizes
open QuarticNumericField
open QuarticNumericData
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly)
open QMCNumericRuntime (parser_take_poly)

abbrev Context := Word × ℕ
abbrev Monomial := List ℕ × Bool
abbrev Model := List Monomial
abbrev FieldTerm := ℕ × ℕ × ℕ × ℕ × ℕ

def coreTokens (x : Context) : Word := x.1.take (x.2+1)

def tags (side : ℕ) : List ℕ := [core side 0 side,core side 1 side,core side 2 side]

def support (side : ℕ) (t : FieldTerm) : List ℕ :=
  let p := t.1
  let q := 5-p
  [selector side p,aux side p t.2.1 t.2.2.1,core side (firstGroup q) t.2.2.2.1,
    core side (secondGroup q) t.2.2.2.2]

def coefficient (w : Word) (m : ℕ) (t : FieldTerm) : Bool :=
  let a := power w t.2.2.1
  let l := power w t.2.2.2.1
  let r := power w t.2.2.2.2
  let left := if t.2.1=0 then l else QuarticNumericReduction.multiplyMod w m l l
  QuarticNumericFieldOps.trace w m
    (QuarticNumericReduction.multiplyMod w m (QuarticNumericReduction.multiplyMod w m a left) r)

def coreTriples (xs : List ℕ) : List (ℕ × ℕ × ℕ) := xs.product (xs.product xs)

def terms (x : Context) : List FieldTerm :=
  (List.range 6).product ([0,1].product (coreTriples (indices (coreTokens x))))

def prepared (x : Context) : Model :=
  let width := coreTokens x
  let m := modulus x.1 width
  (tags x.2,true)::((terms x).map fun term => (support x.2 term,coefficient width m term))

def contains (codes : List ℕ) (i : ℕ) : Bool := !ColorRemovalNumeric.absent i codes

def subset (left right : List ℕ) : Bool := left.all (contains right)

def equalSupport (ul ur : List ℕ) : Bool := subset ul ur && subset ur ul

def coefficientAt (p : Model) (target : List ℕ) : Bool :=
  xorSum (p.map fun r => equalSupport r.1 target && r.2)

def derivativeTerm (term : Monomial) (i v : ℕ) : Bool :=
  term.2 && contains term.1 i && term.1.all (fun j => decide (j=i) || v.testBit j)

def gradientBit (p : Model) (i v : ℕ) : Bool := xorSum (p.map (fun t => derivativeTerm t i v))

def gradient (width : Word) (p : Model) (v : ℕ) : ℕ :=
  OAI.MetricKMedian.Binary.Word.value ((indices width).map fun i => gradientBit p i v)

def tensor (width : Word) (p : Model) (a b c : ℕ) : ℕ :=
  (gradient width p 0 ^^^ gradient width p a ^^^ gradient width p b ^^^ gradient width p c) ^^^
    (gradient width p (a ^^^ b) ^^^ gradient width p (a ^^^ c) ^^^ gradient width p (b ^^^ c) ^^^
      gradient width p (a ^^^ b ^^^ c))

end RSGPaper.QuarticNumericModel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticNumericLocalRows

open RSGRecognition
open EIGNumericRuntime
open QuarticCompilerSizes
open QuarticNumericLayout
open QuarticNumericData
open QuarticNumericDirections
open QuarticNumericNative
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev Entry := ℕ × ℕ × Bool

attribute [local irreducible] firstProfile secondProfile pairing lower assemble polar

def points (x : Config) : List ℕ :=
  boundedRange x.1 (cap x.1 (positionSize x.2.1))

def dataCubes (x : Config) : List ℕ :=
  boundedRange x.1 (cap x.1 (coreWidth x.2.1))

def axisIndices (x : Config) : List ℕ := List.range (tokens x).length

def nativeIndices (x : Config) : List ℕ := List.range (nativeTokens x).length

def dataIndices (x : Config) : List ℕ := List.range (widthTokens x.1 x.2.1).length

def firstMask (x : Config) (f : ℕ) : ℕ := splice x.1 (coreWidth x.2.1) 0 f

def secondMask (x : Config) (f : ℕ) : ℕ := splice x.1 (coreWidth x.2.1+positionSize x.2.1) 0 f

def firstScalar (x : Config) (p : ℕ) : Entry :=
  (p,firstMask x p,pairing x p (firstProfile x p))

def secondScalar (x : Config) (p : ℕ) : Entry :=
  (p,secondMask x p,pairing x p (secondProfile x (lower x p)))

def firstUnitAllowed (x : Config) (i j : ℕ) : Bool :=
  (points x).all fun p => !((polar x (unit x i) p).testBit j)

def firstUnit (x : Config) (i j : ℕ) : Entry :=
  let p := unit x i
  (p,firstMask x (unit x j),(firstProfile x p).testBit j)

def firstPair (x : Config) (i j : ℕ) : Entry :=
  let p := unit x i ^^^ unit x j
  let form := splice x.1 (nativeSize x.2.1) 0 p
  (p,firstMask x form,pairing x form (firstProfile x p))

def secondAllowed (x : Config) (mask : ℕ) : Bool :=
  decide (slice x.1 0 (2*fieldSize x.2.1) mask=0)

def secondUnit (x : Config) (i mask : ℕ) : Entry :=
  (unit x i,secondMask x mask,false)

def singleData (x : Config) (p i : ℕ) : Entry := (p,unit x i,false)

def withinGroup (x : Config) (i j : ℕ) : Entry := singleData x (unit x j) i

def mixedData (x : Config) (i j : ℕ) : Entry :=
  let p := unit x i ^^^ unit x j
  (p,p,false)

end RSGPaper.QuarticNumericLocalRows

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.QuarticNumericCouplers

open RSGRecognition
open EIGNumericRuntime
open EIGRawCoefficients
open QuarticNumericLocalRows
open QuarticNumericModel
open QuarticNumericNative
open QuarticNumericDirections
open QuarticNumericData
open QuarticNumericLayout
open QuarticCompilerSizes
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open VIGSATParser (list_all_poly)

abbrev Input := Config × Model

attribute [local irreducible] assemble lower upper firstProfile secondProfile pairing
attribute [local irreducible] QuarticNumericModel.gradient tensor coefficientAt dataPart firstMask secondMask unit

def dataFuel (x : Config) : Word := widthTokens x.1 x.2.1

def dataDot (x : Config) (a b : ℕ) : Bool := QuarticNumericPalette.dot (dataFuel x) a b

def swapClear (x : Config) (p : ℕ) : ℕ := assemble x (upper x p) (lower x p) false

def upperData (x : Config) (a : ℕ) : ℕ := splice x.1 (nativeSize x.2.1) 0 a

def auxPart (x : Config) (a : ℕ) : ℕ := a-a%cap x.1 (4*(x.2.1+1))

def tripleAt (p : Model) (i j k l : ℕ) : Bool :=
  !(decide (l=i) || decide (l=j) || decide (l=k)) && coefficientAt p [l,k,j,i]

def tripleMask (x : Input) (i j k : ℕ) : ℕ :=
  OAI.MetricKMedian.Binary.Word.value ((dataIndices x.1).map (tripleAt x.2 i j k))

attribute [local irreducible] tripleAt tripleMask

def triple (x : Input) (i j k : ℕ) : Entry :=
  let data := unit x.1 i ^^^ unit x.1 j ^^^ unit x.1 k
  let p := assemble x.1 data 0 true
  let ρ := upperData x.1 (tripleMask x i j k)
  let constant := coefficientAt x.2 [k,j,i] ^^ pairing x.1 ρ (firstProfile x.1 p)
  (p,data ^^^ firstMask x.1 ρ,constant)

def fromProfile (x : Config) (p : ℕ) : ℕ := secondProfile x (lower x p)

def secondSlope (x : Config) (a b : ℕ) : ℕ :=
  fromProfile x (a ^^^ b) ^^^ fromProfile x a ^^^ fromProfile x b

attribute [local irreducible] swapClear fromProfile secondSlope

def secondCoefficient (x : Config) (dir row i : ℕ) : Bool :=
  pairing x row (secondSlope x dir (swapClear x (unit x i)))

def secondCoupler (x : Config) (dir row : ℕ) : ℕ :=
  OAI.MetricKMedian.Binary.Word.value ((axisIndices x).map (secondCoefficient x dir row))

attribute [local irreducible] secondCoefficient secondCoupler

def secondClause (x : Config) (dir row : ℕ) : Entry :=
  (dir,secondMask x row ^^^ firstMask x (secondCoupler x dir row),false)

attribute [local irreducible] dataDot auxPart

def measured (x : Input) (u ℓ v : ℕ) : Bool :=
  dataDot x.1 ℓ (auxPart x.1 (gradient (dataFuel x.1) x.2 (u ^^^ v) ^^^ gradient (dataFuel x.1) x.2 v))

def auxiliaryCoefficient (x : Input) (u ℓ i : ℕ) : Bool :=
  measured x u ℓ (unit x.1 i) ^^ measured x u ℓ 0

attribute [local irreducible] measured auxiliaryCoefficient

def auxiliaryMask (x : Input) (u ℓ : ℕ) : ℕ :=
  OAI.MetricKMedian.Binary.Word.value ((dataIndices x.1).map (auxiliaryCoefficient x u ℓ))

attribute [local irreducible] auxiliaryMask upperData

def auxiliaryClause (x : Input) (u ℓ : ℕ) : Entry :=
  (direction x.1 u,auxPart x.1 ℓ ^^^ firstMask x.1 (upperData x.1 (auxiliaryMask x u ℓ)),false)

def tensorTest (x : Input) (u ℓ a b : ℕ) : Bool :=
  !dataDot x.1 ℓ (auxPart x.1 (tensor (dataFuel x.1) x.2 u a b))

attribute [local irreducible] tensorTest

def allowAux (x : Input) (u ℓ : ℕ) : Bool :=
  let words := dataCubes x.1
  words.all fun a => words.all (tensorTest x u ℓ a)

end RSGPaper.QuarticNumericCouplers

end

section

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace RSGPaper.QuarticNumericGuards

open RSGRecognition
open QuarticNumericLocalRows
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericData
open QuarticNumericCouplers
open QuarticNumericSAT (RawGuardLiteral RawGuardClause)
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

variable {A B : Type}

def filterEntries (entries : A → List B) (test : A → B → Bool)
    (make : A → B → Entry) (x : A) : List Entry :=
  ((entries x).filter (test x)).map (make x)

def firstScalars (x : Config) : List Entry := (points x).map (firstScalar x)

def secondScalars (x : Config) : List Entry := (points x).map (secondScalar x)

def firstUnits (x : Config) : List Entry :=
  filterEntries (fun x => (axisIndices x).product (axisIndices x))
    (fun x p => firstUnitAllowed x p.1 p.2) (fun x p => firstUnit x p.1 p.2) x

def firstPairs (x : Config) : List Entry :=
  filterEntries (fun x => (nativeIndices x).product (nativeIndices x))
    (fun _ p => !decide (p.1=p.2)) (fun x p => firstPair x p.1 p.2) x

def secondUnits (x : Config) : List Entry :=
  filterEntries (fun x => (axisIndices x).product (points x))
    (fun x p => secondAllowed x p.2) (fun x p => secondUnit x p.1 p.2) x

def outside (x : Config) : List Entry :=
  ((points x).filter (fun p => decide (dataPart x p=0))).flatMap fun p =>
    (dataIndices x).map (singleData x p)

def within (x : Config) : List Entry :=
  filterEntries (fun x => (dataIndices x).product (dataIndices x))
    (fun x p => decide (group x.2.1 p.1 = group x.2.1 p.2)) (fun x p => withinGroup x p.1 p.2) x

def mixed (x : Config) : List Entry :=
  filterEntries (fun x => (dataIndices x).product (dataIndices x))
    (fun _ p => !decide (p.1=p.2)) (fun x p => mixedData x p.1 p.2) x

def tripleAllowed (side i j k : ℕ) : Bool :=
  !(isReal side i) && !(decide (group side i=group side j) ||
    decide (group side i=group side k) || decide (group side j=group side k))

def triples (x : Input) : List Entry :=
  filterEntries (fun x => let i := dataIndices x.1; i.product (i.product i))
    (fun x p => tripleAllowed x.1.2.1 p.1 p.2.1 p.2.2)
    (fun x p => triple x p.1 p.2.1 p.2.2) x

def shared (x : Input) : List Entry :=
  firstScalars x.1 ++ secondScalars x.1 ++ firstUnits x.1 ++ firstPairs x.1 ++ secondUnits x.1 ++
    outside x.1 ++ within x.1 ++ mixed x.1 ++ triples x

def literalIndex (j : ℕ) (c : RawGuardClause) : ℕ := c.findIdx (fun l => decide (l.1=j))

def channelInput (x : Config) (j : ℕ) (c : RawGuardClause) : Bool × ℕ :=
  let i := literalIndex j c
  if i<c.length then
    let l : RawGuardLiteral := (getElem? c i).getD (0,0,false)
    (true,literal x.1 x.2.1 l.2.1 l.2.2)
  else (false,0)

attribute [local irreducible] channelInput secondClause

def quadraticRows (x : Config) (j : ℕ) (c : RawGuardClause) : List Entry :=
  let dir := direction x (channelInput x j c).2
  (points x).map (secondClause x dir)

attribute [local irreducible] allowAux auxiliaryClause

def auxiliaryRows (x : Input) (j : ℕ) (c : RawGuardClause) : List Entry :=
  let u := channelInput x.1 j c
  if u.1 then ((dataCubes x.1).filter (allowAux x u.2)).map (auxiliaryClause x u.2) else []

abbrev Request := Input × ℕ × List RawGuardClause

attribute [local irreducible] quadraticRows auxiliaryRows shared

def clauseRows (x : Request) : List Entry :=
  (x.2.2.flatMap (quadraticRows x.1.1 x.2.1)) ++ (x.2.2.flatMap (auxiliaryRows x.1 x.2.1))

def allEntries (x : Request) (copy : Bool) : List Entry :=
  if copy then shared x.1 else shared x.1++clauseRows x

end RSGPaper.QuarticNumericGuards

end

section

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace RSGPaper.QuarticNumericSteps

open RSGRecognition
open EIGNumericRuntime
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericLocalRows
open QuarticNumericData
open QuarticNumericCouplers
open QuarticCompilerSizes
open QuarticNumericProfile
open QuarticNumericLayout
open QuarticNumericSAT (RawGuardClause)
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev Step := QuarticNumericPalette.Step
abbrev Plan := QuarticNumericCouplers.Input × List RawGuardClause

attribute [local irreducible] splice firstMask secondMask unit high lower upper dotNative
attribute [local irreducible] QuarticNumericGuards.allEntries QuarticNumericGuards.channelInput direction

def shiftInto (x : Config) (width factor value : ℕ) : ℕ :=
  splice x.1 (factorStart width factor) 0 value

def posAt (x : Config) (factor value : ℕ) : ℕ := shiftInto x (positionSize x.2.1) factor value

def labAt (x : Config) (factor value : ℕ) : ℕ := shiftInto x (labWidthRaw x.2.1) factor value

attribute [local irreducible] posAt labAt

def comparisonPos (x : Config) (j a : ℕ) : ℕ :=
  posAt x (2*j) a ^^^ posAt x (2*j+1) a ^^^ posAt x 14 1

def comparisonMask (x : Config) (j mask : ℕ) : ℕ := labAt x (2*j) mask ^^^ labAt x (2*j+1) mask

attribute [local irreducible] comparisonMask

def comparisonRows (x : Config) (j a : ℕ) : List ℕ :=
  comparisonMask x j (firstMask x a)::comparisonMask x j (secondMask x a)::
    (((dataIndices x).filter (fun i => decide (a=unit x i))).map (fun i => comparisonMask x j (unit x i)))

def guardPosition (x : Config) (factor a : ℕ) : ℕ :=
  posAt x factor a ^^^ posAt x 14 1 ^^^ (if high x a then posAt x 15 1 else 0)

def guardMask (x : Config) (factor : ℕ) (e : Entry) : ℕ :=
  labAt x factor e.2.1 ^^^ (if e.2.2 then labAt x 14 1 else 0)

def guardRows (x : Config) (factor a : ℕ) (entries : List Entry) : List ℕ :=
  (entries.filter fun e => decide (e.1=a)).map (guardMask x factor)

def geometry (x : Config) (a : ℕ) : Bool :=
  high x a && dotNative x (lower x a) (upper x a)

abbrev ChannelPlan := Config × ℕ × List Entry × List Entry

attribute [local irreducible] geometry comparisonPos comparisonRows guardPosition guardRows

def atPosition (x : ChannelPlan) (a : ℕ) : List Step :=
  let cfg := x.1
  let j := x.2.1
  let primary := if geometry cfg a then [(posAt cfg (2*j) a,[]),(posAt cfg (2*j+1) a,[])] else []
  let extra := if a=0 then [] else
    [(comparisonPos cfg j a,comparisonRows cfg j a),
     (guardPosition cfg (2*j) a,guardRows cfg (2*j) a x.2.2.1),
     (guardPosition cfg (2*j+1) a,guardRows cfg (2*j+1) a x.2.2.2)]
  primary ++ extra

attribute [local irreducible] atPosition

def channelPlan (x : Plan) (j : ℕ) : ChannelPlan :=
  let request : QuarticNumericGuards.Request := (x.1,j,x.2)
  (x.1.1,j,QuarticNumericGuards.allEntries request false,QuarticNumericGuards.allEntries request true)

def channelSteps (x : Plan) (j : ℕ) : List Step :=
  let channel := channelPlan x j
  (points channel.1).flatMap (atPosition channel)

def clausePart (x : Config) (c : RawGuardClause) (j : ℕ) : ℕ :=
  posAt x (2*j) (direction x (QuarticNumericGuards.channelInput x j c).2)

attribute [local irreducible] clausePart

def clauseStep (x : Config) (c : RawGuardClause) : Step :=
  (clausePart x c 0 ^^^ clausePart x c 1 ^^^ clausePart x c 2 ^^^ clausePart x c 3 ^^^
    clausePart x c 4 ^^^ clausePart x c 5 ^^^ clausePart x c 6,[])

def binarySteps (x : Config) : List Step := [(posAt x 14 1,[]),(posAt x 15 1,[])]

attribute [local irreducible] channelSteps clauseStep binarySteps

def steps (x : Plan) : List Step :=
  ((List.range 7).flatMap (channelSteps x) ++ binarySteps x.1.1) ++ x.2.map (clauseStep x.1.1)

end RSGPaper.QuarticNumericSteps

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace RSGPaper.QuarticNumericNativeCorrect

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericLayout
open QuarticChannelLayout
open QuarticCompilerSizes
open QuarticCanonicalProfiles

def nativeCode (side : ℕ) (p : QuarticLiteralDirection.Position side) : ℕ :=
  vectorCode ((positionEquiv (firstWidth side)).symm p)

def Room (x : Config) : Prop := posWidth x.2.1 ≤ x.1.length

end RSGPaper.QuarticNumericNativeCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000

namespace RSGPaper.QuarticNumericStepPositions

open RSGRecognition
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericNative
open QuarticNumericSteps
open QuarticNumericProfile
open QuarticGraphSteps
open QuarticEffectiveChart
open QuarticCanonicalProfiles
open QuarticChannelLayout

def PositionFits (x : Config) : Prop := 14*posWidth x.2.1+2 ≤ x.1.length

end RSGPaper.QuarticNumericStepPositions

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericLocalForms

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericNativeCorrect
open QuarticNumericDirections
open QuarticNumericNative
open QuarticNumericLocalRows
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticLiteralDirection (Data Position)

def LabFits (x : Config) : Prop := labWidth x.2.1 ≤ x.1.length

def labelCube (side : ℕ) (a : Label side) : Cube (labWidth side) :=
  (labelEquiv (dataWidth side) (firstWidth side)).symm a

def Coefficients (side : ℕ) (mask : ℕ) (L : Label side →ₗ[Bit] Bit) : Prop :=
  ∃ a : Label side, mask = vectorCode (labelCube side a) ∧
    ∀ y : Label side, CubicGauge.dot (labelCube side y) (labelCube side a) = L y

def EncodesEntry {side : ℕ} {clauses : List (Clause side)} {j : QuarticGraphSteps.Channel} {copy : Bool}
    (b : Entry) (a : QuarticGuardEntries.Entry clauses j copy) : Prop :=
  b.1 = nativeCode side a.1 ∧ Coefficients side b.2.1 a.2.val.1 ∧ b.2.2 = toBool a.2.val.2

end RSGPaper.QuarticNumericLocalForms

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.QuarticNumericKernel

open RSGRecognition
open EIGNumericRuntime
open EIGRawCoefficients
open QuarticCompilerSizes
open QuarticNumericProfile
open QuarticNumericPalette
open OAI.MetricKMedian.Binary.Automatic

def factorFor (r j : ℕ) : ℕ := if j<14*r then j/r else 14+(j-14*r)

def coordinateFor (r j : ℕ) : ℕ := if j<14*r then j%r else 0

def matrixAddress (b : Base) (position j : ℕ) : ℕ :=
  let k := factorFor b.2.2 j
  let p := factorValue b.1 b.2.1 k position
  tableAddress b.1 b.2.1 b.2.2 k p (coordinateFor b.2.2 j)

def contribution (b : Base) (p shift coeff address j : ℕ) : Bool :=
  coeff.testBit j &&
    (decide (matrixAddress b p j=address) ^^ decide (matrixAddress b (p ^^^ shift) j=address))

def entry (b : Base) (position shift coeff address : ℕ) : Bool :=
  xorSum ((List.range (labelFuel b).length).map (contribution b position shift coeff address))

def row (b : Base) (table : Word) (position shift coeff : ℕ) : EIGLinearSolve.Row :=
  ((List.range table.length).map (entry b position shift coeff),false)

def positions (b : Base) : List ℕ := boundedRange b.1 (cap b.1 (posDim b))

abbrev MatrixInput := Base × Word × List Step

def matrix (b : Base) (table : Word) (ss : List Step) : List EIGLinearSolve.Row :=
  ss.flatMap fun s => (positions b).flatMap fun p => s.2.map (row b table p s.1)

def generators (x : MatrixInput) : List Word := QuarticKernelRuntime.generators (x.2.1,matrix x.1 x.2.1 x.2.2)

end RSGPaper.QuarticNumericKernel

end

section

set_option autoImplicit false
set_option maxHeartbeats 1850000

namespace RSGPaper.QuarticNumericKernelCorrect

open RSGRecognition
open QuarticNumericKernel
open QuarticGraphSteps
open QuarticGraphColors
open QuarticProfileKernel
open QuarticProfileMatrix
open QuarticNumericPalette
open QuarticCompilerSizes
open QuarticEffectiveChart
open ChartNumericInput
open EIGSiteChecks

def positionCode (b : Base) (p : Positions (fun _ => b.2.1)) : ℕ := vectorCode (flatten b.2.1 p)
def labelCode (b : Base) (z : Labels (fun _ => b.2.2)) : ℕ := vectorCode (flatten b.2.2 z)

def Mask (b : Base) (m : ℕ) (ℓ : Labels (fun _ => b.2.2) →ₗ[Bit] Bit) : Prop :=
  ∀ z, QuarticNumericPalette.dot (labelFuel b) (labelCode b z) m = toBool (ℓ z)

def StepMask (b : Base) (R : Rules (fun _ => b.2.1) (fun _ => b.2.2))
    (t : QuarticGraphColors.Step (fun _ => b.2.1)) (s : QuarticNumericPalette.Step) : Prop :=
  s.1 = positionCode b (position R t) ∧ List.Forall₂ (Mask b) s.2 (rowMaps R t)

end RSGPaper.QuarticNumericKernelCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace RSGPaper.QuarticNumericGlobalForms

open RSGRecognition
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericSteps
open QuarticNumericProfile
open QuarticNumericKernelCorrect
open QuarticNumericLocalForms
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticGraphSteps
open QuarticEffectiveChart
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticProfileKernel
open QuarticGuardTable

abbrev base (x : Config) : QuarticNumericPalette.Base := (x.1,posWidth x.2.1,labWidth x.2.1)

def LabelSpaceFits (x : Config) : Prop := QuarticNumericPalette.labDim (base x) ≤ x.1.length

end RSGPaper.QuarticNumericGlobalForms

end

section

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace RSGPaper.QuarticNumericDirectionsCorrect

open RSGRecognition
open BooleanMonomials
open ChartNumericInput
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericNative
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticEffectiveDirections
open QuarticCanonicalProfiles
open QuarticNumericField

def FieldRoom (fuel : Word) (side : ℕ) : Prop := 2^(fieldSize side) ≤ fuel.length

end RSGPaper.QuarticNumericDirectionsCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 3800

namespace RSGPaper.QuarticNumericAtPoint

open RSGRecognition
open ChartNumericInput
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericSteps
open QuarticNumericStepPositions
open QuarticNumericGlobalForms
open QuarticNumericLocalForms
open QuarticNumericKernelCorrect
open QuarticNumericProfile
open QuarticGraphSteps
open QuarticGraphColors
open QuarticProfileKernel
open QuarticChannelLayout
open QuarticCanonicalProfiles
open QuarticGuardTable
open QuarticEffectiveSteps

variable {x : Config}
abbrev TypedStep (x : Config) := QuarticGraphColors.Step (fun _ => posWidth x.2.1)

def candidates (j : Channel) (a : Pos (posWidth x.2.1)) : List (TypedStep x) :=
  [.primary j false a,.primary j true a,.comparison j a,.guard j false a,.guard j true a]

end RSGPaper.QuarticNumericAtPoint

end

section

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace RSGPaper.QuarticNumericAuxCorrect

open RSGRecognition
open ChartNumericInput
open BooleanMonomials
open CubicGauge
open EIGSiteChecks
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericCouplers
open QuarticNumericLayout
open QuarticCompilerSizes
open QuarticChannelLayout
open QuarticLiteralDirection (Data)
open QuarticCoreProjection
open QuarticNumericNative (unit)

def rowCoefficients (s : ℕ) (row : Data s →ₗ[Bit] Bit) : Data s := fun i => row (e i)

end RSGPaper.QuarticNumericAuxCorrect

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericClauseInput

open QuarticNumericSAT
open QuarticNumericSATCorrect
open QuarticNumericGuards
open QuarticNumericDirections
open QuarticChannelLayout
open QuarticFiniteIndex
open ChartNumericInput
open QuarticGraphSteps
open RSGRecognition

def ValidClause (side : ℕ) (c : RawGuardClause) : Prop := ∀ l ∈ c, l.2.1 < side^4

end RSGPaper.QuarticNumericClauseInput

end

section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RSGPaper.QuarticNumericOutput

open RSGRecognition
open EIGNumericRuntime
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

def unary (source : Word) : Word := source.map (fun _ => true) ++ [false]

def flatten : List Word → Word := List.flatten

def graph (rows : List Word) : Word := unary (rows.map fun _ => false) ++ flatten rows

def chart (d r : Word) (rows : List Word) : Word := unary d ++ unary r ++ flatten rows

def perms (tables : List Word) : Word := unary (tables.map fun _ => false) ++ flatten tables

def wire (graphBits chartBits generators : Word) : Word := frame graphBits ++ chartBits ++ generators

end RSGPaper.QuarticNumericOutput

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericGenerators

open RSGRecognition
open EIGNumericRuntime
open QuarticNumericChart
open QuarticNumericKernel
open QuarticCompilerSizes
open OAI.MetricKMedian.Binary.Automatic

abbrev Generator := ℕ × ℕ × ℕ × Word

def base (x : Shape) : QuarticNumericPalette.Base := (x.1,x.2.1,x.2.2.1)

def profileAt (x : Shape) (p : ℕ) (table : Word) : ℕ :=
  OAI.MetricKMedian.Binary.Word.value ((List.range (QuarticNumericPalette.labelFuel (base x)).length).map
    fun j => table[matrixAddress (base x) p j]?.getD false)

def directions (x : Shape) : List Generator :=
  (positions (base x)).map fun p => (0,p,0,[])

def kernel (tables : List Word) : List Generator := tables.map fun b => (1,0,0,b)

def sideCodes (x : Shape) : List ℕ := boundedRange x.1 (cap x.1 (sideDim x))

def sideActions (x : Shape) : List Generator := [2,3].flatMap fun tag =>
  (sideCodes x).flatMap fun l => (sideCodes x).map fun r => (tag,l,r,[])

def emission (x : Shape) (words : List Word) : List Generator :=
  directions x ++ kernel words ++ sideActions x

def move (x : Shape) (g : Generator) (v : RawVertex) : RawVertex :=
  if g.1=0 then (v.1 ^^^ g.2.1,v.2)
  else if g.1=1 then (v.1,v.2.1 ^^^ profileAt x v.1 g.2.2.2,v.2.2) else
    (v.1,v.2.1, (v.2.2.1 ^^ decide (g.1=3)),
      v.2.2.2 ^^^ (if v.2.2.1 then g.2.2.1 else g.2.1))

def image (x : Shape) (g : Generator) (v : ℕ) : ℕ :=
  flatten x (move x g (unflatten x v))

end RSGPaper.QuarticNumericGenerators

end

section

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace RSGPaper.QuarticNumericPlanting

open RSGRecognition
open EIGNumericRuntime
open QuarticCompilerSizes
open QuarticNumericField
open ChartNumericInput
open ColorRemovalNumericFold
open ColorRemovalNumericPalette
open ColorRemovalWordPlan
open ColorRemovalRigidity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

abbrev StepCode := ColorRemovalNumericFold.StepCode
abbrev Config := Word × Word × ℕ

def replicateBounded {A : Type} [Inhabited A] (fuel : Word) (count : ℕ) (v : A) : List A :=
  (boundedRange fuel count).map fun _ => v

def widthFuel (x : Config) : Word := x.1.take x.2.2

def basis (x : Config) : List ℕ := (indices (widthFuel x)).map (power (widthFuel x))

def schedule (x : Config) : List StepCode := (indices (widthFuel x)).flatMap fun i =>
  replicateBounded x.1 (i+3) (true,power (widthFuel x) i)

def base (x : Config) : List ℕ := run x.2.1 (basis x) [0] (schedule x)

def bin (x : Config) (i : ℕ) : List ℕ := run x.2.1 (basis x) (base x)
  (replicateBounded x.1 (i+1) ((false,0) : StepCode))

end RSGPaper.QuarticNumericPlanting

end

section

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace RSGPaper.QuarticNumericEmit

open RSGRecognition
open QuarticNumericChart
open QuarticNumericGenerators
open QuarticNumericOutput
open OAI.MetricKMedian.Binary.Automatic
open QMCNumericRuntime (parser_take_poly)

abbrev Coloring := Shape × QuarticNumericPlanting.Config × List QuarticNumericPalette.Step × List QuarticNumericPalette.Key

def color (x : Coloring) (p l : ℕ) : Bool × ℕ :=
  QuarticNumericPalette.classNumber x.2.2.2
    (QuarticNumericPalette.lookup (base x.1) x.2.2.1 (p,l))

def linked (x : Coloring) (u v : RawVertex) : Bool :=
  let selected := color x (u.1 ^^^ v.1) (u.2.1 ^^^ v.2.1)
  selected.1 && !(ColorRemovalNumeric.absent (u.2.2.2 ^^^ v.2.2.2)
    (QuarticNumericPlanting.bin x.2.1 selected.2))

def adjacent (x : Coloring) (u v : RawVertex) : Bool :=
  let sameSide := u.2.2.1 == v.2.2.1
  (decide (u.1=v.1) && decide (u.2.1=v.2.1) && !sameSide) || (sameSide && linked x u v)

def adjacency (x : Coloring) (u v : ℕ) : Bool :=
  adjacent x (unflatten x.1 u) (unflatten x.1 v)

def graphRows (x : Coloring) : List Word :=
  (codes x.1).map fun i => (codes x.1).map (adjacency x i)

def chartBytes (x : Shape) : Word :=
  chart (x.1.take (posDim x+1)) (x.1.take (labDim x+sideDim x)) ((codes x).map (row x))

def matrixEntry (x : Shape) (g : Generator) (i j : ℕ) : Bool := decide (image x g i=j)

def generatorBytes (x : Shape) (g : Generator) : Word :=
  QuarticNumericOutput.flatten ((codes x).map fun i => (codes x).map (matrixEntry x g i))

attribute [local irreducible] generatorBytes graphRows chartBytes
attribute [local irreducible] QuarticNumericOutput.perms QuarticNumericOutput.graph QuarticNumericOutput.wire

def certificate (x : Shape) (gs : List Generator) : Word := perms (gs.map (generatorBytes x))

def encode (x : Coloring) (gs : List Generator) : Word :=
  wire (graph (graphRows x)) (chartBytes x.1) (certificate x.1 gs)

end RSGPaper.QuarticNumericEmit

end

section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace RSGPaper.QuarticNumericCompile

open RSGRecognition
open QuarticPaddingMachine
open QuarticCompilerSizes
open OAI.MetricKMedian.Binary.Automatic

attribute [local irreducible] QuarticNumericSteps.steps QuarticNumericDirections.config QuarticNumericModel.prepared
attribute [local irreducible] QuarticNumericGenerators.emission QuarticNumericKernel.generators
attribute [local irreducible] QuarticNumericEmit.encode QuarticNumericPalette.keys

def parsed (x : Accumulator) : VIGSATParser.Clauses := VIGSATParser.parse x.1

attribute [local irreducible] parsed

def side (x : Accumulator) : ℕ := QuarticPaddingInput.chosen (parsed x)

attribute [local irreducible] side

def shape (x : Accumulator) : QuarticNumericChart.Shape :=
  (x.2,posWidthRaw (side x),labWidthRaw (side x),labelWidthRaw (side x))

def plan (x : Accumulator) : QuarticNumericSteps.Plan :=
  ((QuarticNumericDirections.config x.2 (side x),QuarticNumericModel.prepared (x.2,side x)),
    QuarticNumericSAT.clauses (parsed x))

attribute [local irreducible] plan

def steps (x : Accumulator) : List QuarticNumericPalette.Step := QuarticNumericSteps.steps (plan x)

attribute [local irreducible] shape

def base (x : Accumulator) : QuarticNumericPalette.Base := QuarticNumericGenerators.base (shape x)

def labels (x : Accumulator) : QuarticNumericPlanting.Config :=
  (x.2,labelFuel x.2 (side x),labelWidthRaw (side x))

def kernel (x : Accumulator) : List Word :=
  QuarticNumericKernel.generators (base x,tableFuel x.2 (side x),steps x)

attribute [local irreducible] steps labels base

def coloring (x : Accumulator) : QuarticNumericEmit.Coloring :=
  (shape x,labels x,steps x,QuarticNumericPalette.keys (base x) (steps x))

attribute [local irreducible] coloring kernel

def build (x : Accumulator) : Word :=
  QuarticNumericEmit.encode (coloring x) (QuarticNumericGenerators.emission (shape x) (kernel x))

end RSGPaper.QuarticNumericCompile

end

section

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

namespace RSGPaper.QuarticNumericCompileOutput

open RSGRecognition
open QuarticCanonicalProfiles
open QuarticGraphReduction
open QuarticNumericKernelCorrect

open QuarticEffectiveExport
open QuarticEffectiveGraph
open QuarticEffectiveSteps
open QuarticCompiledPalette
open QuarticGuardTable
open QuarticGraphColors
open QuarticVertexNumbers
open EIGSiteChecks
open QuarticGraphSteps (Bit)

variable {s : ℕ}

def shape (s : ℕ) (fuel : Word) : QuarticNumericChart.Shape := (fuel,posWidth s,labWidth s,labelDimension s)

def base (s : ℕ) (fuel : Word) : QuarticNumericPalette.Base := (fuel,posWidth s,labWidth s)

def selectedRules (clauses : List (Clause s)) := QuarticCompiledPalette.rules (operations s) clauses

def selectedSteps (clauses : List (Clause s)) :=
  validSteps (QuarticCompiledPalette.directions (operations s)) clauses

def coloring (s : ℕ) (fuel labels : Word) (ss : List QuarticNumericPalette.Step) :
    QuarticNumericEmit.Coloring :=
  (shape s fuel,(fuel,labels,labelDimension s),ss,QuarticNumericPalette.keys (base s fuel) ss)

attribute [local irreducible] operations QuarticCompiledPalette.raw selectedRules selectedSteps

def numericGenerators (s : ℕ) (fuel table : Word) (ss : List QuarticNumericPalette.Step) : List QuarticNumericGenerators.Generator :=
  QuarticNumericGenerators.emission (shape s fuel) (QuarticNumericKernel.generators (base s fuel,table,ss))

end RSGPaper.QuarticNumericCompileOutput

end

section

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace RSGPaper.QuarticNumericCompileExact

open RSGRecognition
open QuarticCanonicalProfiles
open QuarticCompilerSizes
open QuarticPaddingPipeline
open QuarticNumericCompileOutput
open QuarticNumericKernelCorrect
open QuarticEffectiveExport
open QuarticGraphReduction
open QuarticSATWidth
open QuarticSATEncoding

def StepAgreement : Prop :=
  ∀ phi : Formula,
    let x := padded (formulaWord phi)
    let s := side phi
    let source := QuarticSATEncoding.clauses phi
    List.Forall₂ (StepMask (QuarticNumericCompileOutput.base s x.2) (selectedRules source))
      (selectedSteps source) (QuarticNumericCompile.steps x)

end RSGPaper.QuarticNumericCompileExact

end

section

set_option autoImplicit false

namespace RSGPaper.QuarticNumericStepScheduleExact

open RSGRecognition
open QuarticNumericDirections
open QuarticNumericGuards
open QuarticNumericLocalForms
open QuarticNumericSAT (RawGuardClause)
open QuarticGraphSteps (Channel)

def GuardAgreement (fuel : Word) (s : ℕ) (data : List RawGuardClause) : Prop :=
  let x := config fuel s
  let cs := data.map (QuarticNumericSATCorrect.decode s)
  ∀ (j : Channel) (copy : Bool),
    List.Forall₂ EncodesEntry (allEntries ((x,QuarticNumericModel.prepared (fuel,s)),j.val,data) copy)
      (QuarticEffectiveGuards.entries (QuarticEffectiveGraph.operations s) cs j copy)

end RSGPaper.QuarticNumericStepScheduleExact

end

section

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

namespace RSGPaper.QuarticNumericStepChannels

open RSGRecognition
open ChartNumericInput
open EIGNumericRuntime
open QuarticCompilerSizes
open QuarticNumericDirections
open QuarticNumericNativeCorrect
open QuarticNumericSteps
open QuarticNumericLocalRows
open QuarticNumericGlobalForms
open QuarticNumericStepPositions
open QuarticNumericLocalForms
open QuarticNumericKernelCorrect
open QuarticNumericGuards
open QuarticGraphSteps
open QuarticGraphColors
open QuarticProfileKernel
open QuarticGuardTable
open QuarticEffectiveSteps
open QuarticCanonicalProfiles
open QuarticNumericSAT (RawGuardClause)

def channelCandidates (x : Config) (dirs : ClauseDirections x.2.1) (cs : List (Clause x.2.1)) (j : Channel) :
    List (StepAt x.2.1) :=
  (cubes (posWidth x.2.1)).flatMap
    (fun p => (QuarticNumericAtPoint.candidates (x := x) j p).filter (validBit dirs cs))

end RSGPaper.QuarticNumericStepChannels

end

section

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace RSGPaper.QuarticNumericMachineAgreement

open RSGRecognition
open QuarticCompilerSizes
open QuarticPaddingPipeline
open QuarticCanonicalProfiles
open QuarticNumericCompileExact
open QuarticNumericStepScheduleExact
open QuarticNumericDirections
open QuarticNumericDirectionsCorrect
open QuarticNumericNativeCorrect
open QuarticNumericStepPositions
open QuarticNumericLocalForms
open QuarticNumericGlobalForms
open QuarticNumericClauseInput
open QuarticNumericSATCorrect
open QuarticChannelLayout
open QuarticPaddingPipeline
open QuarticSATWidth

def raw (φ : Formula) : List QuarticNumericSAT.RawGuardClause :=
  QuarticNumericSAT.clauses (VIGSATParser.fromFormula φ)

def rawFuel (φ : Formula) : Word := (padded (formulaWord φ)).2

attribute [local irreducible] QuarticSATWidth.side QuarticPaddingPipeline.padded
  RSGRecognition.formulaWord VIGSATParser.fromFormula

end RSGPaper.QuarticNumericMachineAgreement

end


