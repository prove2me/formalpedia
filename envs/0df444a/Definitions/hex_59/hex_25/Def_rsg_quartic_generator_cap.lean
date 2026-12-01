-- Prove2me | Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
-- name    : rsg_quartic_generator_cap
-- status  : Definition
-- author  : @sirawit
-- created : 2026-11-30T21:02:13.923978+00:00
-- url     : https://prove2.me/theorems/59254891-1d71-52eb-8af7-b391c42ee642
-- title:
--   Generator-capped fourth-root compiler
-- statement:
--   The shorter side-action list and the corresponding numeric and symbolic encoders for the fourth-root reduction. The joint reduction and restricted recognizer predicates record the bound on the supplied generator list.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and its proof

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Mathlib

set_option autoImplicit false
set_option maxRecDepth 8000

namespace RSGPaper.ColorRemovalGroup.SideAction
variable {t : ℕ}
def crossing (p : Pos t) : SideAction t := ⟨true,fun _ => p⟩
def preserving (s : Bool) (p : Pos t) : SideAction t :=
  ⟨false,fun r => if r = s then 0 else p⟩
end RSGPaper.ColorRemovalGroup.SideAction

namespace RSGPaper.QuarticGeneratorEmit

open QuarticGraphSteps QuarticGraphColors QuarticPalette QuarticProfileKernel QuarticRootAction
open QuarticProfileMatrix QuarticEffectiveSteps QuarticLabelAction ColorRemovalAction
open RSGRecognition EIGLinearSystem EIGSiteChecks

open ColorRemovalGroup (SideAction)
open ColorRemovalGroup.SideAction (crossing preserving)

def sideActionsWithCap (t : ℕ) : List (SideAction t) :=
  crossing 0 :: ((cubes t).map (preserving true) ++ (cubes t).map (preserving false))

end RSGPaper.QuarticGeneratorEmit

namespace RSGPaper.QuarticEffectiveExport

open RSGRecognition QuarticEffectiveGraph QuarticGraphReduction QuarticCanonicalProfiles
open QuarticGuardTable QuarticGraphSteps QuarticEffectiveSteps QuarticProfileMatrix
open QuarticGraphColors
open QuarticChannelLayout QuarticLabelAction ColorRemovalAction
open QuarticCompiledPalette (VertexAt)

variable {side : ℕ}


def generatorsWithCap (clauses : List (Clause side)) (fuel : Word) (width : fuel.length = TableWidth side) :
    List (Equiv.Perm (U side)) :=
  QuarticLiftGenerators.generators (baseGenerators clauses fuel width) (QuarticGeneratorEmit.sideActionsWithCap (labelDimension side))

def numberedGeneratorsWithCap (clauses : List (Clause side)) (fuel : Word) (width : fuel.length = TableWidth side) :
    List (Equiv.Perm (Fin (vertexCount side))) :=
  (generatorsWithCap clauses fuel width).map (QuarticVertexNumbers.vertexIndex (chart side)).permCongr

def emitWithCap (clauses : List (Clause side)) (labels fuel : Word) (width : fuel.length = TableWidth side) : Word :=
  chartInstanceWord (numbered clauses labels) (decAdj clauses labels) (numberedChart side) ++
    permsWord (numberedGeneratorsWithCap clauses fuel width)

end RSGPaper.QuarticEffectiveExport

namespace RSGPaper.SubexpTransfer

open RSGRecognition Turing SATNormalize TimeEnvelope
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped commutatorElement


def JointFourthRootReductionWithGeneratorCap : Prop :=
  ∃ (C : ℕ) (M : TM2ComputableAux Bool Bool) (build : Word → Word),
    ∀ φ : Formula,
      let T : ℝ := (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) *
        (((formulaWord φ).length : ℝ) + 1) ^ C
      RunsWithin id M build (formulaWord φ) T ∧
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
        (ch : BinaryChart (Fin n)) (gens : List (Equiv.Perm (Fin n))),
        build (formulaWord φ) = chartInstanceWord G adj ch ++ permsWord gens ∧ 2 ≤ n ∧ gens.length ≤ n ∧
        (n : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
        G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
        IsPGroup 2 (GraphAut G) ∧ Subgroup.upperCentralSeries (GraphAut G) 4 = ⊤ ∧
        HasSystem G .vertex ∧ HasSystem G .edge ∧
        (∀ g ∈ GraphAut G, InChart ch g) ∧ Subgroup.closure {g | g ∈ gens} = GraphAut G ∧
        (IsRSG G ↔ Satisfiable φ)

def FasterRecognitionWithGeneratorCap (ε : ℝ) : Prop :=
  ∃ (C : ℕ) (M : TM2ComputableAux Bool Bool) (dec : Word → Bool),
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
      (ch : BinaryChart (Fin n)) (gens : List (Equiv.Perm (Fin n))),
      2 ≤ n → gens.length ≤ n → G.Connected → IsVertexTransitive G → G.IsBipartite → NoNontrivialModule G →
      IsPGroup 2 (GraphAut G) → Subgroup.upperCentralSeries (GraphAut G) 4 = ⊤ →
      HasSystem G .vertex → HasSystem G .edge →
      (∀ g ∈ GraphAut G, InChart ch g) → Subgroup.closure {g | g ∈ gens} = GraphAut G →
        (dec (chartInstanceWord G adj ch ++ permsWord gens) = true ↔ IsRSG G) ∧
        RunsWithin Computability.encodeBool M dec (chartInstanceWord G adj ch ++ permsWord gens)
          ((2 : ℝ) ^ ((C : ℝ) * Real.logb 2 n ^ (4 - ε)) * ((n : ℝ) + 1) ^ C)

end RSGPaper.SubexpTransfer

namespace RSGPaper.QuarticSplitOutput

open RSGRecognition Turing
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic


def SplitFourthRootReduction : Prop :=
    ∃ (C : ℕ) (M₁ M₂ : Turing.TM2ComputableAux Bool Bool) (reduce supply : Word → Word),
      ∀ φ : Formula,
        let T : ℝ := (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) *
          (((formulaWord φ).length : ℝ) + 1) ^ C
        RunsWithin id M₁ reduce (formulaWord φ) T ∧
        RunsWithin id M₂ supply (formulaWord φ) T ∧
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
          (ch : BinaryChart (Fin n)) (gens : List (Equiv.Perm (Fin n))),
          reduce (formulaWord φ) = graphWord G adj ∧
          supply (formulaWord φ) = chartWord ch ++ permsWord gens ∧
          2 ≤ n ∧ gens.length ≤ n ∧
          (n : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
          G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧
          (IsRSG G ↔ Satisfiable φ) ∧ NoNontrivialModule G ∧ IsPGroup 2 (GraphAut G) ∧
          Subgroup.upperCentralSeries (GraphAut G) 4 = ⊤ ∧ HasSystem G .vertex ∧ HasSystem G .edge ∧
          (∀ g ∈ GraphAut G, InChart ch g) ∧ Subgroup.closure {g | g ∈ gens} = GraphAut G

end RSGPaper.QuarticSplitOutput

namespace RSGPaper.QuarticJointCompiler

open RSGRecognition QuarticPaddingPipeline QuarticPaddingMachine QuarticEffectiveExport
open QuarticSATWidth QuarticSATEncoding QuarticGraphReduction SubexpTransfer
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic


def CorrectWithCap (build : Accumulator → Word) : Prop :=
  ∀ φ : Formula, ∃ (labels table : Word) (width : table.length = TableWidth (side φ)),
    labels.length = 2^labelDimension (side φ) ∧
    build (padded (formulaWord φ)) = emitWithCap (clauses φ) labels table width

end RSGPaper.QuarticJointCompiler

namespace RSGPaper.QuarticNumericGenerators

open RSGRecognition EIGNumericRuntime
open QuarticNumericChart QuarticNumericKernel QuarticCompilerSizes
open OAI.MetricKMedian.Binary.Automatic


def sideActionsWithCap (x : Shape) : List Generator :=
  [(3,0,0,[])] ++
    ((sideCodes x).map (fun l => (2,l,0,[])) ++ (sideCodes x).map (fun r => (2,0,r,[])))

def emissionWithCap (x : Shape) (words : List Word) : List Generator :=
  directions x ++ kernel words ++ sideActionsWithCap x

end RSGPaper.QuarticNumericGenerators

namespace RSGPaper.QuarticNumericCompile

open RSGRecognition QuarticPaddingMachine QuarticCompilerSizes
open OAI.MetricKMedian.Binary.Automatic


def buildWithCap (x : Accumulator) : Word :=
  QuarticNumericEmit.encode (coloring x) (QuarticNumericGenerators.emissionWithCap (shape x) (kernel x))

end RSGPaper.QuarticNumericCompile

namespace RSGPaper.QuarticNumericCompileOutput

open RSGRecognition QuarticCanonicalProfiles QuarticGraphReduction
open QuarticNumericKernelCorrect

open QuarticEffectiveExport QuarticEffectiveGraph QuarticEffectiveSteps QuarticCompiledPalette
open QuarticGuardTable QuarticGraphColors QuarticVertexNumbers EIGSiteChecks
open QuarticGraphSteps (Bit)

variable {s : ℕ}


def numericGeneratorsWithCap (s : ℕ) (fuel table : Word) (ss : List QuarticNumericPalette.Step) : List QuarticNumericGenerators.Generator :=
  QuarticNumericGenerators.emissionWithCap (shape s fuel) (QuarticNumericKernel.generators (base s fuel,table,ss))

end RSGPaper.QuarticNumericCompileOutput


