-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.GeneratorSyntax.effective_foldr_join_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:11.437669+00:00
-- url     : https://prove2.me/submissions/f06c498d-2fc4-4c82-b66e-53b6497ada97

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_de.hex_6f.Def_OAIQ684N002

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxFold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective list folds for parameterized P192 program generation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication

variable {X B S : Type} [Primcodable X] [Primcodable B] [Primcodable S]

/-- Right-fold a computably generated sequence, allowing the accumulator update
to depend on the family parameter and to perform an arbitrary total computation. -/
theorem computable_foldr {l : X → List B} {z : X → S} {f : X → B × S → S}
    (hl : Computable l) (hz : Computable z) (hf : Computable₂ f) :
    Computable fun x => (l x).foldr (fun b s => f x (b,s)) (z x) := by
  let step (x : X) (ns : ℕ × S) : S :=
    Option.casesOn ((l x)[(l x).length - (ns.1+1)]?) ns.2 (fun b => f x (b,ns.2))
  have len := Computable.list_length.comp hl
  have hs : Computable₂ step := by
    let j : X × ℕ × S → ℕ := fun v => (l v.1).length - (v.2.1+1)
    have hj : Computable j := Primrec.nat_sub.to_comp.comp (len.comp Computable.fst)
      (Computable.succ.comp (Computable.fst.comp Computable.snd))
    apply Computable.option_casesOn (Computable.list_getElem?.comp (hl.comp Computable.fst) hj)
      (Computable.snd.comp Computable.snd)
    exact hf.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have run := Computable.nat_rec len hz hs
  apply run.of_eq
  intro x
  have partialRun (n : ℕ) (h : n ≤ (l x).length) :
      Nat.rec (z x) (fun j acc => step x (j,acc)) n =
        ((l x).drop ((l x).length-n)).foldr (fun b s => f x (b,s)) (z x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hj : (l x).length - (n+1) < (l x).length := by omega
      have eq : (l x).length - (n+1) + 1 = (l x).length - n := by omega
      rw [List.drop_eq_getElem_cons hj, eq]
      simp [step, List.getElem?_eq_getElem hj, ih (by omega)]
  simpa only [Nat.sub_self, List.drop_zero] using partialRun (l x).length le_rfl

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxFoldJoin
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective concatenation of P192 programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication
variable {X B : Type} [Primcodable X] [Primcodable B]

variable {A : Type} [Fintype A] (letter : A ↪ ℕ)

set_option maxHeartbeats 800000 in
/-- Concatenation of a computably generated list of physical program fragments. -/
theorem effective_foldr_join_q684_oai {l : X → List B} {p : X → B → Prog A} {z : X → Prog A}
    (hl : Computable l) (hp : Effective letter (fun v : X × B => p v.1 v.2))
    (hz : Effective letter z) :
    Effective letter (fun x => (l x).foldr (fun b s => (p x b).join s) (z x)) := by
  change Computable (fun v : X × B => file letter (p v.1 v.2)) at hp
  change Computable (fun x => file letter (z x)) at hz
  have step : Computable₂ (fun (x : X) (v : B × File) => joinFile (file letter (p x v.1)) v.2) :=
    primrec_joinFile.to_comp.comp
      (hp.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  have run := computable_foldr (l := l) (z := fun x => file letter (z x))
    (f := fun x (v : B × File) => joinFile (file letter (p x v.1)) v.2) hl hz step
  unfold Effective
  apply run.of_eq
  intro x
  change (l x).foldr (fun b s => joinFile (file letter (p x b)) s) (file letter (z x)) =
    file letter ((l x).foldr (fun b s => (p x b).join s) (z x))
  induction l x with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, joinFile_file]

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.GeneratorSyntax.effective_foldr_join_q684_oai := @OAI.Computability.NearSquareRoot.GeneratorSyntax.effective_foldr_join_q684_oai
