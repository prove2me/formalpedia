-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Klein.Initial.same_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:37:56.997284+00:00
-- url     : https://prove2.me/submissions/3ec9180d-42ad-4511-b606-9fbd2748e536

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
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
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002

section
-- module Solutions.OAIQ852BL.Beal_Klein_InitialRun
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Mat.instMonoid _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Kernel evaluation of the local checker in `Klein/InitialScan.lean`. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem same_q852_oai : fast = Config.check := by delta Add.add AndOp.and BEq.beq Bool.casesOn CommMonoid.toMonoid Decidable.casesOn Decidable.decide Div.div HAdd.hAdd HAnd.hAnd HDiv.hDiv HMod.hMod HMul.hMul HPow.hPow HShiftRight.hShiftRight HSub.hSub Mod.mod Monoid.toNPow Mul.mul NPow.npow NPow.ofPow NPow.toPow Nat.cast Nat.decEq Nat.decEq.match_1 Nat.instAndOp Nat.instCommMonoid Nat.instDiv Nat.instMod Nat.instMonoid Nat.instShiftRight Nat.testBit NatCast.natCast NatPow.pow Neg.neg Not OAI.NumberTheory.Beal.Klein.Form.M OAI.NumberTheory.Beal.Klein.Form.g3 OAI.NumberTheory.Beal.Klein.Form.h OAI.NumberTheory.Beal.Klein.Form.pair OAI.NumberTheory.Beal.Klein.Form.partials OAI.NumberTheory.Beal.Klein.Form.q OAI.NumberTheory.Beal.Klein.Form.xxxx OAI.NumberTheory.Beal.Klein.Form.xxxy OAI.NumberTheory.Beal.Klein.Form.xxxz OAI.NumberTheory.Beal.Klein.Form.xxyy OAI.NumberTheory.Beal.Klein.Form.xxyz OAI.NumberTheory.Beal.Klein.Form.xxzz OAI.NumberTheory.Beal.Klein.Form.xyyy OAI.NumberTheory.Beal.Klein.Form.xyyz OAI.NumberTheory.Beal.Klein.Form.xyzz OAI.NumberTheory.Beal.Klein.Form.xzzz OAI.NumberTheory.Beal.Klein.Form.yyyy OAI.NumberTheory.Beal.Klein.Form.yyyz OAI.NumberTheory.Beal.Klein.Form.yyzz OAI.NumberTheory.Beal.Klein.Form.yzzz OAI.NumberTheory.Beal.Klein.Form.zzzz OAI.NumberTheory.Beal.Klein.Initial.Config.check OAI.NumberTheory.Beal.Klein.Initial.Config.flags OAI.NumberTheory.Beal.Klein.Initial.Config.idx OAI.NumberTheory.Beal.Klein.Initial.Config.k OAI.NumberTheory.Beal.Klein.Initial.Config.left OAI.NumberTheory.Beal.Klein.Initial.Config.mask OAI.NumberTheory.Beal.Klein.Initial.Config.n OAI.NumberTheory.Beal.Klein.Initial.Config.p OAI.NumberTheory.Beal.Klein.Initial.Config.right OAI.NumberTheory.Beal.Klein.Initial.Config.scan OAI.NumberTheory.Beal.Klein.Initial.R.res OAI.NumberTheory.Beal.Klein.Initial.R.third OAI.NumberTheory.Beal.Klein.Initial.R.val OAI.NumberTheory.Beal.Klein.Initial.R.zeroMod OAI.NumberTheory.Beal.Klein.Initial.a0 OAI.NumberTheory.Beal.Klein.Initial.b0 OAI.NumberTheory.Beal.Klein.Initial.error OAI.NumberTheory.Beal.Klein.Initial.every OAI.NumberTheory.Beal.Klein.Initial.fast OAI.NumberTheory.Beal.Klein.Initial.ghat OAI.NumberTheory.Beal.Klein.Initial.instAddR OAI.NumberTheory.Beal.Klein.Initial.instMulR OAI.NumberTheory.Beal.Klein.Initial.instNatCastR OAI.NumberTheory.Beal.Klein.Initial.instNegR OAI.NumberTheory.Beal.Klein.Initial.instOneR OAI.NumberTheory.Beal.Klein.Initial.instPowRNat OAI.NumberTheory.Beal.Klein.Initial.instSubR OAI.NumberTheory.Beal.Klein.Initial.that OAI.NumberTheory.Beal.Klein.Initial.zeroVec OAI.NumberTheory.Beal.Klein.Mat.a OAI.NumberTheory.Beal.Klein.Mat.adj OAI.NumberTheory.Beal.Klein.Mat.b OAI.NumberTheory.Beal.Klein.Mat.c OAI.NumberTheory.Beal.Klein.Mat.det OAI.NumberTheory.Beal.Klein.Mat.dot OAI.NumberTheory.Beal.Klein.Mat.instAdd OAI.NumberTheory.Beal.Klein.Mat.map OAI.NumberTheory.Beal.Klein.Mat.mulVec OAI.NumberTheory.Beal.Klein.Mat.ofSymm OAI.NumberTheory.Beal.Klein.Mat.scale OAI.NumberTheory.Beal.Klein.Mat.transpose OAI.NumberTheory.Beal.Klein.Vec.cross OAI.NumberTheory.Beal.Klein.Vec.dot OAI.NumberTheory.Beal.Klein.Vec.instAdd OAI.NumberTheory.Beal.Klein.Vec.instSub OAI.NumberTheory.Beal.Klein.Vec.map OAI.NumberTheory.Beal.Klein.Vec.scale OAI.NumberTheory.Beal.Klein.Vec.x OAI.NumberTheory.Beal.Klein.Vec.y OAI.NumberTheory.Beal.Klein.Vec.z OfNat.ofNat One.one One.toOfNat1 Pow.pow ShiftRight.shiftRight Sub.sub bne inferInstance instAddNat instBEqOfDecidableEq instDecidableEqNat instHAdd instHAndOfAndOp instHDiv instHMod instHMul instHPow instHShiftRightOfShiftRight instHSub instMulNat instNatPowNat instOfNatAtLeastTwo instOfNatNat instPowNat instSubNat; (try dsimp only); try rfl

end OAI.NumberTheory.Beal.Klein.Initial
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Klein.Initial.same_q852_oai := @OAI.NumberTheory.Beal.Klein.Initial.same_q852_oai
