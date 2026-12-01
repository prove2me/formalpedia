-- Prove2me | Definitions.hex_6b.hex_99.Def_OAIQ534HG003
-- name    : OAIQ534HG003
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T01:47:13.659408+00:00
-- url     : https://prove2.me/theorems/6b992efd-6cf8-5e24-91d1-79435f02d4a0
-- title:
--   Definitions bundle OAIQ534HG003 of the split of OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 98 declarations of OpenAI's Lean: 86 definitions and 12 theorems. The definitions and types are `OAI.HarmonicCounterexample.Certificate.block22`, `OAI.HarmonicCounterexample.Certificate.block23`, `OAI.HarmonicCounterexample.Certificate.block24`, `OAI.HarmonicCounterexample.Certificate.block3`, `OAI.HarmonicCounterexample.Certificate.block4`, `OAI.HarmonicCounterexample.Certificate.block5`, `OAI.HarmonicCounterexample.Certificate.block6`, `OAI.HarmonicCounterexample.Certificate.group49994`, `OAI.HarmonicCounterexample.Certificate.group49995`, `OAI.HarmonicCounterexample.Certificate.group49996`, `OAI.HarmonicCounterexample.Certificate.group49997`, `OAI.HarmonicCounterexample.Certificate.group49998`, `OAI.HarmonicCounterexample.Certificate.group49999`, `OAI.HarmonicCounterexample.Certificate.group50000`, `OAI.HarmonicCounterexample.Certificate.group50001`, `OAI.HarmonicCounterexample.Certificate.group50002`, `OAI.HarmonicCounterexample.Certificate.group50003`, `OAI.HarmonicCounterexample.Certificate.group50004`, `OAI.HarmonicCounterexample.Certificate.group50005`, `OAI.HarmonicCounterexample.Certificate.group50006`, `OAI.HarmonicCounterexample.Certificate.group50007`, `OAI.HarmonicCounterexample.Certificate.group50008`, `OAI.HarmonicCounterexample.Certificate.group50009`, `OAI.HarmonicCounterexample.Certificate.group50010`, `OAI.HarmonicCounterexample.Certificate.group50011`, `OAI.HarmonicCounterexample.Certificate.group50012`, `OAI.HarmonicCounterexample.Certificate.group50013`, `OAI.HarmonicCounterexample.Certificate.group50014`, `OAI.HarmonicCounterexample.Certificate.group50015`, `OAI.HarmonicCounterexample.Certificate.group50016`, `OAI.HarmonicCounterexample.Certificate.group50017`, `OAI.HarmonicCounterexample.Certificate.group50018`, `OAI.HarmonicCounterexample.Certificate.group50019`, `OAI.HarmonicCounterexample.Certificate.group50020`, `OAI.HarmonicCounterexample.Certificate.group50021`, `OAI.HarmonicCounterexample.Certificate.group50022`, `OAI.HarmonicCounterexample.Certificate.group50023`, `OAI.HarmonicCounterexample.Certificate.group50024`, `OAI.HarmonicCounterexample.Certificate.group50025`, `OAI.HarmonicCounterexample.Certificate.group50026` and 46 more.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: [`HarmonicGrowth_ComplexHarmonics`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/ComplexHarmonics.lean), [`HarmonicGrowth_Counting`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Counting.lean), [`HarmonicGrowth_LieSaturation`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/LieSaturation.lean), [`HarmonicGrowth_SpectralSelection`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/SpectralSelection.lean), [`HarmonicGrowth_StreamData`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/StreamData.lean).
--
--   **Imports.** It imports the bundles `OAIQ534HG000` and `OAIQ534HG001` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ534HG005`.
-- source:
--   OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 361; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-integer-degree-harmonic-dimension-comparison-September-25-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Geometry at commit 3344da5

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Definitions.hex_d7.hex_b6.Def_OAIQ534HG000
import Definitions.hex_89.hex_a4.Def_OAIQ534HG001

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_ComplexHarmonics
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp
variable {σ : Type*} [Fintype σ]

lemma fischer_conjugate_re (P : MvPolynomial σ ℂ) :
    (fischer P (conjugate P)).re =
      ∑ d ∈ P.support,(factorialWeight d).re*Complex.normSq (P.coeff d) := by
  rw [fischer_apply]
  simp only [Complex.re_sum,coeff_conjugate]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_right_comm,Complex.star_def,Complex.mul_conj]
  simp [Complex.mul_re,mul_comm]

lemma fischer_definite {P : MvPolynomial σ ℂ} (h : fischer P (conjugate P) = 0) : P = 0 := by
  have he := congrArg Complex.re h
  rw [fischer_conjugate_re,Complex.zero_re] at he
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun d (_ : d ∈ P.support) =>
    mul_nonneg (factorialWeight_re_pos d).le (Complex.normSq_nonneg _))).1 he
  ext d
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d ∈ P.support
  · exact Complex.normSq_eq_zero.1 ((mul_eq_zero.1 (hh d hd)).resolve_left
      (factorialWeight_re_pos d).ne')
  · exact MvPolynomial.notMem_support_iff.1 hd

end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

/-- The isotropic quadratic in independent z and bar-z variables. -/
def quadric (ι : Type*) [Fintype ι] : SplitPolynomial ι :=
  ∑ i : ι,X (Sum.inl i)*X (Sum.inr i)

end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
lemma pderiv_commute (P : SplitPolynomial ι) (i j : ι ⊕ ι) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P k hp =>
    simp only [pderiv_mul,map_add,hp]
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst i; subst j; rfl
    · subst i; simp [Ne.symm hj]
    · subst j; simp [Ne.symm hi]
    · simp [Ne.symm hi,Ne.symm hj]


end HarmonicCounterexample.ComplexAngular

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Counting
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators

namespace HarmonicCounterexample.Certificate

def group49994 : GroupCertificate where
  degree := 49994
  bound := 20367
  count := 6895821317222287701282881112875254366934776482671335548
  charge := 2142365977871585767963964263790873187822892941671010898067278272
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49995 : GroupCertificate where
  degree := 49995
  bound := 20138
  count := 6595219648307290265345193806765741986882488547670263392
  charge := 2115813029616002214087348976073231605706790175891448774207004768
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49996 : GroupCertificate where
  degree := 49996
  bound := 19917
  count := 6311323133150725350891417218982793769438501477489821208
  charge := 2088259922370988788818489100772347324205964844103809496636349120
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49997 : GroupCertificate where
  degree := 49997
  bound := 19701
  count := 6039883430989879431208600072494475164900054571277040480
  charge := 2059505645466042165109979082976522137873210256765960241078494560
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49998 : GroupCertificate where
  degree := 49998
  bound := 19490
  count := 5780624845272482152352393154128780684995181952980277960
  charge := 2029696620603233461622167074530773081520480976397322618699302080
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49999 : GroupCertificate where
  degree := 49999
  bound := 19285
  count := 5534443166240373848107238688827008139972354881880259520
  charge := 1999137407408279810863105865332837951123458735236943785669575872
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50000 : GroupCertificate where
  degree := 50000
  bound := 19085
  count := 5299777061337566084204493477759684847076614491969069180
  charge := 1967836127810546446323488048198233503016136752079526008075570304
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50001 : GroupCertificate where
  degree := 50001
  bound := 18889
  count := 5075162362899748448471426877671028081785711599536443712
  charge := 1935769852491330644567469812292688113657880395269885571092279616
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50002 : GroupCertificate where
  degree := 50002
  bound := 18698
  count := 4861453432347706873446861909994258318800489216516292500
  charge := 1903239709149432113519868764461725787688346137627001946676736000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50003 : GroupCertificate where
  degree := 50003
  bound := 18510
  count := 4656136949699734868512349769634687954974641077455852480
  charge := 1870022045846025895608678149875271401938256142807145931386893760
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50004 : GroupCertificate where
  degree := 50004
  bound := 18327
  count := 4461134212104155656211489083826659145491482343041023472
  charge := 1836595625002294858218189200525297532987555019925136446015924352
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50005 : GroupCertificate where
  degree := 50005
  bound := 18146
  count := 4272994699986525835309178525899952015175260261421869600
  charge := 1802512274871398551851649189636831679942173764650812531093413920
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50006 : GroupCertificate where
  degree := 50006
  bound := 17970
  count := 4094606721254812954090944152952026417526723501019640340
  charge := 1768450124540703461577457742497514376397417499327287153565004960
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50007 : GroupCertificate where
  degree := 50007
  bound := 17796
  count := 3922667756323273891904405585975039680535569461402907840
  charge := 1733921874214932328469373938546825238606528763318681258909330240
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50008 : GroupCertificate where
  degree := 50008
  bound := 17626
  count := 3758950642255463044542101075905297573571522914758060600
  charge := 1699420453252423455801906038917260311931583937027426990482680960
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50009 : GroupCertificate where
  degree := 50009
  bound := 17458
  count := 3601305601117003990240459751090230564713892818555219840
  charge := 1664621878546019737920775926157938389448706087666316480625127296
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50010 : GroupCertificate where
  degree := 50010
  bound := 17293
  count := 3450495525594143477671886737628393646073922256296622540
  charge := 1629813822716255327329163569883588502731107859869204589792808000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50011 : GroupCertificate where
  degree := 50011
  bound := 17131
  count := 3306302766649548751547248237926909578959985020945356480
  charge := 1595076401627172419052829807401397937050384146509627445371419584
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50012 : GroupCertificate where
  degree := 50012
  bound := 16971
  count := 3167651125531719203025405478324947179459339180045507040
  charge := 1560263806340702629961770002764564455490709290506337883664812480
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50013 : GroupCertificate where
  degree := 50013
  bound := 16814
  count := 3035228563164572052906088508536204433296188525400584000
  charge := 1525664044791612965829901235518133468518824033223112857054497600
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50014 : GroupCertificate where
  degree := 50014
  bound := 16659
  count := 2908005424403816697163858771907763987155699624215142560
  charge := 1491118490687369312869693564138913464022105676074516804886458368
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50015 : GroupCertificate where
  degree := 50015
  bound := 16507
  count := 2786624526421286381485504256482347202140112864227087360
  charge := 1456913201576209237592585194792201509642137622740028175632368640
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50016 : GroupCertificate where
  degree := 50016
  bound := 16356
  count := 2669333909241434059382171641893207610615532827528850394
  charge := 1422647266847887973797701023597750420539533762187529617345015680
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50017 : GroupCertificate where
  degree := 50017
  bound := 16208
  count := 2557546703971620182395527210622603588060679588575555600
  charge := 1388830723718630450607882297469084646004865355045106576053848080
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50018 : GroupCertificate where
  degree := 50018
  bound := 16061
  count := 2449598845152997314151115255303116905312409849921326000
  charge := 1355050034387311631694063012649947844944716763057238660845772800
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50019 : GroupCertificate where
  degree := 50019
  bound := 15916
  count := 2346113343834460393259133671029354525438795102666907712
  charge := 1321581223691465578166053631632049676479660891334308736278079552
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50020 : GroupCertificate where
  degree := 50020
  bound := 15774
  count := 2247631688549459277632792769219712657403647094729110080
  charge := 1288701213170404299705283703417602697307207690955620212731944960
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50021 : GroupCertificate where
  degree := 50021
  bound := 15633
  count := 2152617884262865653793281964110239775160068214618576416
  charge := 1255981496724236406305872517426251821447875278135777602145997856
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50022 : GroupCertificate where
  degree := 50022
  bound := 15493
  count := 2060989259470224817689962598739826377433825155563162000
  charge := 1223457705404736803957591263707732133212152354241921006459693600
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50023 : GroupCertificate where
  degree := 50023
  bound := 15356
  count := 1973920365957182086120002017454980748178649791748198400
  charge := 1191632901631733596849243073003253154749173321722653433219092480
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50024 : GroupCertificate where
  degree := 50024
  bound := 15220
  count := 1889996576191669720062668763003314435130877310942908050
  charge := 1160069062117601135299612274449066214104049915371571370814714080
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50025 : GroupCertificate where
  degree := 50025
  bound := 15085
  count := 1809136897733480813812564111783813717474039931080965760
  charge := 1128795715976543324723652471388365857156806925768675379379805824
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50026 : GroupCertificate where
  degree := 50026
  bound := 14952
  count := 1731835334508169528488934642227488986876694100621771882
  charge := 1098073522395353693449353757552033392447185584869378307061208192
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50027 : GroupCertificate where
  degree := 50027
  bound := 14821
  count := 1657959710933953469066052026799370954678642706061174240
  charge := 1067925811266175348754551980143477185060649409531316582067480160
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50028 : GroupCertificate where
  degree := 50028
  bound := 14691
  count := 1586839737318793518978436680640103403418864500172899600
  charge := 1038142602124730660318705118766300130062552711685567941324702560
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50029 : GroupCertificate where
  degree := 50029
  bound := 14562
  count := 1518398078386729208403402843446514838646427397263854784
  charge := 1008745880431323372351127825512929206181010475599233098348855488
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50030 : GroupCertificate where
  degree := 50030
  bound := 14435
  count := 1453066571387245545175811210001335341132040520469903896
  charge := 979983754366880864492926600819658961635977049678876284739308608
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50031 : GroupCertificate where
  degree := 50031
  bound := 14309
  count := 1390229484178339180827594761582867664178795478733494976
  charge := 951644060517883014986070053917131180223288630681573327988365248
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50032 : GroupCertificate where
  degree := 50032
  bound := 14184
  count := 1329812830585531491910774129833408408336891712938797580
  charge := 923743701595370945970154337544815160059800623448970838844305504
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50033 : GroupCertificate where
  degree := 50033
  bound := 14060
  count := 1271743557606424791653424323684492215970693073062971200
  charge := 896298111123451754811541370597300999137142214995481357116792640
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50034 : GroupCertificate where
  degree := 50034
  bound := 13938
  count := 1216397797584518500271755417230540361132821489013686370
  charge := 869541327186334713540054247158960431354139425129992279409046016
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50035 : GroupCertificate where
  degree := 50035
  bound := 13816
  count := 1162793942659601628704552534754191806621773356458441472
  charge := 843043569816843612554134668795231756203832364044200568032877312
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50180 : GroupCertificate where
  degree := 50180
  bound := 1923
  count := 5076377654351306620168510399295483625748026690660
  charge := 11131831145887458118356215055233420779579839101224865145600
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50181 : GroupCertificate where
  degree := 50181
  bound := 1861
  count := 4065376059346888409358049664020214852700229415616
  charge := 8956246543802921842721250860540027213505050367398802740928
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50182 : GroupCertificate where
  degree := 50182
  bound := 1800
  count := 3242811433065198481488862730691887604662037697704
  charge := 7176678459819452461312962775771363834641899670464854982976
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50183 : GroupCertificate where
  degree := 50183
  bound := 1738
  count := 2556017671975255126432980072226874807035673025600
  charge := 5682902231614334155037361374575025194967577330337568351040
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50184 : GroupCertificate where
  degree := 50184
  bound := 1677
  count := 2004988422747410055868526979476748887084683207364
  charge := 4478027409009562031369854875083013508059879180734277582144
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50185 : GroupCertificate where
  degree := 50185
  bound := 1616
  count := 1558300021751774565946227869521984005887264969952
  charge := 3496154261571269399080259497704338023105228982043278269152
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50186 : GroupCertificate where
  degree := 50186
  bound := 1555
  count := 1199151087139276547427200695833537997949099661006
  charge := 2702552548057441771470093375613206120428123672787262059360
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50187 : GroupCertificate where
  degree := 50187
  bound := 1494
  count := 912926772512954789339383063902315181792200976000
  charge := 2066774189563595386913993826217902469430698632023783449600
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50188 : GroupCertificate where
  degree := 50188
  bound := 1434
  count := 690268637476250138575159051361286356594725278400
  charge := 1569627185514120498193269656862430673267128575442237839360
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50189 : GroupCertificate where
  degree := 50189
  bound := 1373
  count := 513026471647505335107254747257241142799730544000
  charge := 1171837301066735880298942030714031023687503371415848457600
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50190 : GroupCertificate where
  degree := 50190
  bound := 1313
  count := 378050228134488060728769330516828967289180586312
  charge := 867342865964833659774406024322947732265294927552780412480
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50191 : GroupCertificate where
  degree := 50191
  bound := 1253
  count := 274561747099499920728991998987358853590222984512
  charge := 632690608503801231403997590247648512658785122099529447488
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50192 : GroupCertificate where
  degree := 50192
  bound := 1193
  count := 196242586926013270288882515885719296997011601700
  charge := 454204018276932582318425833776584122714836881250312562560
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50193 : GroupCertificate where
  degree := 50193
  bound := 1133
  count := 137814746467200664753365616438065508935448440000
  charge := 320373119355271356491316762224457203434598516926962552000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50194 : GroupCertificate where
  degree := 50194
  bound := 1073
  count := 94911249300197459196499206481265972569140979050
  charge := 221603728536161791988631916385651169416527162796878667040
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50195 : GroupCertificate where
  degree := 50195
  bound := 1014
  count := 64391489121701807541635039394544153949956860672
  charge := 150991296633107043871839078364793392999293876615318321408
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50196 : GroupCertificate where
  degree := 50196
  bound := 954
  count := 42362551756403899156783327896654524377382409952
  charge := 99769386600984957722276989380926699860210592310093241600
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50197 : GroupCertificate where
  degree := 50197
  bound := 895
  count := 27322591607518515781828830168231198094666101760
  charge := 64624031307766027613969275789537232917802000254292997120
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50198 : GroupCertificate where
  degree := 50198
  bound := 836
  count := 17097658672730769905712189051903594782112517500
  charge := 40612736913068715958243747256524478100941199106476506400
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50199 : GroupCertificate where
  degree := 50199
  bound := 777
  count := 10335071955754550154390749453705749709354262720
  charge := 24654096090763945890719542515959049766752240250182720960
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50200 : GroupCertificate where
  degree := 50200
  bound := 718
  count := 6001892743050573409986111412712687148421218180
  charge := 14378391058944875747943399356586687386871819228903860160
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50201 : GroupCertificate where
  degree := 50201
  bound := 659
  count := 3325760375102691827579493409244814023546626176
  charge := 8001216565651492472055425775405859277686888740649222272
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50202 : GroupCertificate where
  degree := 50202
  bound := 600
  count := 1743090255220200063392628143758132978668273302
  charge := 4211380628838118226025088030245850070920374786128020608
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50203 : GroupCertificate where
  degree := 50203
  bound := 542
  count := 865217824598902040451239599569664587821371520
  charge := 2099110909160029949894168725916392073478297889028132480
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50204 : GroupCertificate where
  degree := 50204
  bound := 484
  count := 396668180079108235495249086578347120232491380
  charge := 966360735153624998811873692853676013921975920991219424
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50205 : GroupCertificate where
  degree := 50205
  bound := 425
  count := 161972791564540871087213198155620799526742144
  charge := 396262823981980803194712635235910884749346375962448000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50206 : GroupCertificate where
  degree := 50206
  bound := 367
  count := 58960181977822758409849602781250989079828744
  charge := 144842292921162599525313847177945352892951352539537600
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50207 : GroupCertificate where
  degree := 50207
  bound := 309
  count := 18048574313810874319861508487226715272740480
  charge := 44521675476810265572642795094742461766017663200633984
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50208 : GroupCertificate where
  degree := 50208
  bound := 252
  count := 4445722888234317773442085061803547569068480
  charge := 11011062195841095545344948918630545404261570129111040
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50209 : GroupCertificate where
  degree := 50209
  bound := 194
  count := 740560442436115836435125497069796497380000
  charge := 1841759267728823529377222264170932044807994833892000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50210 : GroupCertificate where
  degree := 50210
  bound := 137
  count := 69174014933041460059221260492501084368212
  charge := 172729773055986560835277047526772903310035392072512
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50211 : GroupCertificate where
  degree := 50211
  bound := 79
  count := 1702462146261089601281739014542137005952
  charge := 4268553767773120973078702906830643417445336963456
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50212 : GroupCertificate where
  degree := 50212
  bound := 22
  count := 497550161938969261731793597047889800
  charge := 1252522989260532076137381177860838524078258880
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def block3 : List GroupCertificate := [group49994, group49995, group49996, group49997, group49998, group49999, group50000, group50001, group50002, group50003]

def block4 : List GroupCertificate := [group50004, group50005, group50006, group50007, group50008, group50009, group50010, group50011, group50012, group50013]

def block5 : List GroupCertificate := [group50014, group50015, group50016, group50017, group50018, group50019, group50020, group50021, group50022, group50023]

def block6 : List GroupCertificate := [group50024, group50025, group50026, group50027, group50028, group50029, group50030, group50031, group50032, group50033]

def block22 : List GroupCertificate := [group50184, group50185, group50186, group50187, group50188, group50189, group50190, group50191, group50192, group50193]

def block23 : List GroupCertificate := [group50194, group50195, group50196, group50197, group50198, group50199, group50200, group50201, group50202, group50203]

def block24 : List GroupCertificate := [group50204, group50205, group50206, group50207, group50208, group50209, group50210, group50211, group50212]

end HarmonicCounterexample.Certificate

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_LieSaturation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Module
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def subspaceFischer (S : Submodule ℂ (SplitPolynomial ι)) : S →ₗ[ℂ] Module.Dual ℂ S :=
  S.subtype.dualMap.comp (fischer.comp S.subtype)

omit [DecidableEq ι] in
lemma subspaceFischer_injective (S : Submodule ℂ (SplitPolynomial ι))
    (hc : ∀ P ∈ S,conjugate P ∈ S) : Function.Injective (subspaceFischer S) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro P hP
  apply Subtype.ext
  apply fischer_definite
  exact congrArg (fun f : Module.Dual ℂ S => f ⟨conjugate P,hc P P.property⟩) hP

omit [DecidableEq ι] in
lemma quadric_homogeneous : (quadric ι).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X ℂ (Sum.inl i)).mul (isHomogeneous_X ℂ (Sum.inr i))

def homogeneousQuadricMultiply (l : ℕ) : homogeneousSubmodule (ι ⊕ ι) ℂ l →ₗ[ℂ]
    homogeneousSubmodule (ι ⊕ ι) ℂ (l+2) where
  toFun P := ⟨quadric ι*P,by
    change (quadric ι*(P : SplitPolynomial ι)).IsHomogeneous (l+2)
    have h := quadric_homogeneous.mul P.property
    simpa only [Nat.add_comm 2] using h⟩
  map_add' P Q := Subtype.ext (mul_add _ _ _)
  map_smul' c P := Subtype.ext (mul_smul_comm _ _ _)

end HarmonicCounterexample.ComplexAngular

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_StreamData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Berger Angular Control ComplexAngular
open scoped InnerProductSpace

abbrev H (l:ℕ) := harmonicPolynomials 16 (l+2)

end HarmonicCounterexample.Construction

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_SpectralSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Certificate
open scoped BigOperators

lemma block3_degrees : (block3.map GroupCertificate.degree)=List.range' 49994 10 := by
  norm_num [block3,group49994,group49995,group49996,group49997,group49998,group49999,group50000,group50001,group50002,group50003,List.range']

lemma block4_degrees : (block4.map GroupCertificate.degree)=List.range' 50004 10 := by
  norm_num [block4,group50004,group50005,group50006,group50007,group50008,group50009,group50010,group50011,group50012,group50013,List.range']

lemma block5_degrees : (block5.map GroupCertificate.degree)=List.range' 50014 10 := by
  norm_num [block5,group50014,group50015,group50016,group50017,group50018,group50019,group50020,group50021,group50022,group50023,List.range']

lemma block6_degrees : (block6.map GroupCertificate.degree)=List.range' 50024 10 := by
  norm_num [block6,group50024,group50025,group50026,group50027,group50028,group50029,group50030,group50031,group50032,group50033,List.range']

lemma block22_degrees : (block22.map GroupCertificate.degree)=List.range' 50184 10 := by
  norm_num [block22,group50184,group50185,group50186,group50187,group50188,group50189,group50190,group50191,group50192,group50193,List.range']

lemma block23_degrees : (block23.map GroupCertificate.degree)=List.range' 50194 10 := by
  norm_num [block23,group50194,group50195,group50196,group50197,group50198,group50199,group50200,group50201,group50202,group50203,List.range']

lemma block24_degrees : (block24.map GroupCertificate.degree)=List.range' 50204 9 := by
  norm_num [block24,group50204,group50205,group50206,group50207,group50208,group50209,group50210,group50211,group50212,List.range']

end HarmonicCounterexample.Certificate

end

end OAI
end


