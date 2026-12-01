-- Prove2me | Definitions.hex_97.hex_46.Def_OAIQ534HG002
-- name    : OAIQ534HG002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T01:47:10.392678+00:00
-- url     : https://prove2.me/theorems/97463264-a3f9-5adf-b9c7-aac6a7d33a62
-- title:
--   Definitions bundle OAIQ534HG002 of the split of OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 99 declarations of OpenAI's Lean: 86 definitions and 13 theorems. The definitions and types are `OAI.HarmonicCounterexample.Certificate.block15`, `OAI.HarmonicCounterexample.Certificate.block16`, `OAI.HarmonicCounterexample.Certificate.block17`, `OAI.HarmonicCounterexample.Certificate.block18`, `OAI.HarmonicCounterexample.Certificate.block19`, `OAI.HarmonicCounterexample.Certificate.block2`, `OAI.HarmonicCounterexample.Certificate.block20`, `OAI.HarmonicCounterexample.Certificate.group49984`, `OAI.HarmonicCounterexample.Certificate.group49985`, `OAI.HarmonicCounterexample.Certificate.group49986`, `OAI.HarmonicCounterexample.Certificate.group49987`, `OAI.HarmonicCounterexample.Certificate.group49988`, `OAI.HarmonicCounterexample.Certificate.group49989`, `OAI.HarmonicCounterexample.Certificate.group49990`, `OAI.HarmonicCounterexample.Certificate.group49991`, `OAI.HarmonicCounterexample.Certificate.group49992`, `OAI.HarmonicCounterexample.Certificate.group49993`, `OAI.HarmonicCounterexample.Certificate.group50115`, `OAI.HarmonicCounterexample.Certificate.group50116`, `OAI.HarmonicCounterexample.Certificate.group50117`, `OAI.HarmonicCounterexample.Certificate.group50118`, `OAI.HarmonicCounterexample.Certificate.group50119`, `OAI.HarmonicCounterexample.Certificate.group50120`, `OAI.HarmonicCounterexample.Certificate.group50121`, `OAI.HarmonicCounterexample.Certificate.group50122`, `OAI.HarmonicCounterexample.Certificate.group50123`, `OAI.HarmonicCounterexample.Certificate.group50124`, `OAI.HarmonicCounterexample.Certificate.group50125`, `OAI.HarmonicCounterexample.Certificate.group50126`, `OAI.HarmonicCounterexample.Certificate.group50127`, `OAI.HarmonicCounterexample.Certificate.group50128`, `OAI.HarmonicCounterexample.Certificate.group50129`, `OAI.HarmonicCounterexample.Certificate.group50130`, `OAI.HarmonicCounterexample.Certificate.group50131`, `OAI.HarmonicCounterexample.Certificate.group50132`, `OAI.HarmonicCounterexample.Certificate.group50133`, `OAI.HarmonicCounterexample.Certificate.group50134`, `OAI.HarmonicCounterexample.Certificate.group50135`, `OAI.HarmonicCounterexample.Certificate.group50136`, `OAI.HarmonicCounterexample.Certificate.group50137` and 46 more.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: [`HarmonicGrowth_ComplexHarmonics`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/ComplexHarmonics.lean), [`HarmonicGrowth_Counting`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Counting.lean), [`HarmonicGrowth_SpectralSelection`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/SpectralSelection.lean).
--
--   **Imports.** It imports the bundle `OAIQ534HG000` of this split.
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

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_ComplexHarmonics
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

omit [Fintype σ] in
lemma conjugate_involutive (P : MvPolynomial σ ℂ) : conjugate (conjugate P) = P := by
  ext d
  simp [coeff_conjugate]

omit [Fintype σ] in
lemma conjugate_pderiv (P : MvPolynomial σ ℂ) (i : σ) :
    conjugate (pderiv i P) = pderiv i (conjugate P) := pderiv_map.symm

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

def mixedLaplacian : SplitPolynomial ι →ₗ[ℂ] SplitPolynomial ι :=
  ∑ i : ι,(pderiv (Sum.inl i)).toLinearMap.comp (pderiv (Sum.inr i)).toLinearMap

lemma mixedLaplacian_apply (P : SplitPolynomial ι) :
    mixedLaplacian P = ∑ i : ι,pderiv (Sum.inl i) (pderiv (Sum.inr i) P) := by
  simp [mixedLaplacian]

lemma conjugate_mixedLaplacian (P : SplitPolynomial ι) :
    conjugate (mixedLaplacian P) = mixedLaplacian (conjugate P) := by
  simp only [mixedLaplacian_apply,map_sum,conjugate_pderiv]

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
open MvPolynomial Finsupp Module
open scoped BigOperators
variable {σ : Type*} [Fintype σ]

variable {ι : Type*} [Fintype ι]

/-- The actual degree-l complex harmonic polynomial space in independent complex
coordinates. It is not postulated as an irreducible representation. -/
def harmonicSpace (ι : Type*) [Fintype ι] (l : ℕ) : Submodule ℂ (SplitPolynomial ι) :=
  homogeneousSubmodule (ι ⊕ ι) ℂ l ⊓ LinearMap.ker mixedLaplacian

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

def swapPolynomial : SplitPolynomial ι ≃ₐ[ℂ] SplitPolynomial ι :=
  renameEquiv ℂ (Equiv.sumComm ι ι)

omit [Fintype ι] in
lemma swapPolynomial_X (i : ι ⊕ ι) : swapPolynomial (X i) = X (Sum.swap i) := rename_X _ _


end HarmonicCounterexample.ComplexAngular

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Counting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators

namespace HarmonicCounterexample.Certificate

def group49984 : GroupCertificate where
  degree := 49984
  bound := 23185
  count := 11037494282011431051784238178747388436994169825068168270
  charge := 2314375822667633760506049745267168633549399681292748470022214656
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49985 : GroupCertificate where
  degree := 49985
  bound := 22839
  count := 10493778391983641990841054725026088588102455693245951072
  charge := 2306525299379965935105784357816935963014738726287989212755086432
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49986 : GroupCertificate where
  degree := 49986
  bound := 22513
  count := 9988502939728659520021125201916280972175318383039733762
  charge := 2296342800176767881526107355886111634509006221747960203783118560
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49987 : GroupCertificate where
  degree := 49987
  bound := 22204
  count := 9516730879122593436448376230756937797811483020997313280
  charge := 2283893858421900725490829254294265008042157660705331035189412608
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49988 : GroupCertificate where
  degree := 49988
  bound := 21909
  count := 9073549487238856287131135043259815933200493834747017400
  charge := 2269235173263643431626677077665848365260771726280643967259696960
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49989 : GroupCertificate where
  degree := 49989
  bound := 21627
  count := 8657094817644791133008488942713530979213744045206263296
  charge := 2252515180288924141414360302063024863386054259132059583131547136
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49990 : GroupCertificate where
  degree := 49990
  bound := 21356
  count := 8264015965385342159513035055729245603049575322094110424
  charge := 2233820603753307834666473662382527509316247267742742825145168064
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49991 : GroupCertificate where
  degree := 49991
  bound := 21096
  count := 7893893761405052970224282959991510016414674604001505280
  charge := 2213371871525289738702831863369312749807099376120342676945058560
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49992 : GroupCertificate where
  degree := 49992
  bound := 20845
  count := 7543440955479375411235518675335983776048842460933630300
  charge := 2191226521249228272925468041386988256770858125638763730145740480
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49993 : GroupCertificate where
  degree := 49993
  bound := 20602
  count := 7210880113658638427082298235606851955484680271619200000
  charge := 2167491529899857969943977393537288753172004996694454389097600000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50115 : GroupCertificate where
  degree := 50115
  bound := 6350
  count := 12971333940439389846142116289404367064906776372927168
  charge := 19901910096357286184547097856520269466367195244280344948397760
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50116 : GroupCertificate where
  degree := 50116
  bound := 6274
  count := 12031264582167396687619162323130556930763022051605580
  charge := 18581895543941998127074902465962930093521766677875207825227040
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50117 : GroupCertificate where
  degree := 50117
  bound := 6199
  count := 11159040671554464433481451644236134859926951402360000
  charge := 17347186055534377513767133778332665869050176055244922249658560
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50118 : GroupCertificate where
  degree := 50118
  bound := 6124
  count := 10339342649177070807541138260102896715539331207375000
  charge := 16177481220316866930304482803029665820274557807190978038200000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50119 : GroupCertificate where
  degree := 50119
  bound := 6049
  count := 9569704878408288195023590132540870890462312360079200
  charge := 15070397749563073142442745909005781084943866648364334591406560
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50120 : GroupCertificate where
  degree := 50120
  bound := 5974
  count := 8847740251505330661269540208517853327833270568622570
  charge := 14023588342355600411304635053937662892215786710168218568788640
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50121 : GroupCertificate where
  degree := 50121
  bound := 5900
  count := 8179888720990388600817821966937739554048905310544000
  charge := 13047591854461671904349893820640427999907094927623094080192640
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50122 : GroupCertificate where
  degree := 50122
  bound := 5826
  count := 7554051128520976306015007068228349909844120652238130
  charge := 12125837744754306892355142889051471825676859412257535219712160
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50123 : GroupCertificate where
  degree := 50123
  bound := 5752
  count := 6968154072211668015927539250215261703321040520250000
  charge := 11256183443933644057496416376285325794734468076136350922906000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50124 : GroupCertificate where
  degree := 50124
  bound := 5679
  count := 6427368624290990608705540347489817007168974713965800
  charge := 10447306812925600378722447334611651899665246888844242707960640
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50125 : GroupCertificate where
  degree := 50125
  bound := 5606
  count := 5921643932830747674069158672232801813875341987113632
  charge := 9685100388422152517135207423706945874555749245149271317452960
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50126 : GroupCertificate where
  degree := 50126
  bound := 5533
  count := 5449188820931182513814184454578194455096594193835696
  charge := 8967624037997441586033325477290743666126797076744891879219712
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50127 : GroupCertificate where
  degree := 50127
  bound := 5460
  count := 5008276004879710446554796943841895211434173937737664
  charge := 8292978141328767718739844265550067133952825472632932464844992
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50128 : GroupCertificate where
  degree := 50128
  bound := 5388
  count := 4602686647464277288772138534608138889180325310386300
  charge := 7667737409297622070927734196644218995345731401767390914021120
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50129 : GroupCertificate where
  degree := 50129
  bound := 5315
  count := 4219549331849288522253357215119312067419047988531680
  charge := 7072693968503810203561711814204890660369961922504162083008992
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50130 : GroupCertificate where
  degree := 50130
  bound := 5244
  count := 3872602746073297308611671880992423046884846080519200
  charge := 6529888136675800610969804836475541568644604774561661706931200
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50131 : GroupCertificate where
  degree := 50131
  bound := 5172
  count := 3545203689972528689775871853627745097684531199411200
  charge := 6013917331177460320272466406465902637919164070674835596008960
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50132 : GroupCertificate where
  degree := 50132
  bound := 5100
  count := 3241056501685922044029428770419667274037949145319504
  charge := 5531076838763354690170121661591540854148422483948799375565056
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50133 : GroupCertificate where
  degree := 50133
  bound := 5029
  count := 2962628084611538486636333753082574314566753409164800
  charge := 5085863056905481474556802025475078375086735873780282725291520
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50134 : GroupCertificate where
  degree := 50134
  bound := 4958
  count := 2704320946762043755761271416425701557431397826463840
  charge := 4669859236352191246547420028490580117686881315022069398564096
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50135 : GroupCertificate where
  degree := 50135
  bound := 4888
  count := 2468224500216413697710124159103564268592564489902592
  charge := 4286928759656781300231480242410519085189838395239587748841472
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50136 : GroupCertificate where
  degree := 50136
  bound := 4817
  count := 2246482481514200783681119390454325519413950280132202
  charge := 3924732214982632224179430009149811427528876201208677365972960
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50137 : GroupCertificate where
  degree := 50137
  bound := 4747
  count := 2044317657272352489516647763663997582174116735072000
  charge := 3592187569770143750848919358893815881259099494318526665619200
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50138 : GroupCertificate where
  degree := 50138
  bound := 4677
  count := 1857502768767714703191533884559634644539343092867410
  charge := 3282748412807500530729301129871985260767039075360113500280480
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50139 : GroupCertificate where
  degree := 50139
  bound := 4607
  count := 1685102896174359498363107915791752549410946709178368
  charge := 2995200892358801332673893087153665942758248386275692008744960
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50140 : GroupCertificate where
  degree := 50140
  bound := 4538
  count := 1528406387025427677693325138281804790138890622425152
  charge := 2732049281717286575547386983917794149894321839991433494760960
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50141 : GroupCertificate where
  degree := 50141
  bound := 4469
  count := 1384029967313645374582473895798239983099459513525280
  charge := 2487937398022472183406862063907463841868110361619916199408160
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50142 : GroupCertificate where
  degree := 50142
  bound := 4400
  count := 1251193745805867641134919137435630367067621677991288
  charge := 2261814210222904284052341956829424615013568215154449349821952
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50143 : GroupCertificate where
  degree := 50143
  bound := 4331
  count := 1129154096194241701154195372723643116472501558224000
  charge := 2052665338884101367820833086006625142087387378355454542275200
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50144 : GroupCertificate where
  degree := 50144
  bound := 4262
  count := 1017202687455582944903442787100239897929549715806762
  charge := 1859512877613483694787886737891521975504979767626254601889152
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50145 : GroupCertificate where
  degree := 50145
  bound := 4194
  count := 916089371746607380364051591135278780495574986486560
  charge := 1683897877324859193192454842303279836262868337399302106952480
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50146 : GroupCertificate where
  degree := 50146
  bound := 4126
  count := 823505475524067710334842510600394005671363196791560
  charge := 1522036282588804466911498538089792767054404869802670956348160
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50147 : GroupCertificate where
  degree := 50147
  bound := 4058
  count := 738868167448691071945123781593310075265003327687360
  charge := 1373094721230658913479647967794386960980133737724185713417408
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50148 : GroupCertificate where
  degree := 50148
  bound := 3990
  count := 661624252007115031422338207289316648586187254453160
  charge := 1236273112107281794177022758766879897616052446125727150559680
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50149 : GroupCertificate where
  degree := 50149
  bound := 3922
  count := 591249262873178795568243003799323674363557865551520
  charge := 1110804288993743341773268794412090851556184645316379803673760
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50150 : GroupCertificate where
  degree := 50150
  bound := 3855
  count := 528145042788644483790314648245880927039939278436352
  charge := 997571895185047306575085001210396719152874182126156323500800
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50151 : GroupCertificate where
  degree := 50151
  bound := 3788
  count := 470777264904992009091103997091714895435212167743552
  charge := 893974649274969240527297173261267033799050790722629009507136
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50152 : GroupCertificate where
  degree := 50152
  bound := 3721
  count := 418721017938516685422732199124200456510520758522020
  charge := 799370085101479366730772529521623226171907401362822438268480
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50153 : GroupCertificate where
  degree := 50153
  bound := 3654
  count := 371575093028111668441273328899744037007125185473600
  charge := 713144994265203066358452844425673151634291187621921004850240
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50154 : GroupCertificate where
  degree := 50154
  bound := 3588
  count := 329566355433312164199350127679241865741133431218850
  charge := 635832777034745589073694794002562251554618583124032871708512
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50155 : GroupCertificate where
  degree := 50155
  bound := 3521
  count := 291068236623556444268917829653175975015207455598400
  charge := 564537137163739637453735731704086512902929976048241269357120
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50156 : GroupCertificate where
  degree := 50156
  bound := 3455
  count := 256906702939673352349811755762195066130820120657984
  charge := 500877678004444953842474077114831623655345730934707573869056
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50157 : GroupCertificate where
  degree := 50157
  bound := 3389
  count := 226175426131234246205692334120052177341397428619520
  charge := 443256524285601168210249948771483015177202778780764573595904
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50158 : GroupCertificate where
  degree := 50158
  bound := 3323
  count := 198591782136126565051266493414668942457179853568000
  charge := 391218538882308076897059694117609723905042018641956416819200
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50159 : GroupCertificate where
  degree := 50159
  bound := 3258
  count := 174245297226011870102362372338142665117656599491840
  charge := 345007845324741437055581516216941826094941396215925582443776
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50160 : GroupCertificate where
  degree := 50160
  bound := 3192
  count := 152141201839315210592969754515341991054945459554216
  charge := 302798156874488732069582020941386738507608365314158238484256
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50161 : GroupCertificate where
  degree := 50161
  bound := 3127
  count := 132725862176224675898443122389453963760420835043616
  charge := 265498408925576602608244278897858091646310793849030402418976
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50162 : GroupCertificate where
  degree := 50162
  bound := 3062
  count := 115438392723085191988293799983867138165771026568450
  charge := 232087527395478873030402829723692563464469367400466639155200
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50163 : GroupCertificate where
  degree := 50163
  bound := 2998
  count := 100309010670285964417773648150250090123231405920000
  charge := 202674202726442777549101454937011630012285926273048945248000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50164 : GroupCertificate where
  degree := 50164
  bound := 2933
  count := 86687597966648430359116381224790093570822017264000
  charge := 176035859080255369829101084410474312171708148933190311062528
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50165 : GroupCertificate where
  degree := 50165
  bound := 2868
  count := 74658820685070186135797925707496502099641637426800
  charge := 152372355715172455163037972264838183578537118817332022377200
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50166 : GroupCertificate where
  degree := 50166
  bound := 2804
  count := 64221358367694386558312632218719448420383432485812
  charge := 131718727876526481036525348487670276608418841924049761486048
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50167 : GroupCertificate where
  degree := 50167
  bound := 2740
  count := 55042079870690279882540481306592618977634380450688
  charge := 113449156640854371499896184137892302494687025556233945995008
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50168 : GroupCertificate where
  degree := 50168
  bound := 2676
  count := 46995103713978722464162719888181551166050912686250
  charge := 97340342700725488989824249805021249098343920746078496090400
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50169 : GroupCertificate where
  degree := 50169
  bound := 2613
  count := 40067044529335892093972185317461540790880638504960
  charge := 83391905415204324087460282094111107789421108426955854352384
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50170 : GroupCertificate where
  degree := 50170
  bound := 2549
  count := 33932298327485250866699477306304713070870996529910
  charge := 70969976858729771375948716078567587057213931489678518916320
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50171 : GroupCertificate where
  degree := 50171
  bound := 2486
  count := 28687893984721122922531633904192359359813503021184
  charge := 60290312037276718943560930590891287936741617409148216194304
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50172 : GroupCertificate where
  degree := 50172
  bound := 2422
  count := 24078449322076831468393436874871605403714486275900
  charge := 50850264722479070717373134135990441034662370524344424471520
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50173 : GroupCertificate where
  degree := 50173
  bound := 2359
  count := 20168711129753051509339265646365730873115761386400
  charge := 42797809173594072854330667138814121878720812457087214700960
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50174 : GroupCertificate where
  degree := 50174
  bound := 2297
  count := 16859208860211183737148058868920622309736721086720
  charge := 35943663611167710545088410941272494120914965097029465538560
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50175 : GroupCertificate where
  degree := 50175
  bound := 2234
  count := 13978938811748062726093094073498191292476117043456
  charge := 29945354084707920030193566356187540362266324415940530475264
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50176 : GroupCertificate where
  degree := 50176
  bound := 2171
  count := 11526514873038261599926157878710490686214049546080
  charge := 24809559683235734824357834474924164327888090156803034803200
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50177 : GroupCertificate where
  degree := 50177
  bound := 2109
  count := 9478923048430203024152594162269286428301422544640
  charge := 20497889564411970113875432776097928769272939180391133038336
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50178 : GroupCertificate where
  degree := 50178
  bound := 2047
  count := 7748156265965226641827544663191794953956294771200
  charge := 16833463829241798765306741793036829820786225214215992524800
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50179 : GroupCertificate where
  degree := 50179
  bound := 1985
  count := 6292965678819942591446302164293186387202953154080
  charge := 13735716621312338825715119444925729551751972129768355023264
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def block2 : List GroupCertificate := [group49984, group49985, group49986, group49987, group49988, group49989, group49990, group49991, group49992, group49993]

def block15 : List GroupCertificate := [group50114, group50115, group50116, group50117, group50118, group50119, group50120, group50121, group50122, group50123]

def block16 : List GroupCertificate := [group50124, group50125, group50126, group50127, group50128, group50129, group50130, group50131, group50132, group50133]

def block17 : List GroupCertificate := [group50134, group50135, group50136, group50137, group50138, group50139, group50140, group50141, group50142, group50143]

def block18 : List GroupCertificate := [group50144, group50145, group50146, group50147, group50148, group50149, group50150, group50151, group50152, group50153]

def block19 : List GroupCertificate := [group50154, group50155, group50156, group50157, group50158, group50159, group50160, group50161, group50162, group50163]

def block20 : List GroupCertificate := [group50164, group50165, group50166, group50167, group50168, group50169, group50170, group50171, group50172, group50173]

def superblock3 : List GroupCertificate := block15 ++ block16 ++ block17 ++ block18 ++ block19

end HarmonicCounterexample.Certificate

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

lemma block2_degrees : (block2.map GroupCertificate.degree)=List.range' 49984 10 := by
  norm_num [block2,group49984,group49985,group49986,group49987,group49988,group49989,group49990,group49991,group49992,group49993,List.range']

lemma block15_degrees : (block15.map GroupCertificate.degree)=List.range' 50114 10 := by
  norm_num [block15,group50114,group50115,group50116,group50117,group50118,group50119,group50120,group50121,group50122,group50123,List.range']

lemma block16_degrees : (block16.map GroupCertificate.degree)=List.range' 50124 10 := by
  norm_num [block16,group50124,group50125,group50126,group50127,group50128,group50129,group50130,group50131,group50132,group50133,List.range']

lemma block17_degrees : (block17.map GroupCertificate.degree)=List.range' 50134 10 := by
  norm_num [block17,group50134,group50135,group50136,group50137,group50138,group50139,group50140,group50141,group50142,group50143,List.range']

lemma block18_degrees : (block18.map GroupCertificate.degree)=List.range' 50144 10 := by
  norm_num [block18,group50144,group50145,group50146,group50147,group50148,group50149,group50150,group50151,group50152,group50153,List.range']

lemma block19_degrees : (block19.map GroupCertificate.degree)=List.range' 50154 10 := by
  norm_num [block19,group50154,group50155,group50156,group50157,group50158,group50159,group50160,group50161,group50162,group50163,List.range']

lemma block20_degrees : (block20.map GroupCertificate.degree)=List.range' 50164 10 := by
  norm_num [block20,group50164,group50165,group50166,group50167,group50168,group50169,group50170,group50171,group50172,group50173,List.range']

lemma superblock3_degrees : (superblock3.map GroupCertificate.degree)=List.range' 50114 50 := by
  simp only [superblock3,List.map_append,block15_degrees,block16_degrees,block17_degrees,block18_degrees,block19_degrees]
  rw [show List.range' 50114 10 ++ List.range' 50124 10 = List.range' 50114 20 from List.range'_append_1]
  rw [show List.range' 50114 20 ++ List.range' 50134 10 = List.range' 50114 30 from List.range'_append_1]
  rw [show List.range' 50114 30 ++ List.range' 50144 10 = List.range' 50114 40 from List.range'_append_1]
  rw [show List.range' 50114 40 ++ List.range' 50154 10 = List.range' 50114 50 from List.range'_append_1]

end HarmonicCounterexample.Certificate

end

end OAI
end


