-- Prove2me | Definitions.hex_d7.hex_b6.Def_OAIQ534HG000
-- name    : OAIQ534HG000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T01:43:55.930479+00:00
-- url     : https://prove2.me/theorems/d7b6f866-1b13-599f-bb33-2116562d8afe
-- title:
--   Definitions bundle OAIQ534HG000 of the split of OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 106 declarations of OpenAI's Lean: 91 definitions, 1 inductive type or structure and 14 theorems. The definitions and types are `OAI.HarmonicCounterexample.Angular.PolynomialSpace`, `OAI.HarmonicCounterexample.Angular.harmonicPolynomials`, `OAI.HarmonicCounterexample.Angular.polynomialLaplacian`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.splitChange`, `OAI.HarmonicCounterexample.Berger.ComplexStructure.unsplitChange`, `OAI.HarmonicCounterexample.Certificate.GroupCertificate`, `OAI.HarmonicCounterexample.Certificate.binomRat`, `OAI.HarmonicCounterexample.Certificate.block0`, `OAI.HarmonicCounterexample.Certificate.block1`, `OAI.HarmonicCounterexample.Certificate.block10`, `OAI.HarmonicCounterexample.Certificate.block11`, `OAI.HarmonicCounterexample.Certificate.block12`, `OAI.HarmonicCounterexample.Certificate.block13`, `OAI.HarmonicCounterexample.Certificate.block14`, `OAI.HarmonicCounterexample.Certificate.chargePrefix`, `OAI.HarmonicCounterexample.Certificate.chargePrimitive`, `OAI.HarmonicCounterexample.Certificate.countPrefix`, `OAI.HarmonicCounterexample.Certificate.group49964`, `OAI.HarmonicCounterexample.Certificate.group49965`, `OAI.HarmonicCounterexample.Certificate.group49966`, `OAI.HarmonicCounterexample.Certificate.group49967`, `OAI.HarmonicCounterexample.Certificate.group49968`, `OAI.HarmonicCounterexample.Certificate.group49969`, `OAI.HarmonicCounterexample.Certificate.group49970`, `OAI.HarmonicCounterexample.Certificate.group49971`, `OAI.HarmonicCounterexample.Certificate.group49972`, `OAI.HarmonicCounterexample.Certificate.group49973`, `OAI.HarmonicCounterexample.Certificate.group49974`, `OAI.HarmonicCounterexample.Certificate.group49975`, `OAI.HarmonicCounterexample.Certificate.group49976`, `OAI.HarmonicCounterexample.Certificate.group49977`, `OAI.HarmonicCounterexample.Certificate.group49978`, `OAI.HarmonicCounterexample.Certificate.group49979`, `OAI.HarmonicCounterexample.Certificate.group49980`, `OAI.HarmonicCounterexample.Certificate.group49981`, `OAI.HarmonicCounterexample.Certificate.group49982`, `OAI.HarmonicCounterexample.Certificate.group49983`, `OAI.HarmonicCounterexample.Certificate.group50064`, `OAI.HarmonicCounterexample.Certificate.group50065`, `OAI.HarmonicCounterexample.Certificate.group50066` and 52 more.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: [`HarmonicGrowth_Angular`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Angular.lean), [`HarmonicGrowth_ComplexHarmonics`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/ComplexHarmonics.lean), [`HarmonicGrowth_Counting`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Counting.lean), [`HarmonicGrowth_PolynomialControl`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/PolynomialControl.lean), [`HarmonicGrowth_SpectralSelection`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/SpectralSelection.lean).
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ534HG002`, `OAIQ534HG003` and `OAIQ534HG004`.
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

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PolynomialControl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix

namespace HarmonicCounterexample.Berger.ComplexStructure
open Matrix
variable {s : ℕ}

def splitChange (s : ℕ) : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ :=
  fromBlocks 1 (Complex.I • 1) 1 (-Complex.I • 1)

def unsplitChange (s : ℕ) : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ :=
  (1/2:ℂ) • fromBlocks 1 1 (-Complex.I • 1) (Complex.I • 1)

lemma split_unsplit (s : ℕ) : splitChange s*unsplitChange s = 1 := by
  simp only [splitChange,unsplitChange,mul_smul_comm,fromBlocks_multiply,
    mul_one,mul_smul_comm,smul_smul]
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    by_cases hab : a = b <;> norm_num [Matrix.ofNat_apply,Matrix.one_apply,hab, Sum.inl_ne_inr, Sum.inr_ne_inl]

lemma unsplit_split (s : ℕ) : unsplitChange s*splitChange s = 1 := by
  simp only [splitChange,unsplitChange,smul_mul_assoc,fromBlocks_multiply,
    mul_one,smul_mul_assoc,mul_smul_comm,smul_smul]
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    by_cases hab : a = b <;> norm_num [Matrix.ofNat_apply,Matrix.one_apply,hab, Sum.inl_ne_inr, Sum.inr_ne_inl]

end HarmonicCounterexample.Berger.ComplexStructure

open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial

end

open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial

end

end OAI
end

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

def conjugate : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ := MvPolynomial.map (starRingEnd ℂ)

omit [Fintype σ] in
lemma coeff_conjugate (P : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (conjugate P).coeff d = star (P.coeff d) := by exact coeff_map (starRingEnd ℂ) P d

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

abbrev SplitPolynomial (ι : Type*) := MvPolynomial (ι ⊕ ι) ℂ

end HarmonicCounterexample.ComplexAngular

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Angular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators InnerProductSpace

namespace HarmonicCounterexample.Angular
open MvPolynomial Matrix Berger
abbrev PolynomialSpace (n : ℕ) := MvPolynomial (Fin n) ℝ
variable {n : ℕ}
def polynomialLaplacian : PolynomialSpace n →ₗ[ℝ] PolynomialSpace n :=
  ∑ i : Fin n, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

def harmonicPolynomials (n l : ℕ) : Submodule ℝ (PolynomialSpace n) :=
  homogeneousSubmodule (Fin n) ℝ l ⊓ LinearMap.ker polynomialLaplacian


end HarmonicCounterexample.Angular

end

noncomputable section
open scoped BigOperators

namespace HarmonicCounterexample.Berger.ComplexStructure
open Matrix
lemma splitChange_gram (s : ℕ) :
    splitChange s*(splitChange s).transpose=fromBlocks 0 (2 : Matrix (Fin s) (Fin s) ℂ) 2 0 := by
  simp only [splitChange,fromBlocks_transpose,transpose_one,transpose_smul,fromBlocks_multiply,
    mul_one,mul_smul_comm,smul_smul]
  ext a b
  rcases a with a|a <;> rcases b with b|b <;>
    by_cases hab : a=b <;> simp [Matrix.fromBlocks,Matrix.ofNat_apply,hab] <;> norm_num
end HarmonicCounterexample.Berger.ComplexStructure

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

/-- The binomial polynomial, evaluated in exact rational arithmetic. -/
def binomRat (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => binomRat x k * (x-k)/(k+1)

lemma binomRat_eq_pochhammer (x : ℚ) (k : ℕ) :
    binomRat x k = (descPochhammer ℚ k).eval x / k.factorial := by
  induction k with
  | zero => simp [binomRat]
  | succ k ih =>
    rw [binomRat,ih,descPochhammer_succ_eval,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hn : (k.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hk : (k:ℚ)+1 ≠ 0 := by positivity
    field_simp

lemma binomRat_nat (n k : ℕ) : binomRat n k = (n.choose k : ℚ) := by
  rw [binomRat_eq_pochhammer,Nat.cast_choose_eq_descPochhammer_div]

/-- Coefficients in the exact degree-six reflected Vandermonde expansion. -/
def prefixCoefficient (l : ℚ) (j : ℕ) : ℚ :=
  (-1)^j * binomRat (l+6-j) (6-j) * ((6+j).choose 6 : ℚ)

/-- An exact antiderivative of the harmonic multiplicity kernel for s=8. -/
def countPrefix (l x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 7,prefixCoefficient l j * binomRat (x+7) (7+j)

end HarmonicCounterexample.Certificate

end

noncomputable section
open scoped BigOperators

namespace HarmonicCounterexample.Certificate
open scoped BigOperators

def chargePrimitive (l x : ℚ) (j : ℕ) : ℚ :=
  (l-2*j)^2*binomRat (x+7) (7+j)+
  4*(7+j)*(2*j+1-l)*binomRat (x+7) (8+j)+
  4*(7+j)*(8+j)*binomRat (x+7) (9+j)

def chargePrefix (l x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 7,prefixCoefficient l j * chargePrimitive l x j

end HarmonicCounterexample.Certificate

end

noncomputable section
open scoped BigOperators

namespace HarmonicCounterexample.Certificate

/-- Exact data for a paired, nonmiddle Hopf-charge prefix at n=16,k=50000. -/
structure GroupCertificate where
  degree : ℕ
  bound : ℕ
  count : ℕ
  charge : ℕ
  degree_ge : 49964 ≤ degree
  degree_le : degree ≤ 50212
  nonmiddle : 2*bound < degree
  count_pos : 0 < count
  count_exact : 2*((degree:ℚ)+7)/7*countPrefix degree bound = count
  charge_exact : 2*((degree:ℚ)+7)/7*chargePrefix degree bound = charge
  strict_margin : 100000*(101*(degree:ℤ)*(degree+14)*count-charge) <
    101*99853*50000*(50000+14)*count

def group49964 : GroupCertificate where
  degree := 49964
  bound := 24981
  count := 13888287758329271038915838338823697180410613333616596372
  charge := 2312165983380140931035386729675103957803496428742680763975688480
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49965 : GroupCertificate where
  degree := 49965
  bound := 24982
  count := 13892994571441177796092269017932123517191879506073955040
  charge := 2312906417010261280111152954626521801816156442573287832682996960
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49966 : GroupCertificate where
  degree := 49966
  bound := 24982
  count := 13896071770494687102086423519436702139721438062313388444
  charge := 2313647072928294772245763917054243932742792731473966998573586080
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49967 : GroupCertificate where
  degree := 49967
  bound := 24983
  count := 13900781033137730120680257287277794719058247863368144800
  charge := 2314387951196524998716244014384592243636890470899801010356452640
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49968 : GroupCertificate where
  degree := 49968
  bound := 24983
  count := 13903859833604078635254340785499194137790890762866238750
  charge := 2315129051877251755390406042599057150975703715257600836029636000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49969 : GroupCertificate where
  degree := 49969
  bound := 24984
  count := 13908571546954940924897249640562731427446734730870205200
  charge := 2315870375032791046618482541541335905983361795216708511741209360
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49970 : GroupCertificate where
  degree := 49970
  bound := 24984
  count := 13911651949603385779687013731247107832526279292080255786
  charge := 2316611920725475089125613838839608909994722714323571881376065920
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49971 : GroupCertificate where
  degree := 49971
  bound := 24985
  count := 13916366114839268469651737593009655027579467553789055360
  charge := 2317353689017652315905192963888357952472528736861512558429805440
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49972 : GroupCertificate where
  degree := 49972
  bound := 24985
  count := 13919448120439405510810718762483253831710889826770356368
  charge := 2318095679971687380113067603364908483104815200670934096108430720
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49973 : GroupCertificate where
  degree := 49973
  bound := 24986
  count := 13924164738738028057402378262036288033847018914235216000
  charge := 2318837893649961158962599269786761165552463541870880564304054400
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49974 : GroupCertificate where
  degree := 49974
  bound := 24986
  count := 13927248348059791981178899053942454367076011985753634992
  charge := 2319580330114870757620579854646666040580720424623129660263134080
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49975 : GroupCertificate where
  degree := 49975
  bound := 24987
  count := 13931967420599392375201017886926333305198819823171958656
  charge := 2320322989428829513104005737693285651185956707461575899113855360
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49976 : GroupCertificate where
  degree := 49976
  bound := 24987
  count := 13935052634413056863564026686550978016070299196716635560
  charge := 2321065871654266998177709623956191452612525873481139308715915136
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49977 : GroupCertificate where
  degree := 49977
  bound := 24988
  count := 13939774162372391837859287450088099995924698850925736960
  charge := 2321808976853629025252850280144840746536997784371034890832770048
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49978 : GroupCertificate where
  degree := 49978
  bound := 24988
  count := 13942860981448569694173052523898724229519580567325811800
  charge := 2322552305089377650286260342082089241871069630056112087761416320
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49979 : GroupCertificate where
  degree := 49979
  bound := 24989
  count := 13947584966006914931238809965921132769946289147318055040
  charge := 2323295856423991176680652364863707155292954349706226465246539392
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49980 : GroupCertificate where
  degree := 49980
  bound := 24852
  count := 13726417874021952219048244989951630522553470050712939068
  charge := 2324033957528860810981114387844380437265961015149140112583523104
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49981 : GroupCertificate where
  degree := 49981
  bound := 24379
  count := 12956126738828887229229916586729234192064729359350328832
  charge := 2324286705016456593329355464680958392754645463148788183073672704
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49982 : GroupCertificate where
  degree := 49982
  bound := 23949
  count := 12259393513443249037015121593470133446856583669949901800
  charge := 2323076097470201333071766337025461524387729857868761422119579520
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group49983 : GroupCertificate where
  degree := 49983
  bound := 23553
  count := 11622891934716433003258928765223038659014477864482668800
  charge := 2319853875403646389707372577004289739517107651008715656837438720
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50064 : GroupCertificate where
  degree := 50064
  bound := 10694
  count := 291632422067572867379311937368257067739918231036974650
  charge := 296944259930233326121905875522977205856274504768325367046163520
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50065 : GroupCertificate where
  degree := 50065
  bound := 10597
  count := 277022420919861035814591060135338227501011193104674400
  charge := 284876919267508870819063866612574796521536231924797596597292640
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50066 : GroupCertificate where
  degree := 50066
  bound := 10501
  count := 263126735855110314518368411084892393269158775018426278
  charge := 273243921448292400412005187424098258239224387571861162348112128
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50067 : GroupCertificate where
  degree := 50067
  bound := 10405
  count := 249776684652197537803712381670185237747179533139712512
  charge := 261917691144591222808041329057646418739510977685039018357985792
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50068 : GroupCertificate where
  degree := 50068
  bound := 10310
  count := 237089042372701614261953621979424718682777444743260800
  charge := 251010911965681681817895204068283148726811226024546247348819200
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50069 : GroupCertificate where
  degree := 50069
  bound := 10216
  count := 225033628566011309872863463879670550917459980942778592
  charge := 240512722873267241026757171937959539973642620857068052382068192
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50070 : GroupCertificate where
  degree := 50070
  bound := 10122
  count := 213460424715604106784786910897791159559765974244109400
  charge := 230304589914657450287346113106967773354675216315983571896164800
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50071 : GroupCertificate where
  degree := 50071
  bound := 10028
  count := 202356214022058887780251095343995513264152072164766912
  charge := 220384736382146594671075905668751822189447415171658450282696640
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50072 : GroupCertificate where
  degree := 50072
  bound := 9936
  count := 191930486777389206186388202524797819456024477875986962
  charge := 210954168467719477530675075053169410573051035973843459387854080
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50073 : GroupCertificate where
  degree := 50073
  bound := 9843
  count := 181822521794346962485862791191153141766378188831696000
  charge := 201697098836531877247190184188974723923482927137570456710710400
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50074 : GroupCertificate where
  degree := 50074
  bound := 9751
  count := 172238248025394465984729347443964193858392011025177070
  charge := 192811299870640509251133859979485981013265235844125063961150880
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50075 : GroupCertificate where
  degree := 50075
  bound := 9660
  count := 163152497658393310884444786813821288364628266127430400
  charge := 184285480510153262033667619698394490273708886205279630798305024
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50076 : GroupCertificate where
  degree := 50076
  bound := 9569
  count := 154447238346155086297103689184807471137937673168337360
  charge := 176018556508503319412986326233218989974519817690732150707648640
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50077 : GroupCertificate where
  degree := 50077
  bound := 9479
  count := 146201174247387517487539525629525159719187891569911520
  charge := 168094849896726641395847120525495061557614682929688342834030816
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50078 : GroupCertificate where
  degree := 50078
  bound := 9389
  count := 138305614824141268660244469288102460599657565738579800
  charge := 160418859600040001204450813320908677328891195894667116298869120
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50079 : GroupCertificate where
  degree := 50079
  bound := 9300
  count := 130832372286440522962800796257243631655082284174960960
  charge := 153069239923998995394413967240616300338588043175665918296330560
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50080 : GroupCertificate where
  degree := 50080
  bound := 9211
  count := 123681492132760318778203414238562952211475539832875776
  charge := 145955935307178471613856108966107211391781007110330757395488768
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50081 : GroupCertificate where
  degree := 50081
  bound := 9123
  count := 116918411728935091176487794216656936639351663335015200
  charge := 139152177574406421958327313353047869397720380020482241003111200
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50082 : GroupCertificate where
  degree := 50082
  bound := 9035
  count := 110451333681718406757724239512191274351257319640094740
  charge := 132573206067949234777445172610782968206834926052909667934182784
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50083 : GroupCertificate where
  degree := 50083
  bound := 8947
  count := 104270960816444593670933581871899633808078296205140800
  charge := 126215753171456003049765648438381131941141332244292916725198400
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50084 : GroupCertificate where
  degree := 50084
  bound := 8860
  count := 98433873568831319966309788844456382017474015468085120
  charge := 120145289555160554593468760394566649355959158748082550704425216
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50085 : GroupCertificate where
  degree := 50085
  bound := 8773
  count := 92859344263902518857459028462054144524053513258511680
  charge := 114284638144356347461599912308624669702686778171408586125977920
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50086 : GroupCertificate where
  degree := 50086
  bound := 8687
  count := 87598722093683220547072955175859801981424471334746112
  charge := 108694441706934791427605613853210489262805305432072738219454720
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50087 : GroupCertificate where
  degree := 50087
  bound := 8601
  count := 82578150153245880310687583775111700204618503427250304
  charge := 103302421838248222926393475154634662928679759983768234488075904
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50088 : GroupCertificate where
  degree := 50088
  bound := 8516
  count := 77844166371836506184196545289615734402530618703177750
  charge := 98164645453560975978835776606784131335036730291071695455034400
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50089 : GroupCertificate where
  degree := 50089
  bound := 8431
  count := 73329293635876350264328070160064511197547948561951872
  charge := 93213549490214482992114722754286154220291323953617122481605760
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50090 : GroupCertificate where
  degree := 50090
  bound := 8346
  count := 69026098134877252726868399407563030013449315995348280
  charge := 88445608152935418966489152393275313066188742140389496240398720
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50091 : GroupCertificate where
  degree := 50091
  bound := 8262
  count := 64974467435503003134578069615780731274481968790522048
  charge := 83910396973832816988476559352402866104971314633291518769183552
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50092 : GroupCertificate where
  degree := 50092
  bound := 8179
  count := 61160465114083468452411691396571833928190092686275360
  charge := 79598164567927419192256657486291485045313869202128142212295584
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50093 : GroupCertificate where
  degree := 50093
  bound := 8095
  count := 57485240178759993144055939346638742176669378556880000
  charge := 75401050558695364064146494801201623304935425228998942677712000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50094 : GroupCertificate where
  degree := 50094
  bound := 8012
  count := 54030055413817938354032877867807123060013973496337152
  charge := 71415866419505973686966958867096094650122243072941065507526272
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50095 : GroupCertificate where
  degree := 50095
  bound := 7930
  count := 50782400684957178430386973565594718129214686660953088
  charge := 67633314508871387842308962981911864245880107072525876570227712
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50096 : GroupCertificate where
  degree := 50096
  bound := 7847
  count := 47656780774415544488651511936784129219798477610002170
  charge := 63957261382566522497790105651543701264348962366624736094211680
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50097 : GroupCertificate where
  degree := 50097
  bound := 7765
  count := 44722843098449281788072018435330215866047592710731936
  charge := 60473138826330005449004602657618335179591304296536119589943456
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50098 : GroupCertificate where
  degree := 50098
  bound := 7684
  count := 41969403764177333204497429926028516662945036113054150
  charge := 57172146841159013797286475807772964758654277882424896631058560
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50099 : GroupCertificate where
  degree := 50099
  bound := 7603
  count := 39354335396970156105265525125760002948306000891859200
  charge := 54007390451527712661634632230739983791069807133705638344879360
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50100 : GroupCertificate where
  degree := 50100
  bound := 7522
  count := 36872411491753357589914550977196355122962382564272260
  charge := 50975491503756351837641683006327129612139397523287119969288160
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50101 : GroupCertificate where
  degree := 50101
  bound := 7441
  count := 34518525071735482499296223578799472548738569687144416
  charge := 48073061806679956016138268705586321313990322854936821851556320
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50102 : GroupCertificate where
  degree := 50102
  bound := 7361
  count := 32314562185375309722110772193993970759706914266613196
  charge := 45330345713647877246418023151196644966865116063744816640833312
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50103 : GroupCertificate where
  degree := 50103
  bound := 7282
  count := 30251405039483303608392533124607527216910119541838400
  charge := 42739498782003387129949449267162721535036166140704390044143040
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50104 : GroupCertificate where
  degree := 50104
  bound := 7202
  count := 28272168232923422420744514071692924792702851360094062
  charge := 40231459967542090059070799773198919772012400472204250679375392
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50105 : GroupCertificate where
  degree := 50105
  bound := 7123
  count := 26422103291063319667736810460268021050898368235564800
  charge := 37865970486117896055638491841808204986104545486226888680288000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50106 : GroupCertificate where
  degree := 50106
  bound := 7044
  count := 24671545675878893649208043473157425498663777237258890
  charge := 35607720025123254824166069821476450819088329975696077560493600
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50107 : GroupCertificate where
  degree := 50107
  bound := 6966
  count := 23036829010696376900408371666429820044981666162171008
  charge := 33480301746432349049051300522799593999246837435077197000989952
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50108 : GroupCertificate where
  degree := 50108
  bound := 6888
  count := 21491301431226973636330582728661904711749023074676600
  charge := 31451373030757477454501964123784012852427531588650765600657440
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50109 : GroupCertificate where
  degree := 50109
  bound := 6810
  count := 20031236282544039334659348937534285841579120025611520
  charge := 29517956470810945006599734096140035819753130007052616547302656
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50110 : GroupCertificate where
  degree := 50110
  bound := 6733
  count := 18670211078641396009961938534904785994216101741595976
  charge := 27700194581661520023395965386112809202887472070553320738823552
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50111 : GroupCertificate where
  degree := 50111
  bound := 6655
  count := 17369306881253253036007103442921961243083671472039936
  charge := 25947813273409290137747336532907073171734809149050513629726720
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50112 : GroupCertificate where
  degree := 50112
  bound := 6578
  count := 16158617937084258602929447007850537082073549183975110
  charge := 24303055515616186303464496759989491834349583488422747225100288
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50113 : GroupCertificate where
  degree := 50113
  bound := 6502
  count := 15032149102599425397868007239271172488947269304044960
  charge := 22759891860168635630901103944167097522079637824363644321394080
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50114 : GroupCertificate where
  degree := 50114
  bound := 6426
  count := 13970689343472631344254494390708145362199642080170024
  charge := 21293714551415003766044159217284346653530925926932561232502016
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def block0 : List GroupCertificate := [group49964, group49965, group49966, group49967, group49968, group49969, group49970, group49971, group49972, group49973]

def block1 : List GroupCertificate := [group49974, group49975, group49976, group49977, group49978, group49979, group49980, group49981, group49982, group49983]

def block10 : List GroupCertificate := [group50064, group50065, group50066, group50067, group50068, group50069, group50070, group50071, group50072, group50073]

def block11 : List GroupCertificate := [group50074, group50075, group50076, group50077, group50078, group50079, group50080, group50081, group50082, group50083]

def block12 : List GroupCertificate := [group50084, group50085, group50086, group50087, group50088, group50089, group50090, group50091, group50092, group50093]

def block13 : List GroupCertificate := [group50094, group50095, group50096, group50097, group50098, group50099, group50100, group50101, group50102, group50103]

def block14 : List GroupCertificate := [group50104, group50105, group50106, group50107, group50108, group50109, group50110, group50111, group50112, group50113]

def superblock2 : List GroupCertificate := block10 ++ block11 ++ block12 ++ block13 ++ block14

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

lemma block0_degrees : (block0.map GroupCertificate.degree)=List.range' 49964 10 := by
  norm_num [block0,group49964,group49965,group49966,group49967,group49968,group49969,group49970,group49971,group49972,group49973,List.range']

lemma block1_degrees : (block1.map GroupCertificate.degree)=List.range' 49974 10 := by
  norm_num [block1,group49974,group49975,group49976,group49977,group49978,group49979,group49980,group49981,group49982,group49983,List.range']

lemma block10_degrees : (block10.map GroupCertificate.degree)=List.range' 50064 10 := by
  norm_num [block10,group50064,group50065,group50066,group50067,group50068,group50069,group50070,group50071,group50072,group50073,List.range']

lemma block11_degrees : (block11.map GroupCertificate.degree)=List.range' 50074 10 := by
  norm_num [block11,group50074,group50075,group50076,group50077,group50078,group50079,group50080,group50081,group50082,group50083,List.range']

lemma block12_degrees : (block12.map GroupCertificate.degree)=List.range' 50084 10 := by
  norm_num [block12,group50084,group50085,group50086,group50087,group50088,group50089,group50090,group50091,group50092,group50093,List.range']

lemma block13_degrees : (block13.map GroupCertificate.degree)=List.range' 50094 10 := by
  norm_num [block13,group50094,group50095,group50096,group50097,group50098,group50099,group50100,group50101,group50102,group50103,List.range']

lemma block14_degrees : (block14.map GroupCertificate.degree)=List.range' 50104 10 := by
  norm_num [block14,group50104,group50105,group50106,group50107,group50108,group50109,group50110,group50111,group50112,group50113,List.range']

lemma superblock2_degrees : (superblock2.map GroupCertificate.degree)=List.range' 50064 50 := by
  simp only [superblock2,List.map_append,block10_degrees,block11_degrees,block12_degrees,block13_degrees,block14_degrees]
  rw [show List.range' 50064 10 ++ List.range' 50074 10 = List.range' 50064 20 from List.range'_append_1]
  rw [show List.range' 50064 20 ++ List.range' 50084 10 = List.range' 50064 30 from List.range'_append_1]
  rw [show List.range' 50064 30 ++ List.range' 50094 10 = List.range' 50064 40 from List.range'_append_1]
  rw [show List.range' 50064 40 ++ List.range' 50104 10 = List.range' 50064 50 from List.range'_append_1]

end HarmonicCounterexample.Certificate

end

end OAI
end


