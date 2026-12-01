-- Prove2me | Definitions.hex_27.hex_80.Def_OAIQ534HG004
-- name    : OAIQ534HG004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T01:46:21.120879+00:00
-- url     : https://prove2.me/theorems/2780b556-254a-5013-9ebb-1d2f617dc22f
-- title:
--   Definitions bundle OAIQ534HG004 of the split of OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 44 declarations of OpenAI's Lean: 32 definitions and 12 theorems. The definitions and types are `OAI.HarmonicCounterexample.Certificate.block8`, `OAI.HarmonicCounterexample.Certificate.block9`, `OAI.HarmonicCounterexample.Certificate.group50036`, `OAI.HarmonicCounterexample.Certificate.group50037`, `OAI.HarmonicCounterexample.Certificate.group50038`, `OAI.HarmonicCounterexample.Certificate.group50039`, `OAI.HarmonicCounterexample.Certificate.group50040`, `OAI.HarmonicCounterexample.Certificate.group50041`, `OAI.HarmonicCounterexample.Certificate.group50042`, `OAI.HarmonicCounterexample.Certificate.group50043`, `OAI.HarmonicCounterexample.Certificate.group50044`, `OAI.HarmonicCounterexample.Certificate.group50045`, `OAI.HarmonicCounterexample.Certificate.group50046`, `OAI.HarmonicCounterexample.Certificate.group50047`, `OAI.HarmonicCounterexample.Certificate.group50048`, `OAI.HarmonicCounterexample.Certificate.group50049`, `OAI.HarmonicCounterexample.Certificate.group50050`, `OAI.HarmonicCounterexample.Certificate.group50051`, `OAI.HarmonicCounterexample.Certificate.group50052`, `OAI.HarmonicCounterexample.Certificate.group50053`, `OAI.HarmonicCounterexample.Certificate.group50054`, `OAI.HarmonicCounterexample.Certificate.group50055`, `OAI.HarmonicCounterexample.Certificate.group50056`, `OAI.HarmonicCounterexample.Certificate.group50057`, `OAI.HarmonicCounterexample.Certificate.group50058`, `OAI.HarmonicCounterexample.Certificate.group50059`, `OAI.HarmonicCounterexample.Certificate.group50060`, `OAI.HarmonicCounterexample.Certificate.group50061`, `OAI.HarmonicCounterexample.Certificate.group50062`, `OAI.HarmonicCounterexample.Certificate.group50063`, `OAI.HarmonicCounterexample.Control.cartesianChange`, `OAI.HarmonicCounterexample.Control.inverseCartesianChange`.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: [`HarmonicGrowth_Angular`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Angular.lean), [`HarmonicGrowth_Counting`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Counting.lean), [`HarmonicGrowth_SpectralSelection`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/SpectralSelection.lean).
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
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Angular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Control
open MvPolynomial
open scoped BigOperators
variable {ι : Type*}

lemma ofReal_realCoefficients {P : MvPolynomial ι ℂ}
    (hP : ComplexAngular.conjugate P=P) :
    MvPolynomial.map Complex.ofRealHom (realCoefficients P)=P := by
  ext d
  rw [coeff_map,coeff_realCoefficients]
  have hh := congrArg (fun polynomial => polynomial.coeff d) hP
  rw [ComplexAngular.coeff_conjugate] at hh
  have hz : (P.coeff d).im=0 := by
    have hi := congrArg Complex.im hh
    change -(P.coeff d).im=(P.coeff d).im at hi
    linarith
  simp only [Complex.ofRealHom_eq_coe]
  exact Complex.ext (by simp) (by simp [hz])

end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.Control
open MvPolynomial Matrix
open HarmonicCounterexample.Berger.ComplexStructure HarmonicCounterexample.ComplexAngular
open scoped BigOperators

lemma linearChange_split_inl (s : ℕ) (i : Fin s) :
    linearChange (splitChange s) (X (Sum.inl i))=
      X (Sum.inl i)+Complex.I • X (Sum.inr i) := by
  simp [linearChange_X,splitChange,Fintype.sum_sum_type,Matrix.one_apply]

lemma linearChange_split_inr (s : ℕ) (i : Fin s) :
    linearChange (splitChange s) (X (Sum.inr i))=
      X (Sum.inl i)-Complex.I • X (Sum.inr i) := by
  simp [linearChange_X,splitChange,Fintype.sum_sum_type,Matrix.one_apply,sub_eq_add_neg]

lemma conjugate_split_X (s : ℕ) (i : Fin s ⊕ Fin s) :
    conjugate (linearChange (splitChange s) (X i))=
      linearChange (splitChange s) (X (Sum.swap i)) := by
  rcases i with i|i
  · rw [Sum.swap_inl,linearChange_split_inl,linearChange_split_inr]
    simp [conjugate,smul_eq_C_mul,sub_eq_add_neg]
  · rw [Sum.swap_inr,linearChange_split_inr,linearChange_split_inl]
    simp [conjugate,smul_eq_C_mul]

/-- The literal Cartesian coefficient substitution z=x+iy,w=x-iy, including
 the index identification with the ambient Euclidean R^16. -/
def cartesianChange : SplitPolynomial (Fin 8) →ₐ[ℂ] MvPolynomial (Fin 16) ℂ :=
  (rename (finSumFinEquiv : Fin 8 ⊕ Fin 8 ≃ Fin 16)).comp (linearChange (splitChange 8))

def inverseCartesianChange : MvPolynomial (Fin 16) ℂ →ₐ[ℂ] SplitPolynomial (Fin 8) :=
  (linearChange (unsplitChange 8)).comp
    (rename ((finSumFinEquiv : Fin 8 ⊕ Fin 8 ≃ Fin 16).symm))

lemma inverse_cartesianChange (P : SplitPolynomial (Fin 8)) :
    inverseCartesianChange (cartesianChange P)=P := by
  simp only [inverseCartesianChange,cartesianChange,AlgHom.comp_apply,rename_rename,
    Equiv.symm_comp_self,rename_id]
  change ((linearChange (unsplitChange 8)).comp (linearChange (splitChange 8))) P=P
  rw [linearChange_comp,split_unsplit,linearChange_one,AlgHom.id_apply]

lemma cartesianChange_inverse (P : MvPolynomial (Fin 16) ℂ) :
    cartesianChange (inverseCartesianChange P)=P := by
  have hc := congrArg (fun f : SplitPolynomial (Fin 8) →ₐ[ℂ] SplitPolynomial (Fin 8) =>
    f (rename ((finSumFinEquiv : Fin 8 ⊕ Fin 8 ≃ Fin 16).symm) P))
      (linearChange_comp (splitChange 8) (unsplitChange 8))
  rw [unsplit_split,linearChange_one] at hc
  change rename (finSumFinEquiv : Fin 8 ⊕ Fin 8 ≃ Fin 16)
    (linearChange (splitChange 8) (linearChange (unsplitChange 8)
      (rename ((finSumFinEquiv : Fin 8 ⊕ Fin 8 ≃ Fin 16).symm) P)))=P
  rw [show linearChange (splitChange 8) (linearChange (unsplitChange 8)
    (rename ((finSumFinEquiv : Fin 8 ⊕ Fin 8 ≃ Fin 16).symm) P))=
    rename ((finSumFinEquiv : Fin 8 ⊕ Fin 8 ≃ Fin 16).symm) P from hc]
  rw [rename_rename]
  simp

lemma cartesianChange_injective : Function.Injective cartesianChange :=
  Function.LeftInverse.injective inverse_cartesianChange

lemma cartesianChange_homogeneous {P : SplitPolynomial (Fin 8)} {l : ℕ}
    (hP : P.IsHomogeneous l) : (cartesianChange P).IsHomogeneous l :=
  (linearChange_homogeneous hP _).rename_isHomogeneous

lemma inverseCartesianChange_homogeneous {P : MvPolynomial (Fin 16) ℂ} {l : ℕ}
    (hP : P.IsHomogeneous l) : (inverseCartesianChange P).IsHomogeneous l :=
  linearChange_homogeneous hP.rename_isHomogeneous _

end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.Control
open MvPolynomial ComplexAngular

lemma conjugate_ofReal {ι : Type*} (P : MvPolynomial ι ℝ) :
    conjugate (MvPolynomial.map Complex.ofRealHom P)=MvPolynomial.map Complex.ofRealHom P := by
  ext d
  simp [coeff_conjugate,coeff_map]

end HarmonicCounterexample.Control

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

def group50036 : GroupCertificate where
  degree := 50036
  bound := 13696
  count := 1111745041206214363211964823684585805596309618333462380
  charge := 817253644254336970310322684252632644395899015263665321794393280
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50037 : GroupCertificate where
  degree := 50037
  bound := 13577
  count := 1062735222072018999350376836124756940455270533158006080
  charge := 791961004895077923613960626083104171324546702625161997233359168
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50038 : GroupCertificate where
  degree := 50038
  bound := 13459
  count := 1015698005706696380162737350572261297985590278930782900
  charge := 767173876907490839187973318593658047548763844034219120207264160
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50039 : GroupCertificate where
  degree := 50039
  bound := 13342
  count := 970568158032245708702719039289927637794048029030134720
  charge := 742899247750851185560541167115912098070449945541558287931413440
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50040 : GroupCertificate where
  degree := 50040
  bound := 13226
  count := 927281724366899062175832743109647472668186911327935228
  charge := 719142908996520012689099200992992694110785836486627772492134720
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50041 : GroupCertificate where
  degree := 50041
  bound := 13111
  count := 885776058861529424572193243717076949637810318718320128
  charge := 695909499788406838292631819604401181281197839395300001433861632
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50042 : GroupCertificate where
  degree := 50042
  bound := 12997
  count := 845989849641884284009722527356700178629940821730329250
  charge := 673202551670515515617453075708532836059467954373662321718202400
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50043 : GroupCertificate where
  degree := 50043
  bound := 12884
  count := 807863139850420667901784146533955067747313832829960000
  charge := 651024534521456396327816622391066160901183376412212666024600000
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50044 : GroupCertificate where
  degree := 50044
  bound := 12772
  count := 771337344781300248181672263578005394127519498874884900
  charge := 629376903348262123738779822200905286084794283615049459122794080
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50045 : GroupCertificate where
  degree := 50045
  bound := 12660
  count := 736044397874367811907600614110027405413112529350655824
  charge := 608070135224130046894549498232262057931853838665774543451456720
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50046 : GroupCertificate where
  degree := 50046
  bound := 12550
  count := 702560782800485783037918730312860308034611705721668460
  charge := 587486972609746972573851452676737267345698625599747692693236640
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50047 : GroupCertificate where
  degree := 50047
  bound := 12441
  count := 670510375117091887730710679710605608804577513929516544
  charge := 567432988473056808821087244777842371489879442197122320631492096
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50048 : GroupCertificate where
  degree := 50048
  bound := 12332
  count := 639560161055526204363212582813195768505994782762983940
  charge := 547725645990866416061923094341205975271895302978813269212341120
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50049 : GroupCertificate where
  degree := 50049
  bound := 12224
  count := 609957979775975919314935345902672667856590295208349200
  charge := 528548985674291013418416939000781384175690378313449304047865360
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50050 : GroupCertificate where
  degree := 50050
  bound := 12117
  count := 581652779330174402743949086267932454748678152496232258
  charge := 509899439175565832126977362581440511236007931981543707529979968
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50051 : GroupCertificate where
  degree := 50051
  bound := 12011
  count := 554594927346969119009155225443799219497789317399418240
  charge := 491772734285974349171346548214767578158310233649980881326382976
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50052 : GroupCertificate where
  degree := 50052
  bound := 11905
  count := 528493518992394298852600357419254238348261369902228940
  charge := 473996844485322642283068937644301671714441900970070489247875616
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50053 : GroupCertificate where
  degree := 50053
  bound := 11800
  count := 503561721734594629938234339744544642961190352825527840
  charge := 456740060668903036370864856560988249812185262782856351736694560
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50054 : GroupCertificate where
  degree := 50054
  bound := 11696
  count := 479753295137498904982890268118544479471817496638182040
  charge := 439996286890901543636286281816244888058202773760844147504188640
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50055 : GroupCertificate where
  degree := 50055
  bound := 11593
  count := 457023400258735575182985243547507912757239113167522880
  charge := 423758888636885230967506941666149026188356941579591374535682880
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50056 : GroupCertificate where
  degree := 50056
  bound := 11490
  count := 435119115233214514842042816226399930846438953266290998
  charge := 407867196275313014026350136485208784285570645632307937813831264
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50057 : GroupCertificate where
  degree := 50057
  bound := 11389
  count := 414424922874894699900497121881597082090736220686033920
  charge := 392624077686201510513016953276572750781373037537647454140867584
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50058 : GroupCertificate where
  degree := 50058
  bound := 11287
  count := 394294029024225520748647193985335276825139649127262950
  charge := 377571066070116136194083887484085292539159250721515236744361440
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50059 : GroupCertificate where
  degree := 50059
  bound := 11187
  count := 375291604204936492743358397025274645376713135603953120
  charge := 363150179671543945543934542107491068171817813147130456874391136
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50060 : GroupCertificate where
  degree := 50060
  bound := 11087
  count := 356996981497052616508467469180052408251502203298827032
  charge := 349062486895757438677623062893519419940045536469537587084280512
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50061 : GroupCertificate where
  degree := 50061
  bound := 10988
  count := 339566272729535225654062361989381022662671914801811552
  charge := 335445613965352146751749220657091771781816180039594637185072480
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50062 : GroupCertificate where
  degree := 50062
  bound := 10889
  count := 322795883311193340716649245229893415320798383614988000
  charge := 322156809294292755849270404795394003748124580492848186466011520
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def group50063 : GroupCertificate where
  degree := 50063
  bound := 10791
  count := 306829606252148540683695364167480503782091748132108000
  charge := 309326348457867578903262477219933501843699939618497021482792800
  degree_ge := by norm_num
  degree_le := by norm_num
  nonmiddle := by norm_num
  count_pos := by norm_num
  count_exact := by
    norm_num [countPrefix,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  charge_exact := by
    norm_num [chargePrefix,chargePrimitive,prefixCoefficient,Finset.sum_range_succ,binomRat,Nat.choose]
  strict_margin := by norm_num

def block8 : List GroupCertificate := [group50044, group50045, group50046, group50047, group50048, group50049, group50050, group50051, group50052, group50053]

def block9 : List GroupCertificate := [group50054, group50055, group50056, group50057, group50058, group50059, group50060, group50061, group50062, group50063]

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

lemma block8_degrees : (block8.map GroupCertificate.degree)=List.range' 50044 10 := by
  norm_num [block8,group50044,group50045,group50046,group50047,group50048,group50049,group50050,group50051,group50052,group50053,List.range']

lemma block9_degrees : (block9.map GroupCertificate.degree)=List.range' 50054 10 := by
  norm_num [block9,group50054,group50055,group50056,group50057,group50058,group50059,group50060,group50061,group50062,group50063,List.range']

end HarmonicCounterexample.Certificate

end

end OAI
end


