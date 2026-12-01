-- Prove2me | Definitions.hex_19.hex_df.Def_OAIQ534HG005
-- name    : OAIQ534HG005
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T01:50:32.792158+00:00
-- url     : https://prove2.me/theorems/19df711a-403a-5c53-b960-31f81da4d2db
-- title:
--   Definitions bundle OAIQ534HG005 of the split of OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 52 declarations of OpenAI's Lean: 15 definitions, 3 instances and 34 theorems. The definitions and types are `OAI.HarmonicCounterexample.Certificate.block21`, `OAI.HarmonicCounterexample.Certificate.block7`, `OAI.HarmonicCounterexample.Certificate.selectedGroup`, `OAI.HarmonicCounterexample.Certificate.selectedGroups`, `OAI.HarmonicCounterexample.Certificate.superblock0`, `OAI.HarmonicCounterexample.Certificate.superblock1`, `OAI.HarmonicCounterexample.Certificate.superblock4`, `OAI.HarmonicCounterexample.ComplexAngular.harmonicSpaceKernelEquiv`, `OAI.HarmonicCounterexample.ComplexAngular.homogeneousMixedLaplacian`, `OAI.HarmonicCounterexample.ComplexAngular.realConjugatePolynomial`, `OAI.HarmonicCounterexample.ComplexAngular.realHarmonicSpace`, `OAI.HarmonicCounterexample.ComplexAngular.spaceRealConjugation`, `OAI.HarmonicCounterexample.Construction.selectionCount`, `OAI.HarmonicCounterexample.Construction.selectionCountFormula`, `OAI.HarmonicCounterexample.Control.realCartesianHarmonic`.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: [`HarmonicGrowth_Angular`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Angular.lean), [`HarmonicGrowth_ComplexHarmonics`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/ComplexHarmonics.lean), [`HarmonicGrowth_Counting`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Counting.lean), [`HarmonicGrowth_LieSaturation`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/LieSaturation.lean), [`HarmonicGrowth_RealForms`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/RealForms.lean), [`HarmonicGrowth_SpectralSelection`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/SpectralSelection.lean).
--
--   **Imports.** It imports the bundles `OAIQ534HG002`, `OAIQ534HG003` and `OAIQ534HG004` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ534HG006`; the statement `OAI.HarmonicCounterexample.Construction.selectionCount_surplus`; the proof of `OAI.HarmonicCounterexample.Construction.selectionCount_surplus`.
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
import Definitions.hex_97.hex_46.Def_OAIQ534HG002
import Definitions.hex_6b.hex_99.Def_OAIQ534HG003
import Definitions.hex_27.hex_80.Def_OAIQ534HG004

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
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

lemma fischer_quadric (P Q : SplitPolynomial ι) :
    fischer (quadric ι*P) Q = fischer P (mixedLaplacian Q) := by
  simp only [quadric,Finset.sum_mul,map_sum,LinearMap.sum_apply,mixedLaplacian_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [show X (Sum.inl i)*X (Sum.inr i)*P = (P*X (Sum.inl i))*X (Sum.inr i) by ring,
    fischer_mul_X,fischer_mul_X]

lemma quadric_irreducible [Nontrivial ι] : Irreducible (quadric ι) := by
  classical
  let c : ι →₀ ℂ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  have hc (i : ι) : c i = 1 := by simp [c]
  have he : MvPolynomial.sumSMulXSMulY c = quadric ι := by
    unfold MvPolynomial.sumSMulXSMulY quadric
    rw [Finsupp.linearCombination_apply,Finsupp.sum_fintype]
    · simp only [hc,one_smul]
    · intro i; exact zero_smul _ _
  rw [← he]
  apply MvPolynomial.irreducible_sumSMulXSMulY
  · have hs : c.support = Finset.univ := by ext i; simp [Finsupp.mem_support_iff,hc]
    rw [hs]
    exact Finset.univ_nontrivial
  · intro r hr
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact isUnit_of_dvd_one (hc i ▸ hr i)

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

instance harmonicSpace_finite (l : ℕ) : FiniteDimensional ℂ (harmonicSpace ι l) := by
  have : FiniteDimensional ℂ (homogeneousSubmodule (ι ⊕ ι) ℂ l) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (ι ⊕ ι) ℂ l)
  exact Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)

lemma conjugate_mem_harmonicSpace {P : SplitPolynomial ι} {l : ℕ}
    (hP : P ∈ harmonicSpace ι l) : conjugate P ∈ harmonicSpace ι l := by
  refine ⟨hP.1.map _,?_⟩
  change mixedLaplacian (conjugate P) = 0
  rw [← conjugate_mixedLaplacian,hP.2,map_zero]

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
lemma swapPolynomial_involutive (P : SplitPolynomial ι) :
    swapPolynomial (swapPolynomial P) = P := by
  exact (swapPolynomial (ι := ι)).apply_symm_apply P

omit [Fintype ι] in
lemma swapPolynomial_pderiv (P : SplitPolynomial ι) (i : ι ⊕ ι) :
    swapPolynomial (pderiv i P) = pderiv (Sum.swap i) (swapPolynomial P) :=
  (pderiv_rename (Equiv.sumComm ι ι).injective i P).symm

lemma swapPolynomial_mixedLaplacian (P : SplitPolynomial ι) :
    swapPolynomial (mixedLaplacian P) = mixedLaplacian (swapPolynomial P) := by
  simp only [mixedLaplacian_apply,map_sum,swapPolynomial_pderiv,Sum.swap_inl,Sum.swap_inr]
  apply Finset.sum_congr rfl
  intro i _
  exact pderiv_commute _ _ _

lemma swapPolynomial_mem_harmonicSpace {P : SplitPolynomial ι} {l : ℕ}
    (hP : P ∈ harmonicSpace ι l) : swapPolynomial P ∈ harmonicSpace ι l := by
  refine ⟨hP.1.rename_isHomogeneous, ?_⟩
  change mixedLaplacian (swapPolynomial P) = 0
  rw [← swapPolynomial_mixedLaplacian,hP.2,map_zero]


end HarmonicCounterexample.ComplexAngular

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

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial HarmonicCounterexample.Control
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
lemma conjugate_swapPolynomial (P : SplitPolynomial ι) :
    conjugate (swapPolynomial P) = swapPolynomial (conjugate P) :=
  MvPolynomial.map_rename _ _ _

/-- Conjugation in split coordinates of a real Cartesian polynomial: it also
interchanges z and bar-z, rather than merely conjugating their coefficients. -/
def realConjugatePolynomial : SplitPolynomial ι ≃ₗ⋆[ℂ] SplitPolynomial ι where
  toFun P := conjugate (swapPolynomial P)
  invFun P := conjugate (swapPolynomial P)
  left_inv P := by dsimp only; rw [conjugate_swapPolynomial,conjugate_involutive,swapPolynomial_involutive]
  right_inv P := by dsimp only; rw [conjugate_swapPolynomial,conjugate_involutive,swapPolynomial_involutive]
  map_add' P Q := by simp only [map_add]
  map_smul' c P := by
    change conjugate (swapPolynomial (c • P)) = _
    rw [map_smul]
    simp only [conjugate,smul_eq_C_mul,map_mul,map_C,starRingEnd_apply]

omit [Fintype ι] in
lemma realConjugatePolynomial_X (i : ι ⊕ ι) :
    realConjugatePolynomial (X i : SplitPolynomial ι) = X (Sum.swap i) := by
  change conjugate (swapPolynomial (X i)) = _
  rw [swapPolynomial_X]
  exact map_X _ _

omit [Fintype ι] in
lemma realConjugatePolynomial_mul (P Q : SplitPolynomial ι) :
    realConjugatePolynomial (P*Q) = realConjugatePolynomial P*realConjugatePolynomial Q := by
  change conjugate (swapPolynomial (P*Q)) = _
  simp only [map_mul]
  rfl

lemma realConjugatePolynomial_mem_harmonicSpace {P : SplitPolynomial ι} {l : ℕ}
    (hP : P ∈ harmonicSpace ι l) : realConjugatePolynomial P ∈ harmonicSpace ι l :=
  conjugate_mem_harmonicSpace (swapPolynomial_mem_harmonicSpace hP)

def spaceRealConjugation (l : ℕ) : harmonicSpace ι l ≃ₗ⋆[ℂ] harmonicSpace ι l where
  toFun P := ⟨realConjugatePolynomial P,realConjugatePolynomial_mem_harmonicSpace P.property⟩
  invFun P := ⟨realConjugatePolynomial P,realConjugatePolynomial_mem_harmonicSpace P.property⟩
  left_inv P := Subtype.ext (realConjugatePolynomial.apply_symm_apply (P : SplitPolynomial ι))
  right_inv P := Subtype.ext (realConjugatePolynomial.apply_symm_apply (P : SplitPolynomial ι))
  map_add' P Q := Subtype.ext (map_add realConjugatePolynomial (P : SplitPolynomial ι) (Q : SplitPolynomial ι))
  map_smul' c P := Subtype.ext (map_smulₛₗ realConjugatePolynomial c (P : SplitPolynomial ι))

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
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Module
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma subspaceFischer_surjective (S : Submodule ℂ (SplitPolynomial ι)) [FiniteDimensional ℂ S]
    (hc : ∀ P ∈ S,conjugate P ∈ S) : Function.Surjective (subspaceFischer S) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := S)).symm).1 (subspaceFischer_injective S hc)

omit [DecidableEq ι] in
lemma homogeneousQuadricMultiply_injective [Nontrivial ι] (l : ℕ) :
    Function.Injective (homogeneousQuadricMultiply (ι:=ι) l) := by
  intro P Q h
  exact Subtype.ext (mul_left_cancel₀ quadric_irreducible.ne_zero (congrArg Subtype.val h))

def homogeneousMixedLaplacian (l : ℕ) : homogeneousSubmodule (ι ⊕ ι) ℂ (l+2) →ₗ[ℂ]
    homogeneousSubmodule (ι ⊕ ι) ℂ l where
  toFun P := ⟨mixedLaplacian P,by
    rw [mixedLaplacian_apply]
    apply IsHomogeneous.sum
    intro i _
    have h := (P.property.pderiv (i:=Sum.inr i)).pderiv (i:=Sum.inl i)
    simpa only [show l+2-1-1=l from by omega] using h⟩
  map_add' P Q := Subtype.ext (map_add mixedLaplacian (P : SplitPolynomial ι) (Q : SplitPolynomial ι))
  map_smul' c P := Subtype.ext (map_smul mixedLaplacian c (P : SplitPolynomial ι))

omit [DecidableEq ι] in
lemma homogeneousMixedLaplacian_surjective [Nontrivial ι] (l : ℕ) :
    Function.Surjective (homogeneousMixedLaplacian (ι:=ι) l) := by
  intro Q
  obtain ⟨φ,hφ⟩ := LinearMap.dualMap_surjective_of_injective (homogeneousQuadricMultiply_injective l)
    (subspaceFischer (homogeneousSubmodule (ι ⊕ ι) ℂ l) Q)
  obtain ⟨P,hP⟩ := subspaceFischer_surjective (homogeneousSubmodule (ι ⊕ ι) ℂ (l+2))
    (fun _ h => h.map _) φ
  refine ⟨P,subspaceFischer_injective (homogeneousSubmodule (ι ⊕ ι) ℂ l)
    (fun _ h => h.map _) ?_⟩
  ext R
  have h := congrArg (fun f : Module.Dual ℂ (homogeneousSubmodule (ι ⊕ ι) ℂ l) => f R) hφ
  rw [← hP] at h
  change fischer (P : SplitPolynomial ι) (quadric ι*R) = fischer (Q : SplitPolynomial ι) R at h
  change fischer (mixedLaplacian (P : SplitPolynomial ι)) R = _
  rw [fischer_symm,← fischer_quadric,fischer_symm]
  exact h

def harmonicSpaceKernelEquiv (l : ℕ) : LinearMap.ker (homogeneousMixedLaplacian (ι:=ι) l) ≃ₗ[ℂ]
    harmonicSpace ι (l+2) where
  toFun P := ⟨P.val.val,P.val.property,congrArg Subtype.val P.property⟩
  invFun P := ⟨⟨P.val,P.property.1⟩,Subtype.ext P.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq ι] in
lemma harmonicSpace_finrank_add [Nontrivial ι] (l : ℕ) :
    finrank ℂ (harmonicSpace ι (l+2)) + (2*Fintype.card ι+l-1).choose l =
      (2*Fintype.card ι+l+1).choose (l+2) := by
  have h := LinearMap.finrank_range_add_finrank_ker (homogeneousMixedLaplacian (ι:=ι) l)
  rw [LinearMap.range_eq_top.2 (homogeneousMixedLaplacian_surjective l),
    finrank_top,(harmonicSpaceKernelEquiv l).finrank_eq,complexHomogeneous_finrank] at h
  rw [complexHomogeneous_finrank] at h
  simp only [Fintype.card_sum,← two_mul] at h
  rw [show 2*Fintype.card ι+(l+2)-1 = 2*Fintype.card ι+l+1 from by omega] at h
  simpa only [Nat.add_comm] using h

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
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.ComplexAngular
open Module

lemma harmonicSpace_finrank_sixteen (l : ℕ) :
    finrank ℂ (harmonicSpace (Fin 8) (l+2)) = (l+16).choose 14+(l+15).choose 14 := by
  have h := harmonicSpace_finrank_add (ι:=Fin 8) l
  norm_num only [Fintype.card_fin] at h
  have h1 : (2*8+l-1).choose l=(l+15).choose 15 := by
    rw [show 2*8+l-1=l+15 from by omega,Nat.choose_symm_add]
  have h2 : (2*8+l+1).choose (l+2)=(l+17).choose 15 := by
    rw [show 2*8+l+1=(l+2)+15 from by omega,Nat.choose_symm_add]
  rw [h1,h2] at h
  have h3 := Nat.choose_succ_succ (l+16) 14
  have h4 := Nat.choose_succ_succ (l+15) 14
  norm_num only [Nat.succ_eq_add_one,Nat.add_assoc] at h3 h4
  omega

end HarmonicCounterexample.ComplexAngular

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_RealForms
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
open scoped BigOperators ComplexStarModule
open Module

namespace HarmonicCounterexample.ComplexAngular
open Module
open HarmonicCounterexample.RealForm

/-- The real structure is Cartesian conjugation, i.e. coefficient conjugation
combined with interchange of z and w in split complex coordinates. -/
noncomputable instance harmonicSpaceStar (l : ℕ) : StarAddMonoid (harmonicSpace (Fin 8) l) where
  star := spaceRealConjugation l
  star_involutive x := (spaceRealConjugation l).apply_symm_apply x
  star_add := (spaceRealConjugation l).map_add

instance harmonicSpaceStarModule (l : ℕ) : StarModule ℂ (harmonicSpace (Fin 8) l) where
  star_smul := (spaceRealConjugation l).map_smulₛₗ

abbrev realHarmonicSpace (l : ℕ) := selfAdjoint (harmonicSpace (Fin 8) l)

lemma realHarmonicSpace_finrank (l : ℕ) :
    Module.finrank ℝ (realHarmonicSpace l)=Module.finrank ℂ (harmonicSpace (Fin 8) l) :=
  real_form_finrank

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
open scoped BigOperators

namespace HarmonicCounterexample.Control
open MvPolynomial Matrix HarmonicCounterexample.Berger.ComplexStructure
open HarmonicCounterexample.ComplexAngular

lemma ordinaryLaplacian_split (s : ℕ) (P : SplitPolynomial (Fin s)) :
    ordinaryLaplacian (linearChange (splitChange s) P)=
      (4:ℂ) • linearChange (splitChange s) (mixedLaplacian P) := by
  rw [ordinaryLaplacian_linearChange,splitChange_gram]
  rw [← map_smul]
  congr 1
  simp only [Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,zero_smul,Finset.sum_const_zero,
    zero_add,add_zero,Matrix.ofNat_apply]
  rw [mixedLaplacian_apply,Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  norm_num
  rw [pderiv_commutes P (Sum.inl i) (Sum.inr i), ← add_smul]
  norm_num

end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.Control
open MvPolynomial Matrix
open HarmonicCounterexample.Berger.ComplexStructure HarmonicCounterexample.ComplexAngular
open scoped BigOperators

lemma conjugate_split (s : ℕ) (P : SplitPolynomial (Fin s)) :
    conjugate (linearChange (splitChange s) P)=
      linearChange (splitChange s) (realConjugatePolynomial P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [linearChange,conjugate,realConjugatePolynomial,swapPolynomial]
  | add P Q hP hQ => simp only [map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,map_mul,realConjugatePolynomial_mul,map_mul,hP,
      realConjugatePolynomial_X,conjugate_split_X]

lemma conjugate_cartesianChange (P : SplitPolynomial (Fin 8)) :
    conjugate (cartesianChange P)=cartesianChange (realConjugatePolynomial P) := by
  change MvPolynomial.map (starRingEnd ℂ) (rename _ _)=_
  rw [MvPolynomial.map_rename]
  change rename _ (conjugate (linearChange (splitChange 8) P))=_
  rw [conjugate_split]
  rfl

lemma ordinaryLaplacian_cartesianChange (P : SplitPolynomial (Fin 8)) :
    ordinaryLaplacian (cartesianChange P)= (4:ℂ) • cartesianChange (mixedLaplacian P) := by
  have he := ordinaryLaplacian_rename (finSumFinEquiv : Fin 8 ⊕ Fin 8 ≃ Fin 16)
    (linearChange (splitChange 8) P)
  rw [ordinaryLaplacian_split,map_smul] at he
  exact he

end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.Control
open MvPolynomial ComplexAngular

lemma cartesianChange_fixed {l : ℕ} (P : realHarmonicSpace l) :
    conjugate (cartesianChange P.val.val)=cartesianChange P.val.val := by
  rw [conjugate_cartesianChange]
  have hp : realConjugatePolynomial P.val.val=P.val.val := congrArg Subtype.val P.property
  rw [hp]

lemma cartesianChange_harmonic {l : ℕ} (P : realHarmonicSpace l) :
    ordinaryLaplacian (cartesianChange P.val.val)=0 := by
  rw [ordinaryLaplacian_cartesianChange,P.val.property.2,map_zero,smul_zero]

lemma realCartesian_mem {l : ℕ} (P : realHarmonicSpace l) :
    realCoefficients (cartesianChange P.val.val) ∈ Angular.harmonicPolynomials 16 l := by
  refine ⟨realCoefficients_homogeneous (cartesianChange_homogeneous P.val.property.1),?_⟩
  change ordinaryLaplacian _=0
  rw [ordinaryLaplacian_realCoefficients,cartesianChange_harmonic,map_zero]

lemma inverseCartesian_mem {l : ℕ} (P : Angular.harmonicPolynomials 16 l) :
    inverseCartesianChange (MvPolynomial.map Complex.ofRealHom P.val) ∈ harmonicSpace (Fin 8) l := by
  refine ⟨inverseCartesianChange_homogeneous (P.property.1.map _),?_⟩
  change mixedLaplacian _=0
  have hP : ordinaryLaplacian P.val=0 := P.property.2
  have he := ordinaryLaplacian_cartesianChange
    (inverseCartesianChange (MvPolynomial.map Complex.ofRealHom P.val))
  rw [cartesianChange_inverse,ordinaryLaplacian_map,hP,map_zero] at he
  have hz : cartesianChange (mixedLaplacian
      (inverseCartesianChange (MvPolynomial.map Complex.ofRealHom P.val)))=0 :=
    (smul_eq_zero.mp he.symm).resolve_left (by norm_num)
  apply cartesianChange_injective
  simpa only [map_zero] using hz

lemma inverseCartesian_fixed {l : ℕ} (P : Angular.harmonicPolynomials 16 l) :
    realConjugatePolynomial (inverseCartesianChange (MvPolynomial.map Complex.ofRealHom P.val))=
      inverseCartesianChange (MvPolynomial.map Complex.ofRealHom P.val) := by
  apply cartesianChange_injective
  rw [← conjugate_cartesianChange,cartesianChange_inverse,conjugate_ofReal]

/-- Literal real polynomial equivalence: the split-coordinate real form is
 exactly the Cartesian harmonic space, not merely an abstract dimension copy. -/
def realCartesianHarmonic (l : ℕ) : realHarmonicSpace l ≃ₗ[ℝ] Angular.harmonicPolynomials 16 l where
  toFun P := ⟨realCoefficients (cartesianChange P.val.val),realCartesian_mem P⟩
  invFun P := ⟨⟨inverseCartesianChange (MvPolynomial.map Complex.ofRealHom P.val),inverseCartesian_mem P⟩,
    show IsSelfAdjoint _ from Subtype.ext (inverseCartesian_fixed P)⟩
  left_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    change inverseCartesianChange (MvPolynomial.map Complex.ofRealHom
      (realCoefficients (cartesianChange P.val.val)))=P.val.val
    rw [ofReal_realCoefficients (cartesianChange_fixed P),inverse_cartesianChange]
  right_inv P := by
    apply Subtype.ext
    change realCoefficients (cartesianChange (inverseCartesianChange
      (MvPolynomial.map Complex.ofRealHom P.val)))=P.val
    rw [cartesianChange_inverse,realCoefficients_ofReal]
  map_add' P Q := by
    apply Subtype.ext
    change realCoefficients (cartesianChange (P.val.val+Q.val.val))=_
    rw [map_add,map_add]
    rfl
  map_smul' c P := by
    apply Subtype.ext
    change realCoefficients (cartesianChange (c • P.val.val))=c • _
    rw [AlgHom.map_smul_of_tower,map_smul]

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

def block7 : List GroupCertificate := [group50034, group50035, group50036, group50037, group50038, group50039, group50040, group50041, group50042, group50043]

def block21 : List GroupCertificate := [group50174, group50175, group50176, group50177, group50178, group50179, group50180, group50181, group50182, group50183]

def superblock0 : List GroupCertificate := block0 ++ block1 ++ block2 ++ block3 ++ block4

def superblock1 : List GroupCertificate := block5 ++ block6 ++ block7 ++ block8 ++ block9

def superblock4 : List GroupCertificate := block20 ++ block21 ++ block22 ++ block23 ++ block24

def selectedGroups : List GroupCertificate := superblock0 ++ superblock1 ++ superblock2 ++ superblock3 ++ superblock4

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

lemma block7_degrees : (block7.map GroupCertificate.degree)=List.range' 50034 10 := by
  norm_num [block7,group50034,group50035,group50036,group50037,group50038,group50039,group50040,group50041,group50042,group50043,List.range']

lemma block21_degrees : (block21.map GroupCertificate.degree)=List.range' 50174 10 := by
  norm_num [block21,group50174,group50175,group50176,group50177,group50178,group50179,group50180,group50181,group50182,group50183,List.range']

lemma superblock0_degrees : (superblock0.map GroupCertificate.degree)=List.range' 49964 50 := by
  simp only [superblock0,List.map_append,block0_degrees,block1_degrees,block2_degrees,block3_degrees,block4_degrees]
  rw [show List.range' 49964 10 ++ List.range' 49974 10 = List.range' 49964 20 from List.range'_append_1]
  rw [show List.range' 49964 20 ++ List.range' 49984 10 = List.range' 49964 30 from List.range'_append_1]
  rw [show List.range' 49964 30 ++ List.range' 49994 10 = List.range' 49964 40 from List.range'_append_1]
  rw [show List.range' 49964 40 ++ List.range' 50004 10 = List.range' 49964 50 from List.range'_append_1]

lemma superblock1_degrees : (superblock1.map GroupCertificate.degree)=List.range' 50014 50 := by
  simp only [superblock1,List.map_append,block5_degrees,block6_degrees,block7_degrees,block8_degrees,block9_degrees]
  rw [show List.range' 50014 10 ++ List.range' 50024 10 = List.range' 50014 20 from List.range'_append_1]
  rw [show List.range' 50014 20 ++ List.range' 50034 10 = List.range' 50014 30 from List.range'_append_1]
  rw [show List.range' 50014 30 ++ List.range' 50044 10 = List.range' 50014 40 from List.range'_append_1]
  rw [show List.range' 50014 40 ++ List.range' 50054 10 = List.range' 50014 50 from List.range'_append_1]

lemma superblock4_degrees : (superblock4.map GroupCertificate.degree)=List.range' 50164 49 := by
  simp only [superblock4,List.map_append,block20_degrees,block21_degrees,block22_degrees,block23_degrees,block24_degrees]
  rw [show List.range' 50164 10 ++ List.range' 50174 10 = List.range' 50164 20 from List.range'_append_1]
  rw [show List.range' 50164 20 ++ List.range' 50184 10 = List.range' 50164 30 from List.range'_append_1]
  rw [show List.range' 50164 30 ++ List.range' 50194 10 = List.range' 50164 40 from List.range'_append_1]
  rw [show List.range' 50164 40 ++ List.range' 50204 9 = List.range' 50164 49 from List.range'_append_1]

lemma selectedGroups_degrees : (selectedGroups.map GroupCertificate.degree)=List.range' 49964 249 := by
  simp only [selectedGroups,List.map_append,superblock0_degrees,superblock1_degrees,
    superblock2_degrees,superblock3_degrees,superblock4_degrees]
  rw [show List.range' 49964 50 ++ List.range' 50014 50 = List.range' 49964 100 from List.range'_append_1]
  rw [show List.range' 49964 100 ++ List.range' 50064 50 = List.range' 49964 150 from List.range'_append_1]
  rw [show List.range' 49964 150 ++ List.range' 50114 50 = List.range' 49964 200 from List.range'_append_1]
  rw [show List.range' 49964 200 ++ List.range' 50164 49 = List.range' 49964 249 from List.range'_append_1]

lemma selectedGroups_length : selectedGroups.length=249 := by
  have h:=congrArg List.length selectedGroups_degrees
  simpa only [List.length_map,List.length_range'] using h

def selectedGroup (i:Fin 249) : GroupCertificate :=
  selectedGroups[i.val]'(by rw [selectedGroups_length];exact i.isLt)

end HarmonicCounterexample.Certificate

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Angular Certificate
open scoped BigOperators

def selectionCountFormula (l:Fin L) : ℕ :=
  if h:l.val<49962 then Module.finrank ℝ (H l.val)
  else (selectedGroup ⟨l.val-49962,by have := l.isLt;unfold L at this;omega⟩).count

/-- The same finite count, packaged opaquely by choice to avoid evaluating the
249-entry certificate during kernel conversion of dependent finite sums. -/
def selectionCount : Fin L→ℕ :=
  Classical.choose (show ∃f:Fin L→ℕ,∀l,f l=selectionCountFormula l from ⟨selectionCountFormula,fun _=>rfl⟩)

lemma selectionCount_eq (l:Fin L) : selectionCount l=selectionCountFormula l :=
  (Classical.choose_spec (show ∃f:Fin L→ℕ,∀l,f l=selectionCountFormula l from ⟨selectionCountFormula,fun _=>rfl⟩)) l


end HarmonicCounterexample.Construction

end

end OAI
end


