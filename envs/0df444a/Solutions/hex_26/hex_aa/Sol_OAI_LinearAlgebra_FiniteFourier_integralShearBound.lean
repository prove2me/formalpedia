-- Prove2me | solution 1 for OAI.LinearAlgebra.FiniteFourier.integralShearBound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:30:47.017347+00:00
-- url     : https://prove2.me/submissions/24884811-9b95-4eec-9be8-f86d4e97a88e

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.Tactic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Basic
import Definitions.hex_5e.hex_70.Def_FiniteFourierExponent
import Definitions.hex_71.hex_53.Def_OAIQ556U000

section
-- module Solutions.OAIQ556U.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- Mathlib d13f23b's `MvPolynomial.monomial_mul_monomial`; ours is `MvPolynomial.monomial_mul`. -/
theorem _root_.MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ}
    {a b : R} : MvPolynomial.monomial s a * MvPolynomial.monomial s' b =
      MvPolynomial.monomial (s + s') (a * b) := MvPolynomial.monomial_mul
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedShears
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unit shears over protected coefficient rings

Simultaneous lifting of residues realizes an arbitrary shear as two shears with
unit coefficients, even when the original coefficient is a nonunit. The same
choice works across all maximal ideals of the protected ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R]

/-- A finite algebra over a semilocal ring is semilocal. -/
theorem finite_maximalSpectrum_of_finite_algebra (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Finite (MaximalSpectrum R)] [Module.Finite R S] :
    Finite (MaximalSpectrum S) := by
  let (m : MaximalSpectrum R) : Finite (m.asIdeal.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) m.asIdeal).to_subtype
  let f (m : MaximalSpectrum S) : Σ n : MaximalSpectrum R, n.asIdeal.primesOver S :=
    ⟨⟨m.asIdeal.under R, inferInstance⟩, m.asIdeal, inferInstance, inferInstance⟩
  apply Finite.of_injective f
  intro m n h
  exact MaximalSpectrum.ext (congrArg (fun p : Σ n : MaximalSpectrum R, n.asIdeal.primesOver S =>
    p.2.val) h)

private theorem isUnit_of_residues_ne_zero (x : R)
    (hx : ∀ m : MaximalSpectrum R, Ideal.Quotient.mk m.asIdeal x ≠ 0) : IsUnit x := by
  by_contra hn
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hn)
  exact hx ⟨m, hm⟩ (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)

/-- Over a semilocal ring with two invertible, every coefficient is a sum of two units. -/
theorem exists_unit_split [Finite (MaximalSpectrum R)] (h₂ : IsUnit (2 : R)) (μ : R) :
    ∃ t : R, IsUnit t ∧ IsUnit (μ - t) := by
  classical
  let T (m : MaximalSpectrum R) := Ideal.Quotient.mk m.asIdeal
  let x (m : MaximalSpectrum R) : R ⧸ m.asIdeal := if T m μ = 1 then -1 else 1
  have hx (m) : x m ≠ 0 ∧ T m μ - x m ≠ 0 := by
    have htwo : (2 : R ⧸ m.asIdeal) ≠ 0 := by
      simpa only [map_ofNat] using (h₂.map (T m)).ne_zero
    by_cases h : T m μ = 1
    · simpa [x, h, one_add_one_eq_two] using htwo
    · simp [x, h, sub_ne_zero]
  have hcop : Pairwise (fun m n : MaximalSpectrum R => IsCoprime m.asIdeal n.asIdeal) :=
    fun _ _ h => Ideal.isCoprime_of_isMaximal (fun he => h (MaximalSpectrum.ext he))
  obtain ⟨t, ht⟩ := Ideal.pi_quotient_surjective hcop x
  refine ⟨t, isUnit_of_residues_ne_zero _ (fun m => ?_),
    isUnit_of_residues_ne_zero _ (fun m => ?_)⟩
  · rw [ht m]
    exact (hx m).1
  · rw [map_sub, ht m]
    exact (hx m).2

/-- When the order is invertible in the coefficient domain, every nontrivial
Newton factor is a unit before passing to a field of fractions. -/
theorem newtonFactor_isUnit [IsDomain R] {n j : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ n)
    (hn : IsUnit (n : R)) (hj : 0 < j) (hjn : j < n) : IsUnit (1 - ζ ^ j) := by
  have hp : (ζ ^ j) ^ n = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hne := hζ.pow_ne_one_of_pos_of_lt hj.ne' hjn
  have hu := isUnit_of_dvd_unit (sub_one_dvd_natCast_of_pow_eq_one hp hne) hn
  simpa [neg_sub] using hu.neg

/-- The fixed parameters used to compile the protected three-`C` word
are all invertible when two is invertible. -/
theorem compiler_eighthRoot_units [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ 8)
    (h₂ : IsUnit (2 : R)) :
    IsUnit ζ ∧ IsUnit (ζ - 1) ∧ IsUnit (ζ + 1) ∧ IsUnit (ζ ^ 2 + 1) := by
  have h₈ : IsUnit (8 : R) := by convert h₂.pow 3 using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
  have hsub (j : ℕ) (hj : 0 < j) (hj' : j < 8) : IsUnit (ζ ^ j - 1) := by
    simpa only [neg_sub] using (newtonFactor_isUnit hζ (by simpa using h₈) hj hj').neg
  refine ⟨hζ.isUnit (by decide), by simpa using hsub 1 (by decide) (by decide),
    isUnit_of_dvd_unit ?_ (hsub 2 (by decide) (by decide)),
    isUnit_of_dvd_unit ?_ (hsub 4 (by decide) (by decide))⟩
  · exact ⟨ζ - 1, by ring⟩
  · exact ⟨ζ ^ 2 - 1, by ring⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedBinaryWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three forward binary kernel calls for a unit shear

The exact word in the two-coordinate kernel uses unit diagonal matrices between
forward calls. The eighth-root choice keeps all diagonal entries invertible
in the protected coefficient ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R]

private theorem binaryUnitDiagonal_mul (u v s t : Rˣ) :
    binaryUnitDiagonal u v * binaryUnitDiagonal s t = binaryUnitDiagonal (u*s) (v*t) := by
  rw [binaryUnitDiagonal, binaryUnitDiagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem ForwardBinaryWord.leftDiagonal {C A : Matrix (Fin 2) (Fin 2) R} {n}
    (h : ForwardBinaryWord C n A) (s t : Rˣ) :
    ForwardBinaryWord C n (binaryUnitDiagonal s t * A) := by
  cases h with
  | diagonal => rw [binaryUnitDiagonal_mul]; exact .diagonal ..
  | step u v h =>
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, binaryUnitDiagonal_mul]
    exact .step _ _ h

theorem ForwardBinaryWord.mul {C A B : Matrix (Fin 2) (Fin 2) R} {n m}
    (hA : ForwardBinaryWord C n A) (hB : ForwardBinaryWord C m B) :
    ForwardBinaryWord C (n+m) (A * B) := by
  induction hA with
  | diagonal u v => simpa using hB.leftDiagonal u v
  | step u v _ ih =>
    rw [Nat.succ_add, Matrix.mul_assoc]
    exact .step u v ih

/-- The exact triangular identity in equation `poly:eq:binary-shear`.
Here `d` denotes the inverse of `z - 1`. -/
theorem protectedBinary_triangular (z d : R) (hd : (z-1)*d = 1) :
    compilerHadamard R * diagonal ![z, 1] * compilerHadamard R *
      diagonal ![-(z+1)*d, 1] * compilerHadamard R =
        !![-4*z*d, -2*(z^2+1)*d; 0, -2*(z+1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, compilerHadamard] <;>
    norm_num
  · linear_combination (1-z)*hd
  · linear_combination (z-1)*hd
  · linear_combination (-z-1)*hd
  · linear_combination (-z-1)*hd

/-- At an eighth root, all three upper entries are units, and the triangular matrix
in the certificate is invertible. -/
theorem protectedBinary_triangular_isUnit [IsDomain R] {ζ d : R}
    (hζ : IsPrimitiveRoot ζ 8) (h₂ : IsUnit (2 : R)) (hd : (ζ-1)*d = 1) :
    IsUnit (-4*ζ*d) ∧ IsUnit (-2*(ζ^2+1)*d) ∧ IsUnit (-2*(ζ+1)) ∧
      IsUnit (compilerHadamard R * diagonal ![ζ, 1] * compilerHadamard R *
        diagonal ![-(ζ+1)*d, 1] * compilerHadamard R) := by
  obtain ⟨hz, _, hp, hs⟩ := compiler_eighthRoot_units hζ h₂
  have hu : IsUnit d := isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans hd⟩
  have h4 : IsUnit (4 : R) := by convert h₂.pow 2 using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
  have ha := (h4.neg.mul hz).mul hu
  have hc := h₂.neg.mul hp
  refine ⟨ha, (h₂.neg.mul hs).mul hu, hc, ?_⟩
  rw [protectedBinary_triangular ζ d hd, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  simpa only [mul_zero, sub_zero] using ha.mul hc

/-- A triangular matrix with all three upper entries units can be scaled on its two
sides to an upper shear with any prescribed unit coefficient. -/
private theorem ForwardBinaryWord.triangularToShear {C : Matrix (Fin 2) (Fin 2) R}
    {n} (a b c t : Rˣ) (h : ForwardBinaryWord C n !![(a : R), (b : R); 0, (c : R)]) :
    ForwardBinaryWord C n !![1, (t : R); 0, 1] := by
  have hw := (h.leftDiagonal (t*b⁻¹) c⁻¹).mul (.diagonal (a⁻¹*b*t⁻¹) 1)
  change ForwardBinaryWord C n _ at hw
  convert hw using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binaryUnitDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc,
      mul_left_comm, mul_comm] <;>
    simp only [← Units.val_mul]
  · change ((1 : Rˣ) : R) = _
    apply congrArg Units.val
    calc
      1 = (a*a⁻¹)*(b*b⁻¹)*(t*t⁻¹) := by simp
      _ = _ := by ac_rfl
  · apply congrArg Units.val
    calc
      t = t*(b*b⁻¹) := by simp
      _ = _ := by ac_rfl

/-- Diagonal equivalence between the Hadamard and binary kernels, using `i²=-1`. -/
private theorem hadamard_oneCall {i h : R} (hi : i^2 = -1) (u a : Rˣ)
    (hu : (u : R) = i) (ha : (a : R) = (1+i)*h) :
    ForwardBinaryWord (protectedBinaryKernel h i) 1 (compilerHadamard R) := by
  have hmat : binaryUnitDiagonal 1 u * protectedBinaryKernel h i * binaryUnitDiagonal 1 u =
      binaryUnitDiagonal a a * compilerHadamard R := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [binaryUnitDiagonal, protectedBinaryKernel, compilerHadamard, diagonal_mul, mul_diagonal,
        hu, ha]
    · linear_combination -h*hi
    · linear_combination -h*hi
    · linear_combination (1+i)*h*hi
  have hw : ForwardBinaryWord (protectedBinaryKernel h i) 1
      (binaryUnitDiagonal 1 u * protectedBinaryKernel h i * binaryUnitDiagonal 1 u) :=
    .step _ _ (.diagonal _ _)
  rw [hmat] at hw
  have he := hw.leftDiagonal a⁻¹ a⁻¹
  rw [← Matrix.mul_assoc, binaryUnitDiagonal_mul, inv_mul_cancel, show binaryUnitDiagonal
    (1 : Rˣ) 1 = 1 by ext i j; fin_cases i <;> fin_cases j <;>
      simp [binaryUnitDiagonal, one_apply], Matrix.one_mul] at he
  exact he

/-- Three forward calls to the binary kernel suffice for every unit upper shear.
The parameter `ζ` is the primitive eighth root and `ζ²` is the paper's `i`. -/
theorem protectedBinary_unitShear_word [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ 8)
    (h₂ : IsUnit (2 : R)) (t : Rˣ) : ForwardBinaryWord
      (protectedBinaryKernel (↑h₂.unit⁻¹ : R) (ζ^2)) 3 !![1, (t : R); 0, 1] := by
  obtain ⟨hz, hm, hp, hs⟩ := compiler_eighthRoot_units hζ h₂
  let d : Rˣ := hm.unit⁻¹
  have hd : (ζ-1) * (d : R) = 1 := by rw [← hm.unit_spec]; exact hm.unit.mul_inv
  let half : R := (h₂.unit⁻¹ : Rˣ)
  let C := protectedBinaryKernel half (ζ^2)
  have hih : (ζ^2)^2 = -1 := by
    rw [← pow_mul]
    exact (IsPrimitiveRoot.pow (by decide : 0 < 8) hζ (show 8 = 4*2 by decide)).eq_neg_one_of_two_right
  have hu : IsUnit (ζ^2) := hz.pow 2
  have ha : IsUnit ((1+ζ^2)*half) := (by simpa [add_comm] using hs : IsUnit (1+ζ^2)).mul
    (h₂.unit⁻¹).isUnit
  have hH : ForwardBinaryWord C 1 (compilerHadamard R) :=
    hadamard_oneCall hih hu.unit ha.unit hu.unit_spec ha.unit_spec
  have hmid₁ : ForwardBinaryWord C 0 (diagonal ![ζ, 1]) := by
    simpa [binaryUnitDiagonal] using (ForwardBinaryWord.diagonal (C := C) hz.unit 1)
  have hmidUnit := hp.neg.mul d.isUnit
  have hmid₂ : ForwardBinaryWord C 0 (diagonal ![-(ζ+1)*(d : R), 1]) := by
    simpa [binaryUnitDiagonal] using (ForwardBinaryWord.diagonal (C := C) hmidUnit.unit 1)
  have hall := (((hH.mul hmid₁).mul hH).mul hmid₂).mul hH
  rw [protectedBinary_triangular ζ d hd] at hall
  obtain ⟨hA, hB, hD, _⟩ := protectedBinary_triangular_isUnit hζ h₂ hd
  apply ForwardBinaryWord.triangularToShear hA.unit hB.unit hD.unit t
  simpa only [IsUnit.unit_spec] using hall

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_BinaryTensorWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A three-Hadamard word over the protected binary coefficient ring -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R]

/-- Replacing each kernel by a diagonally scaled copy of another kernel
preserves the number of calls. -/
theorem ForwardBinaryWord.replaceKernel {C H A : Matrix (Fin 2) (Fin 2) R} {n : ℕ}
    (hw : ForwardBinaryWord C n A) (hC : ForwardBinaryWord H 1 C) :
    ForwardBinaryWord H n A := by
  induction hw with
  | diagonal u v => exact .diagonal u v
  | step u v _ ih =>
    have h := ((ForwardBinaryWord.diagonal (C := H) u v).mul hC).mul ih
    simpa only [Nat.zero_add, Nat.one_add] using h

private theorem protectedBinaryKernel_Hadamard_word {ζ : R} [IsDomain R]
    (hζ : IsPrimitiveRoot ζ 8) (h₂ : IsUnit (2 : R)) :
    ForwardBinaryWord (compilerHadamard R) 1
      (protectedBinaryKernel (↑h₂.unit⁻¹ : R) (ζ^2)) := by
  let i := ζ^2
  let b := (↑h₂.unit⁻¹ : R)
  let a := (1+i)*b
  have hi : i^2 = -1 := by
    dsimp only [i]
    rw [← pow_mul]
    exact (IsPrimitiveRoot.pow (by decide : 0 < 8) hζ (show 8 = 4*2 by decide)).eq_neg_one_of_two_right
  obtain ⟨hroot, _, _, hs⟩ := compiler_eighthRoot_units hζ h₂
  have hu : IsUnit (-i) := (hroot.pow 2).neg
  have ha : IsUnit a := (show IsUnit (1 + i) by simpa [i, add_comm] using hs).mul
    (h₂.unit⁻¹).isUnit
  have he : protectedBinaryKernel b i = binaryUnitDiagonal ha.unit (ha.mul hu).unit *
      compilerHadamard R * binaryUnitDiagonal 1 hu.unit := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [binaryUnitDiagonal, protectedBinaryKernel, compilerHadamard, diagonal_mul, mul_diagonal, a]
    · linear_combination b * hi
    · linear_combination b * hi
    · linear_combination (1+i)*b * hi
  rw [show protectedBinaryKernel (↑h₂.unit⁻¹ : R) (ζ^2) = protectedBinaryKernel b i from rfl, he]
  exact .step _ _ (.diagonal _ _)

/-- The tensor compiler needs only forward calls to the positive-sign
binary Fourier matrix, with every interleaved scaling in the same ring. -/
theorem protectedHadamard_unitShear_word [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ 8)
    (h₂ : IsUnit (2 : R)) (t : Rˣ) :
    ForwardBinaryWord (compilerHadamard R) 3 !![1, (t : R); 0, 1] :=
  (protectedBinary_unitShear_word hζ h₂ t).replaceKernel (protectedBinaryKernel_Hadamard_word hζ h₂)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Circuit
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unrestricted binary linear circuits

Inputs and earlier registers may be reused. Each gate computes one linear combination
of two available scalars. Output wires have free scaling, and zero outputs are free.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Circuit

variable {K I O : Type*} [Semiring K] {s : ℕ}

theorem matrix_apply [DecidableEq I] (p : Circuit K I O s) (o : O) (i : I) :
    p.matrix o i = p.eval (Pi.single i 1) o := by
  simp only [matrix]
  exact congrArg (fun x => p.eval x o) (by ext j; by_cases h : j = i <;> simp [h])

end Circuit

section Existence

variable {K I O : Type*} [Semiring K]

private theorem hasRow_step {r : ℕ} {p : Program K I r} {f : (I → K) → K}
    (hf : HasRow p f) (g : BinaryGate K (I ⊕ Fin r)) : HasRow (p.step g) f := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero => exact ⟨.zero, hz⟩
  | scaled c w =>
    cases w with
    | inl i => exact ⟨.scaled c (.inl i), hz⟩
    | inr j => exact ⟨.scaled c (.inr j.succ), hz⟩

/-- Add one weighted input to an available output in a single gate. -/
private theorem addInput {r : ℕ} {p : Program K I r} {f : (I → K) → K}
    (hf : HasRow p f) (i : I) (a : K) :
    ∃ g : BinaryGate K (I ⊕ Fin r), HasRow (p.step g) (fun x => a * x i + f x) := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero =>
    refine ⟨⟨.inl i, .inl i, a, 0⟩, .scaled 1 (.inr 0), fun x => ?_⟩
    change _ = a * x i + f x
    rw [← hz x]
    simp [Readout.eval, Program.value, BinaryGate.eval]
  | scaled c w =>
    refine ⟨⟨.inl i, w, a, c⟩, .scaled 1 (.inr 0), fun x => ?_⟩
    change _ = a * x i + f x
    rw [← hz x]
    simp [Readout.eval, Program.value, BinaryGate.eval]

private theorem addRow [DecidableEq I] {r : ℕ} (p : Program K I r) (s : Finset I)
    (f : I → K) : ∃ n ≤ r + s.card, ∃ q : Program K I n,
      (∀ u, HasRow p u → HasRow q u) ∧ HasRow q (fun x => ∑ i ∈ s, f i * x i) := by
  induction s using Finset.induction with
  | empty => exact ⟨r, by simp, p, fun _ h => h, .zero, by simp [Readout.eval]⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn, q, hpq, hrow⟩ := ih
    obtain ⟨g, hg⟩ := addInput hrow i (f i)
    refine ⟨n + 1, ?_, q.step g, fun u h => hasRow_step (hpq u h) _, ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      omega
    · simpa only [Finset.sum_insert hi] using hg

private theorem addRows [Fintype I] (t : Finset O) (M : Matrix O I K) :
    ∃ n ≤ t.card * Fintype.card I, ∃ q : Program K I n,
      ∀ o ∈ t, HasRow q (fun x => ∑ i, M o i * x i) := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨0, by simp, .nil, by simp⟩
  | @insert o t ho ih =>
    obtain ⟨r, hr, p, hrows⟩ := ih
    obtain ⟨n, hn, q, hpq, hrow⟩ := addRow p Finset.univ (M o)
    refine ⟨n, ?_, q, fun j hj => ?_⟩
    · rw [Finset.card_insert_of_notMem ho, Nat.succ_mul]
      exact hn.trans (Nat.add_le_add_right hr _)
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hrow
      · exact hpq _ (hrows j hj)

/-- The row-by-row construction realizes every finite matrix, including empty formats. -/
theorem realizableAtMost_card_mul_card [Fintype I] [Fintype O] (M : Matrix O I K) :
    RealizableAtMost M (Fintype.card O * Fintype.card I) := by
  classical
  obtain ⟨n, hn, q, hrows⟩ := addRows Finset.univ M
  choose z hz using fun o => hrows o (Finset.mem_univ o)
  refine ⟨n, hn, ⟨q, z⟩, ?_⟩
  ext o i
  change (z o).eval (Sum.elim _ _) = _
  rw [hz]
  simp [Pi.single_apply, mul_ite]

theorem realizableAtMost_complexity [Fintype I] [Fintype O] (M : Matrix O I K) :
    RealizableAtMost M (complexity M) := by
  classical
  exact Nat.sInf_mem (s := {n | RealizableAtMost M n}) ⟨_, realizableAtMost_card_mul_card M⟩

theorem complexity_le_iff [Fintype I] [Fintype O] (M : Matrix O I K) (s : ℕ) :
    complexity M ≤ s ↔ RealizableAtMost M s := by
  constructor
  · intro h
    obtain ⟨r, hr, p, hp⟩ := realizableAtMost_complexity M
    exact ⟨r, hr.trans h, p, hp⟩
  · intro h
    classical
    exact Nat.sInf_le h

end Existence

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitLinearity
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix action of a binary linear circuit -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I O : Type*} [Semiring K] [Fintype I]

private theorem wire_eq_sum [DecidableEq I] {s : ℕ} (p : Program K I s) (x : I → K) (w : I ⊕ Fin s) :
    Sum.elim x (p.value x) w =
      ∑ i, Sum.elim (Pi.single i 1) (p.value (Pi.single i 1)) w * x i := by
  classical
  induction p with
  | nil =>
    cases w with
    | inl j => simp [Pi.single_apply, ite_mul]
    | inr j => exact j.elim0
  | step p g ih =>
    cases w with
    | inl j => simp [Pi.single_apply, ite_mul]
    | inr j =>
      refine Fin.cases ?_ (fun k => ih (.inr k)) j
      change g.eval _ = ∑ i, g.eval _ * x i
      simp only [BinaryGate.eval, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [← ih g.left, ← ih g.right]

/-- Evaluating a circuit on any input gives the matrix-vector product of its basis
evaluations with that input. -/
theorem Circuit.eval_eq_mulVec {s : ℕ} (p : Circuit K I O s) (x : I → K) :
    p.eval x = p.matrix.mulVec x := by
  classical
  funext o
  change (p.output o).eval _ = ∑ i, (p.output o).eval _ * x i
  cases p.output o with
  | zero => simp [Readout.eval]
  | scaled a w =>
    simp only [Readout.eval, mul_assoc, ← Finset.mul_sum]
    rw [← wire_eq_sum p.program x w]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitComposition
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition and shared inputs for binary linear circuits

Readouts, including zero readouts, can be substituted into later gates.
The old registers remain available throughout the simulation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I J O P : Type*}

section Semiring

variable [Semiring K]

private theorem available_step {r : ℕ} {p : Program K I r} (g : BinaryGate K (I ⊕ Fin r))
    {f : (I → K) → K} (hf : Available p f) : Available (p.step g) f := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero => exact ⟨.zero, hz⟩
  | scaled c w =>
    cases w with
    | inl i => exact ⟨.scaled c (.inl i), hz⟩
    | inr j => exact ⟨.scaled c (.inr j.succ), hz⟩

private theorem available_scale {r : ℕ} {p : Program K I r} {f : (I → K) → K}
    (c : K) (hf : Available p f) : Available p (fun x => c * f x) := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero => exact ⟨.zero, fun x => by simp [← hz x, Readout.eval]⟩
  | scaled d w => exact ⟨.scaled (c * d) w, fun x => by simp [← hz x, Readout.eval, mul_assoc]⟩

theorem available_combine {r : ℕ} (p : Program K I r)
    {f g : (I → K) → K} (a b : K) (hf : Available p f) (hg : Available p g) :
    ∃ n ≤ r + 1, ∃ q : Program K I n, (∀ u, Available p u → Available q u) ∧
      Available q (fun x => a * f x + b * g x) := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨w, hw⟩ := hg
  cases z with
  | zero =>
    refine ⟨r, Nat.le_succ _, p, fun _ h => h, ?_⟩
    simpa only [← hz, Readout.eval, mul_zero, zero_add] using available_scale b ⟨w, hw⟩
  | scaled c i =>
    cases w with
    | zero =>
      refine ⟨r, Nat.le_succ _, p, fun _ h => h, ?_⟩
      simpa only [← hw, Readout.eval, mul_zero, add_zero] using available_scale a ⟨.scaled c i, hz⟩
    | scaled d j =>
      let gate : BinaryGate K (I ⊕ Fin r) := ⟨i, j, a * c, b * d⟩
      exact ⟨r + 1, le_rfl, p.step gate, fun _ h => available_step gate h,
        .scaled 1 (.inr 0), fun x => by simp [← hz x, ← hw x, Readout.eval,
          Program.value, BinaryGate.eval, gate, mul_assoc]⟩

/-- Append the second program, given a free readout for each of its input values. -/
private theorem simulate {s t : ℕ} (p : Program K I s) (q : Program K J t)
    (y : (I → K) → J → K) (hin : ∀ j, Available p (fun x => y x j)) :
    ∃ n ≤ s + t, ∃ r : Program K I n, (∀ u, Available p u → Available r u) ∧
      (∀ w : J ⊕ Fin t, Available r (fun x => Sum.elim (y x) (q.value (y x)) w)) := by
  induction q with
  | nil =>
    refine ⟨s, le_rfl, p, fun _ h => h, ?_⟩
    rintro (j | j)
    · exact hin j
    · exact j.elim0
  | @step t q g ih =>
    obtain ⟨m, hm, r, hkeep, hav⟩ := ih
    obtain ⟨n, hn, r', hkeep', hnew⟩ := available_combine r g.leftCoeff g.rightCoeff
      (hav g.left) (hav g.right)
    refine ⟨n, by omega, r', fun u h => hkeep' u (hkeep u h), ?_⟩
    rintro (j | j)
    · exact hkeep' _ (hkeep _ (hin j))
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact hnew
      · exact hkeep' _ (hav (.inr k))

private theorem available_output {t n : ℕ} {r : Program K I n} {q : Program K J t}
    {y : (I → K) → J → K}
    (h : ∀ w : J ⊕ Fin t, Available r (fun x => Sum.elim (y x) (q.value (y x)) w))
    (z : Readout K (J ⊕ Fin t)) :
    Available r (fun x => z.eval (Sum.elim (y x) (q.value (y x)))) := by
  cases z with
  | zero => exact ⟨.zero, fun _ => rfl⟩
  | scaled c w => exact available_scale c (h w)

/-- Serial execution of two arbitrary circuits costs at most their combined sizes. -/
theorem circuit_comp {s t : ℕ} (p : Circuit K I J s) (q : Circuit K J O t) :
    ∃ n ≤ s + t, ∃ r : Circuit K I O n, ∀ x, r.eval x = q.eval (p.eval x) := by
  obtain ⟨n, hn, r, _, hv⟩ := simulate p.program q.program p.eval
    (fun j => ⟨p.output j, fun _ => rfl⟩)
  choose z hz using fun o => available_output hv (q.output o)
  exact ⟨n, hn, ⟨r, z⟩, fun x => funext fun o => hz o x⟩

/-- Execute two circuits on shared inputs while retaining all outputs. -/
theorem circuit_fanout {s t : ℕ} (p : Circuit K I O s) (q : Circuit K I P t) :
    ∃ n ≤ s + t, ∃ r : Circuit K I (O ⊕ P) n, ∀ x, r.eval x = Sum.elim (p.eval x) (q.eval x) := by
  obtain ⟨n, hn, r, hk, hv⟩ := simulate p.program q.program id
    (fun j => ⟨.scaled 1 (.inl j), fun x => by simp [Readout.eval]⟩)
  choose z₁ hz₁ using fun o => hk (fun x => p.eval x o) ⟨p.output o, fun _ => rfl⟩
  choose z₂ hz₂ using fun o => available_output hv (q.output o)
  refine ⟨n, hn, ⟨r, Sum.elim z₁ z₂⟩, fun x => funext fun o => ?_⟩
  cases o with
  | inl j => exact hz₁ j x
  | inr j => exact hz₂ j x

end Semiring

variable [Semiring K]

/-- Matrix multiplication is realized by serial circuit composition. -/
theorem RealizableAtMost.mul [Fintype J] {M : Matrix O J K} {N : Matrix J I K}
    {s t : ℕ} (hM : RealizableAtMost M s) (hN : RealizableAtMost N t) :
    RealizableAtMost (M * N) (s + t) := by
  classical
  obtain ⟨t', ht, p, rfl⟩ := hN
  obtain ⟨s', hs, q, rfl⟩ := hM
  obtain ⟨n, hn, r, he⟩ := circuit_comp p q
  refine ⟨n, by omega, r, ?_⟩
  ext o i
  change r.eval (Pi.single i 1) o = _
  rw [he, q.eval_eq_mulVec]
  rfl

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitReindex
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Free reindexing and diagonal scalings

A scaled input can be absorbed into the coefficient of each incident wire. A scaled
output uses the circuit's free readout. In particular a change of order on either
index and multiplication of any input or output by a unit preserve complexity.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I I' O O' W W' : Type*}

section Semiring

variable [Semiring K]

theorem BinaryGate.eval_rewire (g : BinaryGate K W) (f : W → K × W') (v : W' → K) :
    (g.rewire f).eval v = g.eval (fun w => (f w).1 * v (f w).2) := by
  simp [rewire, eval, mul_assoc]

theorem Readout.eval_rewire (r : Readout K W) (z : K) (f : W → K × W') (v : W' → K) :
    (r.rewire z f).eval v = z * r.eval (fun w => (f w).1 * v (f w).2) := by
  cases r <;> simp [rewire, eval, mul_assoc]

theorem Program.value_rewire {r : ℕ} (p : Program K I r) (f : I → K × I') (x : I' → K) :
    (p.rewire f).value x = p.value (fun i => (f i).1 * x (f i).2) := by
  induction p with
  | nil => rfl
  | step p g ih =>
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (g.rewire (wireMap f)).eval _ = g.eval _
      rw [BinaryGate.eval_rewire]
      congr 1
      funext w
      cases w <;> simp [wireMap, ih]
    · exact congrFun ih k

theorem Circuit.eval_rewire {s : ℕ} (p : Circuit K I O s) (f : I → K × I') (g : O' → K × O)
    (x : I' → K) (o : O') :
    (p.rewire f g).eval x o = (g o).1 * p.eval (fun i => (f i).1 * x (f i).2) (g o).2 := by
  simp only [eval, rewire, Readout.eval_rewire, Program.value_rewire]
  congr 2
  funext w
  cases w <;> simp [Program.wireMap]

end Semiring

section

variable [CommSemiring K]

private theorem programValue_scale {s : ℕ} (p : Program K I s) (v : I → K) (a : K) :
    p.value (fun j => a * v j) = fun j => a * p.value v j := by
  induction p with
  | nil => funext j; exact j.elim0
  | step p g ih =>
    have hw (w : I ⊕ _) : Sum.elim (fun j => a * v j) (p.value (fun j => a * v j)) w =
        a * Sum.elim v (p.value v) w := by cases w <;> simp [ih]
    funext j
    refine Fin.cases ?_ (fun i => congrFun ih i) j
    change g.eval _ = a * g.eval _
    simp only [BinaryGate.eval, hw]
    ring

private theorem circuitEval_scale {s : ℕ} (p : Circuit K I O s) (v : I → K) (a : K) (o : O) :
    p.eval (fun j => a * v j) o = a * p.eval v o := by
  simp only [Circuit.eval, programValue_scale]
  cases p.output o with
  | zero => simp [Readout.eval]
  | scaled c w => cases w <;> simp [Readout.eval] <;> ring

/-- Matrix entries after independent index bijections and diagonal scalings. -/
theorem Circuit.matrix_rewire_equiv {s : ℕ} (p : Circuit K I O s) (eo : O ≃ O') (ei : I ≃ I')
    (a : I → K) (b : O' → K) (o : O') (i : I') :
    (p.rewire (fun j => (a j, ei j)) (fun k => (b k, eo.symm k))).matrix o i =
      b o * (a (ei.symm i) * p.matrix (eo.symm o) (ei.symm i)) := by
  classical
  unfold Circuit.matrix
  rw [eval_rewire]
  have he : (fun j : I => a j * (Pi.single i (1 : K) : I' → K) (ei j)) =
      fun j => a (ei.symm i) * (Pi.single (ei.symm i) (1 : K) : I → K) j := by
    funext j
    by_cases h : j = ei.symm i
    · simp [h]
    · simp [h, (ei.eq_symm_apply.not).mp h]
  change b o * p.eval (fun j => a j * (Pi.single i (1 : K) : I' → K) (ei j)) (eo.symm o) = _
  rw [he, circuitEval_scale]

/-- Input and output permutations cost no binary gates. -/
theorem RealizableAtMost.reindex {M : Matrix O I K} {s : ℕ} (h : RealizableAtMost M s)
    (eo : O ≃ O') (ei : I ≃ I') : RealizableAtMost (Matrix.reindex eo ei M) s := by
  obtain ⟨r, hr, p, rfl⟩ := h
  refine ⟨r, hr, p.rewire (fun i => (1, ei i)) (fun o => (1, eo.symm o)), ?_⟩
  ext o i
  simpa [Matrix.reindex] using p.matrix_rewire_equiv eo ei (fun _ => 1) (fun _ => 1) o i

/-- Diagonal scaling can be folded into existing gates and readouts. -/
theorem RealizableAtMost.diagonal {M : Matrix O I K} {s : ℕ} (h : RealizableAtMost M s)
    (b : O → K) (a : I → K) :
    RealizableAtMost (Matrix.of fun o i => b o * (a i * M o i)) s := by
  obtain ⟨r, hr, p, rfl⟩ := h
  refine ⟨r, hr, p.rewire (fun i => (a i, i)) (fun o => (b o, o)), ?_⟩
  ext o i
  exact p.matrix_rewire_equiv (Equiv.refl _) (Equiv.refl _) a b o i

theorem RealizableAtMost.smul {M : Matrix O I K} {s : ℕ} (h : RealizableAtMost M s) (z : K) :
    RealizableAtMost (z • M) s := by
  have he : z • M = Matrix.of (fun o i => z * (1 * M o i)) := by
    ext; simp
  rw [he]
  exact h.diagonal _ _

/-- Restrict to an arbitrary selection of output rows and a subset of input columns.
Deleted input coordinates are set to zero in all their incident gates. -/
theorem RealizableAtMost.submatrix {M : Matrix O I K} {s : ℕ} (h : RealizableAtMost M s)
    (fo : O' → O) (fi : I' ↪ I) : RealizableAtMost (M.submatrix fo fi) s := by
  classical
  cases isEmpty_or_nonempty I' with
  | inl he =>
    exact ⟨0, Nat.zero_le _, ⟨.nil, fun _ => .zero⟩, by ext _ i; exact he.false i |>.elim⟩
  | inr hn =>
    let f (j : I) : K × I' :=
      if hj : ∃ i, fi i = j then (1, hj.choose) else (0, hn.some)
    have hf (i : I') (j : I) :
        (f j).1 * (Pi.single i (1 : K) : I' → K) (f j).2 = (Pi.single (fi i) 1 : I → K) j := by
      by_cases hj : ∃ k, fi k = j
      · have hj' := hj.choose_spec
        have hi : hj.choose = i ↔ j = fi i :=
          ⟨fun h => hj'.symm.trans (congrArg fi h), fun h => fi.injective (hj'.trans h)⟩
        simp [f, hj, Pi.single_apply, hi]
      · have hi : j ≠ fi i := fun he => hj ⟨i, he.symm⟩
        simp [f, hj, hi]
    obtain ⟨r, hr, p, rfl⟩ := h
    refine ⟨r, hr, p.rewire f (fun o => (1, fo o)), ?_⟩
    ext o i
    unfold Circuit.matrix
    rw [Circuit.eval_rewire]
    simp [hf, Matrix.submatrix]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitParallel
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parallel copies of binary linear circuits -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I J O P T : Type*}

section Semiring

variable [Semiring K]

private theorem eval_liftInputs {s : ℕ} (p : Circuit K I O s) (f : I → J) (x : J → K) (o : O) :
    (liftInputs p f).eval x o = p.eval (fun i => x (f i)) o := by
  simp [liftInputs, Circuit.eval_rewire]

/-- Each circuit reads and writes only its own fiber in a disjoint union of wires. -/
private theorem circuit_familyOn {I O : T → Type*} {s : T → ℕ}
    (p : ∀ k, Circuit K (I k) (O k) (s k)) (t : Finset T) :
    ∃ n ≤ ∑ k ∈ t, s k, ∃ r : Circuit K (Sigma I) (Sigma O) n,
      ∀ k ∈ t, ∀ (x : Sigma I → K) o, r.eval x ⟨k, o⟩ = (p k).eval (x ∘ Sigma.mk k) o := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨0, by simp, ⟨.nil, fun _ => .zero⟩, by simp⟩
  | @insert k t hk ih =>
    obtain ⟨m, hm, q, hq⟩ := ih
    obtain ⟨n, hn, r, hr⟩ := circuit_fanout (liftInputs (p k) (Sigma.mk k)) q
    let out (ot : Sigma O) : O k ⊕ Sigma O := if h : ot.1 = k then .inl (h ▸ ot.2) else .inr ot
    refine ⟨n, ?_, ⟨r.program, fun ot => r.output (out ot)⟩, fun j hj x o => ?_⟩
    · rw [Finset.sum_insert hk]
      omega
    · change r.eval x (out ⟨j, o⟩) = _
      rw [hr]
      by_cases h : j = k
      · subst j
        simp [out, eval_liftInputs, Function.comp_def]
      · simpa [out, h] using hq j ((Finset.mem_insert.mp hj).resolve_left h) x o

end Semiring

variable [CommSemiring K]

private theorem eval_zero [Fintype I] {s : ℕ} (p : Circuit K I O s) (o : O) :
    p.eval (fun _ => 0) o = 0 := by
  rw [Circuit.eval_eq_mulVec]
  simp [Matrix.mulVec, dotProduct]

/-- Circuits on disjoint input and output sets realize the block direct sum. -/
theorem RealizableAtMost.fromBlocks [Fintype I] [Fintype J] {A : Matrix O I K} {B : Matrix P J K}
    {s t : ℕ} (hA : RealizableAtMost A s) (hB : RealizableAtMost B t) :
    RealizableAtMost (Matrix.fromBlocks A 0 0 B) (s+t) := by
  classical
  obtain ⟨s', hs, p, rfl⟩ := hA
  obtain ⟨t', ht, q, rfl⟩ := hB
  obtain ⟨n, hn, r, he⟩ := circuit_fanout
    (liftInputs p (Sum.inl : I → I ⊕ J)) (liftInputs q Sum.inr)
  refine ⟨n, by omega, r, ?_⟩
  ext o i
  unfold Circuit.matrix
  rw [he]
  cases o <;> cases i <;>
    simp [Matrix.fromBlocks, eval_liftInputs, Pi.single_apply, eval_zero] <;>
    congr 1 <;> funext u <;> simp [Pi.single_apply]

/-- Running circuits on disjoint blocks costs at most the sum of their gate counts. -/
theorem RealizableAtMost.blockDiagonal' [Fintype T] [DecidableEq T]
    {I O : T → Type*} [∀ k, Fintype (I k)] {M : ∀ k, Matrix (O k) (I k) K} {s : T → ℕ}
    (h : ∀ k, RealizableAtMost (M k) (s k)) :
    RealizableAtMost (Matrix.blockDiagonal' M) (∑ k, s k) := by
  classical
  choose m hm p hp using h
  obtain ⟨n, hn, r, hr⟩ := circuit_familyOn p Finset.univ
  refine ⟨n, hn.trans (Finset.sum_le_sum (fun k _ => hm k)), r, ?_⟩
  ext ⟨k, o⟩ ⟨j, i⟩
  by_cases hkj : k = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq, ← hp k]
    unfold Circuit.matrix
    rw [hr k (Finset.mem_univ k)]
    congr 1
    ext u
    simp [Pi.single_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hkj]
    unfold Circuit.matrix
    rw [hr k (Finset.mem_univ k), ← eval_zero (p k) o]
    congr 1
    ext u
    simp [hkj]

/-- A block diagonal family of equal-shaped matrices costs at most the sum of the block costs. -/
theorem RealizableAtMost.blockDiagonal_family [Fintype T] [DecidableEq T] [Fintype I]
    {M : T → Matrix O I K} {s : T → ℕ} (h : ∀ k, RealizableAtMost (M k) (s k)) :
    RealizableAtMost (Matrix.blockDiagonal M) (∑ k, s k) := by
  exact (RealizableAtMost.blockDiagonal' h).reindex
    ((Equiv.sigmaEquivProd T O).trans (Equiv.prodComm T O))
    ((Equiv.sigmaEquivProd T I).trans (Equiv.prodComm T I))

/-- Running one copy of a circuit on each block costs at most the number of
blocks times the number of gates in one copy. -/
theorem RealizableAtMost.blockDiagonal (T : Type*) [Fintype T] [DecidableEq T] [Fintype I]
    {M : Matrix O I K} {s : ℕ} (hM : RealizableAtMost M s) :
    RealizableAtMost (Matrix.blockDiagonal (fun _ : T => M)) (Fintype.card T * s) := by
  simpa using RealizableAtMost.blockDiagonal_family (fun _ : T => hM)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_LayerSynchronization
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Synchronized monomial and shear layers

Each step of a word reserves one monomial slot followed by one shear slot.
The unused slot is the identity. Disjoint parallel calls and tensor products
can therefore share a common depth, independently of the number of calls.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix
open scoped BigOperators Kronecker

theorem gridTensor_one {K ι : Type*} [CommSemiring K] [Fintype ι] {I : ι → Type*}
    [∀ i, DecidableEq (I i)] [DecidableEq (∀ i, I i)] :
    gridTensor (fun i => (1 : Matrix (I i) (I i) K)) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [gridTensor]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      contrapose! h
      exact funext h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem gridTensor_mul {K ι : Type*} [CommSemiring K] [Fintype ι] {I : ι → Type*}
    [∀ i, Fintype (I i)] [DecidableEq ι] (A B : ∀ i, Matrix (I i) (I i) K) :
    gridTensor (fun i => A i * B i) = gridTensor A * gridTensor B := by
  ext x y
  simp only [gridTensor, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FourierSectors
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier sectors in a heterogeneous tensor stage

Each factor acts on a disjoint union of active tuples and inactive singletons.
Choosing one part in each factor gives a sector of the full tensor product.
The algorithm runs one prime Fourier tensor circuit on each sector.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {R : Type*} [CommRing R]

variable {p : ℕ} {ζ : R} {ι : Type} [Fintype ι] {I : ι → Type}
    {A : ∀ i, Matrix (I i) (I i) R} (D : ∀ i, PrimeFourierSectors p ζ (A i))

private theorem digitTransform_cost (S : Type) [Fintype S] (p : ℕ) (ζ : R) :
    RealizableAtMost (digitTransform S p ζ) (complexity (primeTransform p (Fintype.card S) ζ)) := by
  let g := Fintype.equivFin S
  let f := g.symm.arrowCongr (Equiv.refl (Fin p))
  have h := (realizableAtMost_complexity (primeTransform p (Fintype.card S) ζ)).reindex f f
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext x y
  exact Fintype.prod_equiv g _ _ (fun i => by simp [f])

private theorem sectorEquiv_block [DecidableEq ι] :
    (gridTensor A).submatrix (sectorEquiv_p0 D) (sectorEquiv_p0 D) =
      Matrix.blockDiagonal' (fun b : Labels D => digitTransform (Digits D b) p ζ) := by
  ext ⟨b,x⟩ ⟨c,y⟩
  by_cases hbc : b = c
  · subst c
    rw [Matrix.blockDiagonal'_apply_eq]
    change (∏ i, A i ((D i).e ⟨b i, fun t => x ⟨i,t⟩⟩)
      ((D i).e ⟨b i, fun t => y ⟨i,t⟩⟩)) = ∏ i, ζ ^ ((x i).val * (y i).val)
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro i _
    exact (congrFun₂ (D i).block ⟨b i, fun t => x ⟨i,t⟩⟩ ⟨b i, fun t => y ⟨i,t⟩⟩).trans
      (Matrix.blockDiagonal'_apply_eq ..)
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hbc]
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ c i := not_forall.mp fun he => hbc (funext he)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact (congrFun₂ (D i).block ⟨b i, fun t => x ⟨i,t⟩⟩ ⟨c i, fun t => y ⟨i,t⟩⟩).trans
      (Matrix.blockDiagonal'_apply_ne _ _ _ hi)

include D in
/-- Summing the Fourier circuits on the heterogeneous sectors does not lose
a factor equal to the number of digit positions or the number of sectors. -/
theorem primeFourierSectors_grid_bound [DecidableEq ι] [∀ i, Fintype (I i)] {β C : ℝ}
    (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hcost : ∀ k ≤ Fintype.card ι, (complexity (primeTransform p k ζ) : ℝ) ≤
      C * (p : ℝ)^k * (1 + (k : ℝ))^β) :
    (complexity (gridTensor A) : ℝ) ≤
      C * (Fintype.card (∀ i, I i) : ℝ) * (1 + (Fintype.card ι : ℝ))^β := by
  classical
  let k (b : Labels D) := Fintype.card (Digits D b)
  have hk b : k b ≤ Fintype.card ι := by
    simpa [k, Digits, Fintype.card_sigma] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => (D i).one_digit (b i))
  have hvol : ∑ b : Labels D, (p : ℝ)^(k b) = Fintype.card (∀ i, I i) := by
    exact_mod_cast (by simpa [Fintype.card_sigma, k] using Fintype.card_congr (sectorEquiv_p0 D) :
      ∑ b : Labels D, p^(k b) = Fintype.card (∀ i, I i))
  have hblock := RealizableAtMost.blockDiagonal' (fun b : Labels D =>
    digitTransform_cost (Digits D b) p ζ)
  rw [← sectorEquiv_block D] at hblock
  have hsum : complexity (gridTensor A) ≤ ∑ b : Labels D, complexity (primeTransform p (k b) ζ) := by
    simpa [Matrix.submatrix_submatrix] using
      (complexity_le_iff _ _).mpr (hblock.submatrix (sectorEquiv_p0 D).symm (sectorEquiv_p0 D).symm.toEmbedding)
  calc
    _ ≤ ∑ b : Labels D, (complexity (primeTransform p (k b) ζ) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ b : Labels D, C * (p : ℝ)^(k b) * (1 + (Fintype.card ι : ℝ))^β := by
      apply Finset.sum_le_sum
      intro b _
      refine (hcost _ (hk b)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_left (hk b) 1) hβ
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hvol]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_SynchronizedKernel
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronizing local words over a coefficient ring

Each slot applies an arbitrary scaled permutation followed by either the
identity or a Fourier stage. Zero scalings are allowed so a singular diagonal
from elimination fits into the same word.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R] {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem kernelMonomial_one :
    kernelMonomial (Equiv.refl I) (fun _ => (1 : R)) = 1 := rfl

namespace KernelWord

theorem identity (p : ℕ) (ζ : R) (I : Type) [Fintype I] [DecidableEq I] :
    KernelWord p ζ 0 (1 : Matrix I I R) := rfl

theorem monomial (p : ℕ) (ζ : R) (e : Equiv.Perm I) (c : I → R) :
    KernelWord p ζ 1 (fun i j => if e i = j then c i else 0) :=
  ⟨e, c, 1, 1, Or.inl rfl, rfl, by simp only [one_mul, mul_one]; rfl⟩

theorem fourier {p : ℕ} {ζ : R} {A : Matrix I I R} (h : PrimeFourierSectors p ζ A) :
    KernelWord p ζ 1 A :=
  ⟨Equiv.refl _, fun _ => 1, A, 1, Or.inr ⟨h⟩, rfl, by simp [kernelMonomial_one]⟩

theorem diagonal (p : ℕ) (ζ : R) (c : I → R) : KernelWord p ζ 1 (Matrix.diagonal c) := by
  exact monomial p ζ (Equiv.refl _) c

theorem mul {p m n : ℕ} {ζ : R} {A B : Matrix I I R}
    (hA : KernelWord p ζ m A) (hB : KernelWord p ζ n B) :
    KernelWord p ζ (m+n) (A*B) := by
  induction m generalizing A with
  | zero => obtain rfl : A = 1 := hA; simpa using hB
  | succ m ih =>
    obtain ⟨e, c, F, P, hF, hP, rfl⟩ := hA
    rw [Nat.succ_add]
    exact ⟨e, c, F, P*B, hF, ih hP, Matrix.mul_assoc ..⟩

theorem pad {p m n : ℕ} {ζ : R} {A : Matrix I I R}
    (hA : KernelWord p ζ m A) (hle : m ≤ n) : KernelWord p ζ n A := by
  induction n, hle using Nat.le_induction with
  | base => exact hA
  | succ n _ ih =>
    exact ⟨Equiv.refl _, fun _ => 1, 1, A, Or.inl rfl, ih, by simp [kernelMonomial_one]⟩

private theorem listTransvections {p t : ℕ} {ζ : R} (L : List (Matrix.TransvectionStruct I R))
    (h : ∀ T ∈ L, KernelWord p ζ t T.toMatrix) :
    KernelWord p ζ (t * L.length) (L.map Matrix.TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil => simp; exact KernelWord.identity p ζ I
  | cons a L ih =>
    simp only [List.length_cons, Nat.mul_succ, List.map_cons, List.prod_cons]
    rw [Nat.add_comm]
    exact (h a (by simp)).mul (ih fun T hT => h T (by simp [hT]))

/-- Compiling a diagonal factorization costs one slot plus the total number
of transvections times their common word length. -/
theorem of_factorization {p t b : ℕ} {ζ : R} {A : Matrix I I R}
    (L L' : List (Matrix.TransvectionStruct I R)) (D : I → R)
    (hb : L.length + L'.length ≤ b)
    (hf : A = (L.map Matrix.TransvectionStruct.toMatrix).prod *
      Matrix.diagonal D * (L'.map Matrix.TransvectionStruct.toMatrix).prod)
    (hL : ∀ T ∈ L, KernelWord p ζ t T.toMatrix)
    (hL' : ∀ T ∈ L', KernelWord p ζ t T.toMatrix) : KernelWord p ζ (t * b + 1) A := by
  rw [hf]
  apply (((listTransvections L hL).mul (diagonal p ζ D)).mul (listTransvections L' hL')).pad
  have := Nat.mul_le_mul_left t hb
  rw [Nat.mul_add] at this
  omega

end KernelWord

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_BinaryTensorLocal
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronized local words for the protected binary shear -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R]

/-- Count every diagonal and every forward kernel call as a separate slot. -/
theorem ForwardBinaryWord.toKernelWord {p n : ℕ} {z : R} {C A : Matrix (Fin 2) (Fin 2) R}
    (hw : ForwardBinaryWord C n A) (hC : PrimeFourierSectors p z C) :
    KernelWord p z (2*n+1) A := by
  induction hw with
  | diagonal u v => exact KernelWord.diagonal p z ![(u : R), (v : R)]
  | @step n A u v _ ih =>
    have hd := KernelWord.diagonal p z ![(u : R), (v : R)]
    rw [show 2 * (n + 1) + 1 = 1 + 1 + (2*n+1) by omega]
    exact (hd.mul (KernelWord.fourier hC)).mul ih

private theorem hadamard_transvection_of_word {n : ℕ} {c : R}
    (hw : ForwardBinaryWord (compilerHadamard R) n !![1, c; 0, 1]) :
    KernelWord 2 (-1 : R) (2*n+1) (transvection (0 : Fin 2) 1 c) := by
  have hH : compilerHadamard R = dftMatrix 2 (-1 : R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> (first | (simp [compilerHadamard, dftMatrix]; all_goals first | (norm_num [compilerHadamard, dftMatrix]; done) | rfl | decide) | (norm_num [compilerHadamard, dftMatrix]; done) | norm_num [compilerHadamard, dftMatrix])
  have hC : PrimeFourierSectors 2 (-1 : R) (compilerHadamard R) :=
    hH ▸ PrimeFourierSectors.full 2 (-1 : R)
  have ht : transvection (0 : Fin 2) 1 c = !![1, c; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [transvection, Matrix.single]
  rw [ht]
  exact hw.toKernelWord hC

/-- Unit coefficients use three Fourier calls interleaved with four diagonal slots. -/
theorem protectedHadamard_unitTransvection_kernelWord [IsDomain R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 8) (h₂ : IsUnit (2 : R)) (c : Rˣ) :
    KernelWord 2 (-1 : R) 7 (transvection (0 : Fin 2) 1 (c : R)) :=
  hadamard_transvection_of_word (protectedHadamard_unitShear_word hζ h₂ c)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_SemilocalPivot
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unit pivots over a semilocal ring

Simultaneous lifting from the residue fields gives a unit pivot in any unimodular
column. If the residue fields have a common third element distinct from zero and
one, every shear coefficient splits as a sum of two units.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R]

private theorem lift_maximal_residues [Finite (MaximalSpectrum R)]
    (r : (m : MaximalSpectrum R) → R ⧸ m.asIdeal) :
    ∃ t : R, ∀ m, Ideal.Quotient.mk m.asIdeal t = r m :=
  Ideal.pi_quotient_surjective
    (fun _ _ h => Ideal.isCoprime_of_isMaximal (fun e => h (MaximalSpectrum.ext e))) r

private theorem unit_of_nonzero_maximal_residues (x : R)
    (hx : ∀ m : MaximalSpectrum R, Ideal.Quotient.mk m.asIdeal x ≠ 0) : IsUnit x := by
  by_contra h
  obtain ⟨I, hI, hxI⟩ := exists_max_ideal_of_mem_nonunits h
  exact hx ⟨I, hI⟩ (Ideal.Quotient.eq_zero_iff_mem.mpr hxI)

/-- Either `1` or `b` can be used for the first summand in each residue field. -/
theorem exists_unit_split_of_third_residue [Finite (MaximalSpectrum R)] {b : R}
    (hb : IsUnit b) (hb1 : IsUnit (b-1)) (μ : R) :
    ∃ t : R, IsUnit t ∧ IsUnit (μ-t) := by
  classical
  let π (m : MaximalSpectrum R) := Ideal.Quotient.mk m.asIdeal
  let r (m : MaximalSpectrum R) : R ⧸ m.asIdeal := if π m μ = 1 then π m b else 1
  obtain ⟨t, ht⟩ := lift_maximal_residues r
  refine ⟨t, unit_of_nonzero_maximal_residues t (fun m => ?_),
    unit_of_nonzero_maximal_residues _ (fun m => ?_)⟩
  · rw [ht m]
    by_cases h : π m μ = 1 <;> simp [r, h, (hb.map (π m)).ne_zero]
  · change π m (μ - t) ≠ 0
    rw [map_sub, show π m t = r m from ht m]
    by_cases h : π m μ = 1
    · have hne : π m b ≠ 1 := by simpa [sub_ne_zero] using (hb1.map (π m)).ne_zero
      simp [r, h, sub_ne_zero, Ne.symm hne]
    · simp [r, h, sub_ne_zero]

/-- A primitive ninth root supplies a common third element whenever nine is
invertible, including over a domain with residue characteristic two. -/
theorem exists_unit_split_of_ninth_root [Finite (MaximalSpectrum R)] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ 9) (hn : IsUnit (9 : R)) (μ : R) :
    ∃ t : R, IsUnit t ∧ IsUnit (μ-t) := by
  have hsub : IsUnit (ζ - 1) := by
    simpa only [pow_one, neg_sub] using
      (newtonFactor_isUnit hζ hn (j := 1) (by decide) (by decide)).neg
  exact exists_unit_split_of_third_residue (hζ.isUnit (by decide)) hsub μ

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_RingTernaryWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ternary Fourier words over a protected coefficient ring

Each monomial layer is an invertible scaled permutation. Both monomial and
Fourier layers count towards the length, which also bounds the number of
Fourier calls after any specialization to a field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R]

variable {ζ : R}

theorem RingTernaryWord.diagonal (c : Fin 3 → Rˣ) :
    RingTernaryWord ζ 1 (Matrix.diagonal (fun i => (c i : R))) := by
  exact RingTernaryWord.monomial (ζ := ζ) (Equiv.refl _) c

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TernaryCycleFourier
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three-cycle and its inverse as ternary Fourier words

With the forward cycle sending coordinate zero to coordinate one, Fourier
transformation diagonalizes `I + aP` with eigenvalues `1+a`, `1+aζ` and
`1+aζ²`. Each is a unit whenever their product `1+a³` is a unit. Both
matrix words use two forward Fourier slots and two unit monomial slots.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R]

theorem ternaryCycleSum_mul_inv (a t : R) (ht : (1+a^3)*t=1) :
    ternaryCycleSum a * ternaryCycleInv a t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ternaryCycleSum, ternaryCycleInv, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply] <;> first | ring1 | linear_combination ht

private theorem fourier_explicit (ζ : R) (hζ : ζ^2+ζ+1=0) :
    ringTernaryDFT ζ = !![1, 1, 1; 1, ζ, ζ^2; 1, ζ^2, ζ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ringTernaryDFT]
  linear_combination (ζ^2-ζ)*hζ

private theorem fourier_intertwines (ζ a : R) (hζ : ζ^2+ζ+1=0) :
    ringTernaryDFT ζ * ternaryCycleSum a = diagonal (eigenvalues ζ a) * ringTernaryDFT ζ := by
  rw [fourier_explicit ζ hζ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ternaryCycleSum, eigenvalues, Matrix.diagonal_mul, Matrix.mul_apply,
      Fin.sum_univ_three] <;>
    first | ring1 | linear_combination -a*(ζ-1)*hζ | linear_combination -a*ζ*(ζ-1)*hζ

private theorem eigenvalues_units (ζ a : R) (hζ : ζ^2+ζ+1=0) (ha : IsUnit (1+a^3)) :
    ∀ i, IsUnit (eigenvalues ζ a i) := by
  have hprod : ((1+a)*(1+a*ζ))*(1+a*ζ^2)=1+a^3 := by
    linear_combination (a+a^2*ζ+a^3*(ζ-1))*hζ
  rw [← hprod] at ha
  obtain ⟨h01,h2⟩ := IsUnit.mul_iff.mp ha
  obtain ⟨h0,h1⟩ := IsUnit.mul_iff.mp h01
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem reverseScale_fourier_inv (ζ t : R) (hζ : ζ^2+ζ+1=0) (ht : 3*t=1) :
    (reverseScale t * ringTernaryDFT ζ) * ringTernaryDFT ζ = 1 := by
  rw [fourier_explicit ζ hζ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reverseScale, Equiv.swap_apply_def, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply] <;>
    first | linear_combination ht | linear_combination t*hζ |
      linear_combination ht + 2*t*(ζ-1)*hζ | linear_combination t*(ζ^2-ζ+1)*hζ

private theorem reverseScale_word (ζ : R) (t : Rˣ) :
    RingTernaryWord ζ 1 (reverseScale (t : R)) :=
  .monomial (Equiv.swap 1 2) (fun _ => t)

/-- The four-slot Fourier word for the forward cycle sum. -/
theorem ringTernaryWord_cycleSum (ζ a : R) (hζ : ζ^2+ζ+1=0) (h3 : IsUnit (3:R))
    (ha : IsUnit (1+a^3)) : RingTernaryWord ζ 4 (ternaryCycleSum a) := by
  let t := h3.unit⁻¹
  have ht : 3*(t:R)=1 := h3.unit.mul_inv
  let u := fun i => (eigenvalues_units ζ a hζ ha i).unit
  have hu : (fun i => (u i : R)) = eigenvalues ζ a := funext fun _ => IsUnit.unit_spec _
  have hD := reverseScale_fourier_inv ζ t hζ ht
  have hm := (reverseScale_word ζ t).mul (.fourier (ζ := ζ))
  have hw := hm.mul ((RingTernaryWord.diagonal (ζ := ζ) u).mul .fourier)
  rw [hu, ← fourier_intertwines ζ a hζ, ← Matrix.mul_assoc, hD, one_mul] at hw
  exact hw

/-- Inverting the three diagonal eigenvalues gives the four-slot word for the
signed inverse, still using only forward ternary kernels. -/
theorem ringTernaryWord_cycleInv (ζ a t : R) (hζ : ζ^2+ζ+1=0) (h3 : IsUnit (3:R))
    (ht : (1+a^3)*t=1) : RingTernaryWord ζ 4 (ternaryCycleInv a t) := by
  let s := h3.unit⁻¹
  have hs : 3*(s:R)=1 := h3.unit.mul_inv
  have ha : IsUnit (1+a^3) := isUnit_iff_exists_inv.mpr ⟨t, ht⟩
  let u := fun i => (eigenvalues_units ζ a hζ ha i).unit
  let E := diagonal (fun i => ((u i)⁻¹ : Rˣ).val)
  have hu : E * diagonal (eigenvalues ζ a) = 1 := by
    rw [show eigenvalues ζ a = fun i => (u i : R) from funext fun _ => (IsUnit.unit_spec _).symm]
    simp [E, diagonal_mul_diagonal]
  have hEF : (E * ringTernaryDFT ζ) * ternaryCycleSum a = ringTernaryDFT ζ := by
    rw [Matrix.mul_assoc, fourier_intertwines ζ a hζ, ← Matrix.mul_assoc, hu, one_mul]
  have hEF' : E * ringTernaryDFT ζ = ringTernaryDFT ζ * ternaryCycleInv a t := by
    calc
      _ = (E * ringTernaryDFT ζ) * (ternaryCycleSum a * ternaryCycleInv a t) := by
        rw [ternaryCycleSum_mul_inv a t ht, mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hEF]
  have hD := reverseScale_fourier_inv ζ s hζ hs
  have hm := (reverseScale_word ζ s).mul (.fourier (ζ := ζ))
  have hw := hm.mul ((RingTernaryWord.diagonal (ζ := ζ) fun i => (u i)⁻¹).mul .fourier)
  change RingTernaryWord ζ 4 ((reverseScale (s:R) * ringTernaryDFT ζ) * (E * ringTernaryDFT ζ)) at hw
  rw [hEF', ← Matrix.mul_assoc, hD, one_mul] at hw
  exact hw

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TernaryCycleUnits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unit pivots in the ternary shear compiler

The matrices attached to the three-cycle use the parameters `a` and `a²`.
Their determinants and the difference of their cubed parameters are invertible
when `a` is a ninth root of unity of exact order nine in every residue field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R] {a ω : R}

/-- The cubic cyclotomic relation gives a cube root of unity in any ring. -/
theorem ternaryOmega_pow_three (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

/-- The Fourier phase and its difference from one are units when three is invertible. -/
theorem ternaryOmegaUnits (hω : ω ^ 2 + ω + 1 = 0) (h₃ : IsUnit (3 : R)) :
    IsUnit ω ∧ IsUnit (ω - 1) := by
  refine ⟨(isUnit_pow_iff (by decide : 3 ≠ 0)).mp ?_, isUnit_of_dvd_unit ?_ h₃⟩
  · rw [ternaryOmega_pow_three hω]
    exact isUnit_one
  · exact ⟨-(ω + 2), by linear_combination hω⟩

/-- Invertibility of the ninth-root parameters follows from a single unit difference. -/
theorem ternaryCycleUnits_of_cube_sub_one (ha : a ^ 9 = 1) (hsub : IsUnit (a ^ 3 - 1)) :
    IsUnit a ∧ IsUnit (a ^ 3 - 1) ∧ IsUnit (a ^ 6 - a ^ 3) ∧
      IsUnit (1 + a ^ 3) ∧ IsUnit (1 + a ^ 6) := by
  have hu : IsUnit a := (isUnit_pow_iff (by decide : 9 ≠ 0)).mp (ha ▸ isUnit_one)
  have hs : 1 + a ^ 3 + a ^ 6 = 0 := by
    apply hsub.mul_left_cancel
    linear_combination ha
  have hd : a ^ 6 - a ^ 3 = a ^ 3 * (a ^ 3 - 1) := by ring
  have h₁ : 1 + a ^ 3 = -(a ^ 6) := by linear_combination hs
  have h₂ : 1 + a ^ 6 = -(a ^ 3) := by linear_combination hs
  exact ⟨hu, hsub, hd ▸ (hu.pow 3).mul hsub, h₁ ▸ (hu.pow 6).neg, h₂ ▸ (hu.pow 3).neg⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TernaryShearIsolation
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A unit shear on three coordinates

Changing one entry of a weighted cycle, then multiplying by the inverse of
the original cycle, changes only the first row. Two diagonal conjugates
cancel the spectator coefficient and leave a unit coefficient on port one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R] {ζ : R}

private theorem conjugateWord {A B : Matrix (Fin 3) (Fin 3) R} {n : ℕ}
    (hA : RingTernaryWord ζ n A) (d : Fin 3 → Rˣ)
    (h : unitDiag d * A = B * unitDiag d) : RingTernaryWord ζ (1 + n + 1) B := by
  have hd : unitDiag d * unitDiag (fun i => (d i)⁻¹) = 1 := by
    simp [unitDiag]
  have hw := ((RingTernaryWord.diagonal (ζ := ζ) d).mul hA).mul
    (RingTernaryWord.diagonal (fun i => (d i)⁻¹))
  change RingTernaryWord ζ _ ((unitDiag d * A) * unitDiag _) at hw
  rwa [h, Matrix.mul_assoc, hd, Matrix.mul_one] at hw

private theorem changedCycleWord {a : R} (ha : IsUnit a)
    (h : RingTernaryWord ζ 4 (ternaryCycleSum (a^2))) :
    RingTernaryWord ζ 6 (changedCycle a) := by
  obtain ⟨u, rfl⟩ := ha
  apply conjugateWord h ![u^2, u, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unitDiag, changedCycle, ternaryCycleSum] <;> ring

private theorem normalizeRow {a t : R} (ht : (1 + a^3) * t = 1) (v : Rˣ)
    (hv : (v : R) * ((1 + a^6) * t) = 1)
    (hS : RingTernaryWord ζ 6 (changedCycle a))
    (hI : RingTernaryWord ζ 4 (ternaryCycleInv a t)) :
    RingTernaryWord ζ 11 (rowUpdate ((v : R) * (a^2-a^5) * t) ((v : R) * (a^4-a) * t)) := by
  let d : Fin 3 → Rˣ := ![v, 1, 1]
  have he : unitDiag d * (changedCycle a * ternaryCycleInv a t) =
      rowUpdate ((v : R) * (a^2-a^5) * t) ((v : R) * (a^4-a) * t) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [unitDiag, diagonal_mul] <;>
      norm_num [d, changedCycle, ternaryCycleInv, rowUpdate, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | linear_combination hv | linear_combination ht | ring
  rw [← he]
  exact (RingTernaryWord.diagonal d).mul (hS.mul hI)

private theorem isolateRow {x y : R} (hxy : RingTernaryWord ζ 11 (rowUpdate x y))
    (z : Rˣ) : RingTernaryWord ζ 26 (rowUpdate (((z : R) - 1) * x) 0) := by
  have h₁ : RingTernaryWord ζ 13 (rowUpdate ((z : R) * x) y) := by
    apply conjugateWord hxy ![z, 1, z]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [unitDiag, rowUpdate]
    ring
  have h₂ : RingTernaryWord ζ 13 (rowUpdate (-x) (-y)) := by
    apply conjugateWord hxy ![-1, 1, 1]
    ext i j
    fin_cases i <;> fin_cases j <;> (first | (simp [unitDiag, rowUpdate]; all_goals first | (norm_num [unitDiag, rowUpdate]; done) | rfl | decide) | (norm_num [unitDiag, rowUpdate]; done) | norm_num [unitDiag, rowUpdate])
  have he : rowUpdate ((z : R) * x) y * rowUpdate (-x) (-y) = rowUpdate (((z : R)-1)*x) 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rowUpdate, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [← he]
  exact h₁.mul h₂

private theorem prescribeShear {c : R} (hc : IsUnit c) (s : Rˣ)
    (h : RingTernaryWord ζ 26 (rowUpdate c 0)) :
    RingTernaryWord ζ 28 (Matrix.transvection (0 : Fin 3) 1 (s : R)) := by
  obtain ⟨u, rfl⟩ := hc
  apply conjugateWord h ![s * u⁻¹, 1, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (first | (simp [unitDiag, rowUpdate, Matrix.transvection, Matrix.single_apply, Matrix.one_apply, mul_assoc]; all_goals first | (norm_num [unitDiag, rowUpdate, Matrix.transvection, Matrix.single_apply, Matrix.one_apply, mul_assoc]; done) | rfl | decide) | (norm_num [unitDiag, rowUpdate, Matrix.transvection, Matrix.single_apply, Matrix.one_apply, mul_assoc]; done) | norm_num [unitDiag, rowUpdate, Matrix.transvection, Matrix.single_apply, Matrix.one_apply, mul_assoc])

/-- A prescribed unit shear uses twenty-eight monomial and forward ternary
Fourier slots, leaving the arbitrary contents of port two untouched. -/
theorem ringTernaryWord_unitShear (ζ a : R) (hζ : ζ^2 + ζ + 1 = 0)
    (h3 : IsUnit (3 : R)) (ha9 : a^9 = 1) (ha3 : IsUnit (a^3 - 1)) (s : Rˣ) :
    RingTernaryWord ζ 28 (Matrix.transvection (0 : Fin 3) 1 (s : R)) := by
  obtain ⟨ha, _, _, hA, hB⟩ := ternaryCycleUnits_of_cube_sub_one ha9 ha3
  obtain ⟨z, hz⟩ := (ternaryOmegaUnits hζ h3).1
  have hz₁ : IsUnit ((z : R) - 1) := hz ▸ (ternaryOmegaUnits hζ h3).2
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  let t : R := (↑(A⁻¹) : R)
  let v : Rˣ := A * B⁻¹
  have ht : (1 + a^3) * t = 1 := by rw [← hA]; exact A.mul_inv
  have hv : (v : R) * ((1 + a^6) * t) = 1 := by
    rw [← hB]
    simp [t, v, mul_assoc]
  have hwS := changedCycleWord ha (ringTernaryWord_cycleSum ζ (a^2) hζ h3
    (by simpa only [← pow_mul] using (hB ▸ B.isUnit)))
  have hwI := ringTernaryWord_cycleInv ζ a t hζ h3 ht
  have hx : IsUnit (a^2 - a^5) := by
    rw [show a^2 - a^5 = -(a^2 * (a^3-1)) by ring]
    exact ((ha.pow 2).mul ha3).neg
  apply prescribeShear _ s (isolateRow (normalizeRow ht v hv hwS hwI) z)
  exact hz₁.mul ((v.isUnit.mul hx).mul A⁻¹.isUnit)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_LocalKernelEmbedding
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local Fourier words on selected registers

A local word can act on chosen registers of any larger array while preserving the
contents of its other registers. Neither relabeling nor adjoining identity wires
increases its synchronized slot count.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  [DecidableEq J] {p n : ℕ} {ζ s : R}

omit [Fintype I] [Fintype J] in
private theorem reindex_kernelMonomial (e : I ≃ J) (q : Equiv.Perm I) (c : I → R) :
    (kernelMonomial q c).submatrix e.symm e.symm =
      kernelMonomial ((e.symm.trans q).trans e) (c ∘ e.symm) := by
  ext i j
  simp [kernelMonomial, submatrix, e.eq_symm_apply]
  split <;> simp_all

/-- Transport every synchronized word slot through the same coordinate bijection. -/
theorem KernelWord.relabel {A : Matrix I I R} (hA : KernelWord p ζ n A) (e : I ≃ J) :
    KernelWord p ζ n (A.submatrix e.symm e.symm) := by
  induction n generalizing A with
  | zero =>
    obtain rfl : A = 1 := hA
    exact Matrix.submatrix_one_equiv e.symm
  | succ n ih =>
    obtain ⟨q, c, F, P, hF, hP, rfl⟩ := hA
    refine ⟨(e.symm.trans q).trans e, c ∘ e.symm, F.submatrix e.symm e.symm, _, ?_, ih hP, ?_⟩
    · rcases hF with rfl | h
      · exact Or.inl (Matrix.submatrix_one_equiv e.symm)
      · exact Or.inr ⟨h.some.reindex e⟩
    · rw [← reindex_kernelMonomial]
      simp only [Matrix.submatrix_mul_equiv]

omit [Fintype I] [Fintype J] in
private theorem addIdentity_kernelMonomial (q : Equiv.Perm I) (c : I → R) :
    fromBlocks (kernelMonomial q c) 0 0 (1 : Matrix J J R) =
      kernelMonomial (q.sumCongr (Equiv.refl J)) (Sum.elim c fun _ => 1) := by
  ext (i | i) (j | j) <;> simp [fromBlocks, kernelMonomial, Matrix.one_apply]

/-- Adjoin any number of occupied identity wires without using an additional slot. -/
theorem KernelWord.addIdentity {A : Matrix I I R} (hA : KernelWord p ζ n A) (J : Type)
    [Fintype J] [DecidableEq J] :
    KernelWord p ζ n (fromBlocks A 0 0 (1 : Matrix J J R)) := by
  induction n generalizing A with
  | zero =>
    obtain rfl : A = 1 := hA
    exact fromBlocks_one
  | succ n ih =>
    obtain ⟨q, c, F, P, hF, hP, rfl⟩ := hA
    refine ⟨q.sumCongr (Equiv.refl J), Sum.elim c (fun _ => 1), fromBlocks F 0 0 1,
      _, ?_, ih hP, ?_⟩
    · rcases hF with rfl | h
      · exact Or.inl fromBlocks_one
      · exact Or.inr ⟨h.some.addIdentity J⟩
    · rw [← addIdentity_kernelMonomial]
      simp [fromBlocks_multiply]

private theorem exists_equiv_inl_pair {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (hc : Fintype.card I ≤ Fintype.card J) {a b : I} {u v : J} (hab : a ≠ b) (huv : u ≠ v) :
    ∃ e : I ⊕ Fin (Fintype.card J - Fintype.card I) ≃ J,
      e (.inl a) = u ∧ e (.inl b) = v := by
  let e : I ⊕ Fin (Fintype.card J - Fintype.card I) ≃ J :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  let f := e.trans (Equiv.swap (e (.inl a)) u)
  have hfa : f (.inl a) = u := by simp [f]
  have hne : u ≠ f (.inl b) := by
    rw [← hfa]
    exact f.injective.ne (fun h => hab (Sum.inl.inj h))
  exact ⟨f.trans (Equiv.swap (f (.inl b)) v),
    by simpa [hfa] using Equiv.swap_apply_of_ne_of_ne hne huv, by simp⟩

/-- A word that adds register `b` into `a` with coefficient `s` can implement
the same transvection on any ordered pair of distinct registers in a larger array. -/
theorem KernelWord.transvection_of_card_le {a b : I}
    (h : KernelWord p ζ n (transvection a b s)) (hab : a ≠ b)
    {u v : J} (huv : u ≠ v) (hc : Fintype.card I ≤ Fintype.card J) :
    KernelWord p ζ n (transvection u v s) := by
  let D := Fin (Fintype.card J - Fintype.card I)
  obtain ⟨e, heu, hev⟩ := exists_equiv_inl_pair hc hab huv
  have hpad : fromBlocks (transvection a b s) 0 0 (1 : Matrix D D R) =
      transvection (Sum.inl a) (Sum.inl b) s := by
    ext (i | i) (j | j) <;> simp [fromBlocks, transvection, Matrix.one_apply, Matrix.single_apply]
  have hw := (h.addIdentity D).relabel e
  rw [hpad] at hw
  simpa [transvection, Matrix.submatrix_add, Matrix.submatrix_one_equiv, heu, hev] using hw

/-- A ternary word embeds slot for slot in the common synchronized word format. -/
theorem RingTernaryWord.kernelWord {A : Matrix (Fin 3) (Fin 3) R}
    (h : RingTernaryWord ζ n A) : KernelWord 3 ζ n A := by
  induction h with
  | id => exact KernelWord.identity 3 ζ (Fin 3)
  | monomial q c => exact KernelWord.monomial 3 ζ q (fun i => c i)
  | fourier => exact KernelWord.fourier (PrimeFourierSectors.full 3 ζ)
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedRationals
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rationals with protected denominators

For a finite family of primes, the protected ring consists of the rationals
whose reduced denominator is coprime to every member. It contains the dyadic
rationals when all protected primes are odd. A maximal ideal is determined by
the characteristic of its residue field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {L : Finset ℕ}

/-- The integer numerator determines membership in a maximal ideal. -/
theorem mem_maximalIdeal_protectedRationals (M : MaximalSpectrum (protectedRationals L))
    (x : protectedRationals L) :
    x ∈ M.asIdeal ↔ (ringChar ((protectedRationals L) ⧸ M.asIdeal) : ℤ) ∣ (x : ℚ).num := by
  let K := protectedRationals L ⧸ M.asIdeal
  let : Field K := Ideal.Quotient.field _
  let π := Ideal.Quotient.mk M.asIdeal
  have he : x * ((x : ℚ).den : protectedRationals L) = ((x : ℚ).num : protectedRationals L) :=
    Subtype.ext (Rat.mul_den_eq_num x.val)
  have hden : (π ((x : ℚ).den : protectedRationals L)) ≠ 0 :=
    ((isUnit_natCast_protectedRationals (Rat.den_ne_zero _) x.property).map π).ne_zero
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← CharP.intCast_eq_zero_iff K, ← map_intCast π,
    ← he, map_mul, mul_eq_zero, or_iff_left hden]

/-- The residue characteristic is zero or one of the protected primes. -/
theorem residueChar_mem_protectedRationals (hL : ∀ p ∈ L, Nat.Prime p)
    (M : MaximalSpectrum (protectedRationals L)) :
    ringChar (protectedRationals L ⧸ M.asIdeal) ∈ insert 0 L := by
  let K := protectedRationals L ⧸ M.asIdeal
  let : Field K := Ideal.Quotient.field _
  let p := ringChar K
  change p ∈ insert 0 L
  rcases CharP.char_is_prime_or_zero K p with hprime | hp
  · apply Finset.mem_insert_of_mem
    by_contra h
    have hu : IsUnit (p : protectedRationals L) :=
      isUnit_natCast_protectedRationals hprime.ne_zero fun q hq =>
        (Nat.coprime_primes (hL q hq) hprime).mpr (fun he => h (he ▸ hq))
    have hz := (hu.map (Ideal.Quotient.mk M.asIdeal)).ne_zero
    apply hz
    simp [p, K]
  · simp [hp]

/-- Distinct maximal ideals have distinct residue characteristics. -/
theorem residueChar_injective_protectedRationals :
    Function.Injective (fun M : MaximalSpectrum (protectedRationals L) =>
      ringChar (protectedRationals L ⧸ M.asIdeal)) := by
  intro M N hc
  apply MaximalSpectrum.ext
  ext x
  exact (mem_maximalIdeal_protectedRationals M x).trans
    ((congrArg (fun i : ℕ => (i : ℤ) ∣ (x : ℚ).num) hc).to_iff.trans
      (mem_maximalIdeal_protectedRationals N x).symm)

/-- The protected ring has finitely many maximal ideals, including for empty `L`. -/
theorem finite_maximalSpectrum_protectedRationals (hL : ∀ p ∈ L, Nat.Prime p) :
    Finite (MaximalSpectrum (protectedRationals L)) := by
  let f : MaximalSpectrum (protectedRationals L) → ↥(insert 0 L) :=
    fun M => ⟨_, residueChar_mem_protectedRationals hL M⟩
  exact Finite.of_injective f (fun _ _ h => residueChar_injective_protectedRationals
    (congrArg Subtype.val h))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_BoundedEliminationContent
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive part of an integral matrix

The ideal of entries of a nonzero matrix over a PID has a generator. Dividing
out this common factor leaves entries which generate the unit ideal. -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Divide a finite nonzero matrix over a PID by a generator of its ideal of entries. -/
theorem exists_primitive_matrix_part {R I J : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Fintype I] [Fintype J] (M : Matrix I J R) (hM : M ≠ 0) :
    ∃ (a : R) (N : Matrix I J R), M = a • N ∧
      Ideal.span (Set.range (fun ij : I × J => N ij.1 ij.2)) = ⊤ := by
  classical
  let f (ij : I × J) := M ij.1 ij.2
  let K := Ideal.span (Set.range f)
  let a := Submodule.IsPrincipal.generator K
  have hd (ij : I × J) : a ∣ f ij :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd K).mp (Ideal.subset_span ⟨ij, rfl⟩)
  choose q hq using hd
  let N : Matrix I J R := fun i j => q (i, j)
  have he : M = a • N := Matrix.ext fun i j => hq (i,j)
  have ha : a ≠ 0 := by
    intro h
    exact hM (by simpa [h] using he)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (Submodule.IsPrincipal.generator_mem K)
  refine ⟨a, N, he, (Ideal.eq_top_iff_one _).mpr (Ideal.mem_span_range_iff_exists_fun.mpr ⟨c, ?_⟩)⟩
  apply mul_left_cancel₀ ha
  rw [mul_one, Finset.mul_sum]
  calc
    _ = ∑ i, c i * f i := Finset.sum_congr rfl fun i _ => by rw [hq i]; dsimp [N] <;> ring
    _ = a := hc

/-- An ideal of protected rationals is generated by the generator of its
contraction to the integers. Each reduced denominator is a unit. -/
theorem isPrincipalIdealRing_protectedRationals (L : Finset ℕ) :
    IsPrincipalIdealRing (protectedRationals L) where
  principal I := by
    let A := protectedRationals L
    let J := I.comap (Int.castRingHom A)
    let z := Submodule.IsPrincipal.generator J
    have hz : (z : A) ∈ I := Submodule.IsPrincipal.generator_mem J
    refine ⟨(z : A), le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hz)⟩
    have hx' : x * ((x : ℚ).den : A) = ((x : ℚ).num : A) :=
      Subtype.ext (Rat.mul_den_eq_num x.val)
    have hnum : (x : ℚ).num ∈ J := by
      change ((x : ℚ).num : A) ∈ I
      rw [← hx']
      exact I.mul_mem_right _ hx
    obtain ⟨k, hk⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp hnum
    apply ((Ideal.span {(z : A)}).mul_unit_mem_iff_mem
      (isUnit_natCast_protectedRationals (Rat.den_ne_zero _) x.property)).mp
    rw [hx', Ideal.mem_span_singleton, hk, Int.cast_mul]
    exact dvd_mul_right ..

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_BoundedEliminationInduction
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Counting transvections in block elimination

Isolating a final coordinate with at most four transvections per remaining
coordinate gives a quadratic bound on the full diagonal factorization.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Matrix.TransvectionStruct

variable {R : Type*} [CommRing R]

private theorem boundedReduction_reindex {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (M : Matrix I I R) {bound : ℕ}
    (h : BoundedDiagonalReduction (reindexAlgEquiv R _ e M) bound) :
    BoundedDiagonalReduction M bound := by
  obtain ⟨L, L', D, hlen, hD⟩ := h
  refine ⟨L.map (reindexEquiv e.symm), L'.map (reindexEquiv e.symm), D ∘ e, by simpa, ?_⟩
  have he : M = reindexAlgEquiv R _ e.symm (reindexAlgEquiv R _ e M) := by simp
  rw [he]
  simp_rw [List.map_map, toMatrix_reindexEquiv_prod, ← map_mul, hD]
  simp

private theorem boundedReduction_block {n b : ℕ}
    (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R)
    (L L' : List (TransvectionStruct (Fin n ⊕ Unit) R))
    (h : IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (L'.map toMatrix).prod))
    (ih : ∀ N : Matrix (Fin n) (Fin n) R, BoundedDiagonalReduction N b) :
    BoundedDiagonalReduction M (b + (L.length + L'.length)) := by
  let N := (L.map toMatrix).prod * M * (L'.map toMatrix).prod
  obtain ⟨A, B, D, hab, hD⟩ := ih (toBlocks₁₁ N)
  let c := N (.inr ()) (.inr ())
  refine ⟨A.map (sumInl Unit) ++ L, L' ++ B.map (sumInl Unit),
    Sum.elim D (fun _ => c), ?_, ?_⟩
  · simp only [List.length_append, List.length_map]
    omega
  · suffices (A.map (toMatrix ∘ sumInl Unit)).prod * N *
        (B.map (toMatrix ∘ sumInl Unit)).prod = diagonal (Sum.elim D fun _ => c) by
      simpa [N, Matrix.mul_assoc] using this
    have hN : N = fromBlocks (toBlocks₁₁ N) 0 0 (diagonal fun _ => c) := by
      conv_lhs => rw [← fromBlocks_toBlocks N, h.1, h.2]
      rfl
    conv_lhs => rw [hN]
    simp [hD]

/-- A uniform bound of `4 * n` on isolating the last block in dimension `n + 1`
gives a diagonal factorization by at most twice the square of the dimension
many elementary shears. -/
theorem exists_bounded_diagonal_shear_factorization_of_block_step
    (step : ∀ (n : ℕ) (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R),
      ∃ L L' : List (TransvectionStruct (Fin n ⊕ Unit) R), L.length + L'.length ≤ 4 * n ∧
        IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (L'.map toMatrix).prod))
    {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I R) :
    ∃ (L L' : List (TransvectionStruct I R)) (D : I → R),
      L.length + L'.length ≤ 2 * (Fintype.card I) ^ 2 ∧
      M = (L.map toMatrix).prod * diagonal D * (L'.map toMatrix).prod := by
  have reduce (k : ℕ) (N : Matrix (Fin k) (Fin k) R) : BoundedDiagonalReduction N (2 * k ^ 2) := by
    induction k with
    | zero => exact ⟨[], [], fun _ => 0, by simp, Matrix.ext fun i => i.elim0⟩
    | succ n ih =>
      let e : Fin (n + 1) ≃ Fin n ⊕ Unit := Fintype.equivOfCardEq (by simp)
      apply boundedReduction_reindex e N
      let P := reindexAlgEquiv R _ e N
      obtain ⟨L, L', hlen, hblock⟩ := step n P
      obtain ⟨A, B, D, hab, hD⟩ := boundedReduction_block P L L' hblock ih
      refine ⟨A, B, D, ?_, hD⟩
      simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hab ⊢
      omega
  have e := Fintype.equivFin I
  obtain ⟨L, L', D, hlen, hD⟩ := boundedReduction_reindex e M
    (reduce _ (reindexAlgEquiv R _ e M))
  refine ⟨L.reverse.map TransvectionStruct.inv, L'.reverse.map TransvectionStruct.inv, D,
    by simpa, ?_⟩
  suffices M = (L.reverse.map (toMatrix ∘ TransvectionStruct.inv)).prod * (L.map toMatrix).prod *
      M * ((L'.map toMatrix).prod * (L'.reverse.map (toMatrix ∘ TransvectionStruct.inv)).prod) by
    simpa [← hD, Matrix.mul_assoc] using this
  rw [reverse_inv_prod_mul_prod, prod_mul_reverse_inv_prod, Matrix.one_mul, Matrix.mul_one]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_BoundedEliminationPivot
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A unit pivot from two shears over a semilocal ring

A matrix whose entries generate the unit ideal has a nonzero entry in every
residue field. In each field, adding a multiple of one row and then a multiple
of one column gives a nonzero bottom right entry. The Chinese remainder theorem
lifts the coefficients of these shears simultaneously.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem exists_affine_nonzero (x : Fin n ⊕ Unit → R) (hx : ∃ i, x i ≠ 0) :
    ∃ r : Fin n → R, x (.inr ()) + ∑ i, r i * x (.inl i) ≠ 0 := by
  classical
  by_cases h : x (.inr ()) = 0
  · obtain ⟨i | u, hi⟩ := hx
    · refine ⟨fun j => if i = j then 1 else 0, ?_⟩
      simpa [h, ite_mul] using hi
    · exact (hi (by cases u; exact h)).elim
  · exact ⟨fun _ => 0, by simpa using h⟩

private theorem exists_affine_bilinear_nonzero
    (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (hM : ∃ i j, M i j ≠ 0) :
    ∃ r c : Fin n → R,
      (M (.inr ()) (.inr ()) + ∑ i, r i * M (.inl i) (.inr ())) +
        ∑ j, c j * (M (.inr ()) (.inl j) + ∑ i, r i * M (.inl i) (.inl j)) ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hM
  obtain ⟨r, hr⟩ := exists_affine_nonzero (fun k => M k j) ⟨i, hij⟩
  obtain ⟨c, hc⟩ := exists_affine_nonzero
    (fun l => M (.inr ()) l + ∑ k, r k * M (.inl k) l) ⟨j, hr⟩
  exact ⟨r, c, hc⟩

/-- Two shears on a primitive square matrix over a semilocal ring produce a unit
in its bottom right corner. The last row and last column have coefficient one. -/
theorem exists_semilocal_bilinear_unit_pivot [Finite (MaximalSpectrum R)]
    (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R)
    (hM : Ideal.span (Set.range (fun ij : (Fin n ⊕ Unit) × (Fin n ⊕ Unit) =>
      M ij.1 ij.2)) = ⊤) :
    ∃ r c : Fin n → R,
      IsUnit (((Matrix.fromBlocks 1 0 (fun (_ : Unit) i => r i) 1 :
        Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) * M *
        (Matrix.fromBlocks 1 (fun i (_ : Unit) => c i) 0 1 :
          Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R)) (.inr ()) (.inr ())) := by
  classical
  let π (m : MaximalSpectrum R) := Ideal.Quotient.mk m.asIdeal
  have hex (m : MaximalSpectrum R) : ∃ i j, π m (M i j) ≠ 0 := by
    by_contra! h
    apply m.isMaximal.ne_top
    rw [eq_top_iff, ← hM, Ideal.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h i j)
  choose a b hab using fun m =>
    exists_affine_bilinear_nonzero (fun i j => π m (M i j)) (hex m)
  have lift (f : (m : MaximalSpectrum R) → R ⧸ m.asIdeal) :
      ∃ x : R, ∀ m, π m x = f m :=
    Ideal.pi_quotient_surjective
      (fun _ _ h => Ideal.isCoprime_of_isMaximal (fun e => h (MaximalSpectrum.ext e))) f
  choose r hr using fun i => lift (fun m => a m i)
  choose c hc using fun i => lift (fun m => b m i)
  refine ⟨r, c, ?_⟩
  by_contra hn
  obtain ⟨I, hI, hp⟩ := exists_max_ideal_of_mem_nonunits hn
  let m : MaximalSpectrum R := ⟨I, hI⟩
  have he := Ideal.Quotient.eq_zero_iff_mem.mpr hp
  apply hab m
  change π m _ = 0 at he
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.fromBlocks,
    Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.one_apply_eq, one_mul, mul_one,
    map_add, map_sum, map_mul, hr, hc] at he
  simpa only [add_comm, mul_comm] using he

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_SemilocalBorderShear
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring border shears

A block matrix with identity diagonal and one off-diagonal row or column is
a product of at most one elementary transvection per entry of that border.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem exists_border_word {B : Type*} [AddCommMonoid B]
    (block : B → Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (hzero : block 0 = 1)
    (hadd : ∀ x y, block (x + y) = block x * block y)
    (v : Fin n → B) (t : Fin n → TransvectionStruct (Fin n ⊕ Unit) R)
    (ht : ∀ i, (t i).toMatrix = block (v i)) :
    ∃ l : List (TransvectionStruct (Fin n ⊕ Unit) R), l.length ≤ n ∧
      (l.map TransvectionStruct.toMatrix).prod = block (∑ i, v i) := by
  have partial_word (s : Finset (Fin n)) :
      ∃ l : List (TransvectionStruct (Fin n ⊕ Unit) R), l.length = s.card ∧
        (l.map TransvectionStruct.toMatrix).prod = block (∑ i ∈ s, v i) := by
    induction s using Finset.induction with
    | empty => exact ⟨[], by simp, by simp [hzero]⟩
    | insert i s his ih =>
      obtain ⟨l, hl, he⟩ := ih
      exact ⟨t i :: l, by simp [hl, his], by simp [he, ht, his, hadd]⟩
  obtain ⟨l, hl, he⟩ := partial_word Finset.univ
  exact ⟨l, by simpa using hl.le, he⟩

/-- Add a multiple of the last coordinate to each of the preceding coordinates. -/
theorem exists_border_upper_transvections (v : Matrix (Fin n) Unit R) :
    ∃ l : List (TransvectionStruct (Fin n ⊕ Unit) R), l.length ≤ n ∧
      (l.map TransvectionStruct.toMatrix).prod = fromBlocks 1 v 0 1 := by
  let t (i : Fin n) : TransvectionStruct (Fin n ⊕ Unit) R :=
    ⟨.inl i, .inr (), by simp, v i ()⟩
  let block (w : Matrix (Fin n) Unit R) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
    fromBlocks 1 w 0 1
  have hs : ∑ i, single i () (v i ()) = v := by simpa using (matrix_eq_sum_single v).symm
  have ht (i : Fin n) : (t i).toMatrix = block (single i () (v i ())) := by
    ext (a | a) (b | b) <;> simp [t, block, transvection, single_apply, one_apply]
  simpa [hs, block] using exists_border_word block (by simp [block])
    (by simp [block, fromBlocks_multiply, add_comm]) (fun i => single i () (v i ())) t ht

/-- A shear supported in the bottom border is a product of at most one transvection per column. -/
theorem exists_border_lower_transvections (v : Matrix Unit (Fin n) R) :
    ∃ l : List (Matrix.TransvectionStruct (Fin n ⊕ Unit) R), l.length ≤ n ∧
      (l.map Matrix.TransvectionStruct.toMatrix).prod = Matrix.fromBlocks 1 0 v 1 := by
  classical
  let block (x : Matrix Unit (Fin n) R) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
    Matrix.fromBlocks 1 0 x 1
  let t (i : Fin n) : Matrix.TransvectionStruct (Fin n ⊕ Unit) R :=
    ⟨Sum.inr (), Sum.inl i, by simp, v () i⟩
  have ht (i : Fin n) : (t i).toMatrix = block (Matrix.single () i (v () i)) := by
    ext a b
    cases a <;> cases b <;> simp [t, block, Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
  have hv : (∑ i, Matrix.single () i (v () i)) = v := by
    ext a b
    cases a
    simp [Matrix.sum_apply, Matrix.single_apply]
  simpa [hv, block] using exists_border_word block (by simp [block])
    (by simp [block, Matrix.fromBlocks_multiply]) (fun i => Matrix.single () i (v () i)) t ht

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_BoundedElimination
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded elimination over protected rationals

In each width-`n+1` block, two border shears create a generator pivot and two
more clear its row and column. Each border costs at most `n` transvections.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Matrix.TransvectionStruct

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Clear the last row and column of a matrix around a unit pivot. -/
private theorem clear_unit_border (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R)
    (hu : IsUnit (M (.inr ()) (.inr ()))) :
    ∃ (b : Matrix (Fin n) Unit R) (c : Matrix Unit (Fin n) R),
      IsTwoBlockDiagonal (fromBlocks 1 b 0 1 * M * fromBlocks 1 0 c 1) := by
  obtain ⟨u, hu⟩ := hu
  let D : Matrix Unit Unit R := diagonal (fun _ => (u : R))
  have hd : M.toBlocks₂₂ = D := by
    ext ⟨⟩ ⟨⟩
    simpa [D, toBlocks₂₂] using hu.symm
  let b : Matrix (Fin n) Unit R := fun i _ => - M.toBlocks₁₂ i () * (↑(u⁻¹) : R)
  let c : Matrix Unit (Fin n) R := fun _ i => - (↑(u⁻¹) : R) * M.toBlocks₂₁ () i
  have hB : M.toBlocks₁₂ + b * D = 0 := by
    ext i ⟨⟩
    change M.toBlocks₁₂ i () + (b * D) i () = 0
    rw [Matrix.mul_apply]
    simp [D, b, mul_assoc]
  have hC : M.toBlocks₂₁ + D * c = 0 := by
    ext ⟨⟩ i
    change M.toBlocks₂₁ () i + (D * c) () i = 0
    rw [Matrix.mul_apply]
    simp [D, c, ← mul_assoc]
  refine ⟨b, c, ?_⟩
  rw [← fromBlocks_toBlocks M]
  simp [fromBlocks_multiply, hd, hB, hC, IsTwoBlockDiagonal]

variable [IsDomain R] [IsPrincipalIdealRing R] [Finite (MaximalSpectrum R)]

/-- Two border shears create a generator pivot; two further shears clear its border. -/
theorem exists_bounded_semilocal_block_step (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) :
    ∃ L L' : List (TransvectionStruct (Fin n ⊕ Unit) R), L.length + L'.length ≤ 4 * n ∧
      IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (L'.map toMatrix).prod) := by
  classical
  by_cases hM : M = 0
  · exact ⟨[], [], by simp, by simp [hM]; exact ⟨rfl, rfl⟩⟩
  obtain ⟨d, N, hMN, hN⟩ := exists_primitive_matrix_part M hM
  obtain ⟨r, c, hrc⟩ := exists_semilocal_bilinear_unit_pivot N hN
  let A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
    fromBlocks 1 0 (fun (_ : Unit) i => r i) 1
  let B : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
    fromBlocks 1 (fun i (_ : Unit) => c i) 0 1
  obtain ⟨b', c', hbc⟩ := clear_unit_border (A * N * B) hrc
  obtain ⟨L₁, h₁, hA⟩ := exists_border_lower_transvections (fun (_ : Unit) i => r i)
  obtain ⟨L₂, h₂, hB⟩ := exists_border_upper_transvections (fun i (_ : Unit) => c i)
  obtain ⟨L₃, h₃, h₃'⟩ := exists_border_upper_transvections b'
  obtain ⟨L₄, h₄, h₄'⟩ := exists_border_lower_transvections c'
  refine ⟨L₃ ++ L₁, L₂ ++ L₄, by simp only [List.length_append]; omega, ?_⟩
  simp only [List.map_append, List.prod_append, hA, hB, h₃', h₄']
  rw [hMN, Matrix.mul_smul, Matrix.smul_mul]
  let C := fromBlocks 1 b' 0 1 * (A * N * B) * fromBlocks 1 0 c' 1
  have he : fromBlocks 1 b' 0 1 * A * N * (B * fromBlocks 1 0 c' 1) = C := by
    simp [C, Matrix.mul_assoc]
  change IsTwoBlockDiagonal (d • (fromBlocks 1 b' 0 1 * A * N * (B * fromBlocks 1 0 c' 1)))
  rw [he]
  change IsTwoBlockDiagonal C at hbc
  refine ⟨?_, ?_⟩
  · change d • C.toBlocks₁₂ = 0
    rw [hbc.1, smul_zero]
  · change d • C.toBlocks₂₁ = 0
    rw [hbc.2, smul_zero]

/-- Every matrix over a semilocal PID factors through a possibly singular diagonal
and two shear words of total length at most twice the square of the dimension. -/
theorem exists_semilocal_diagonal_shear_factorization {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I R) :
    ∃ (L L' : List (TransvectionStruct I R)) (D : I → R),
      L.length + L'.length ≤ 2 * (Fintype.card I) ^ 2 ∧
      M = (L.map toMatrix).prod * diagonal D * (L'.map toMatrix).prod :=
  exists_bounded_diagonal_shear_factorization_of_block_step
    (fun _ => exists_bounded_semilocal_block_step) M

/-- The bound over protected rationals is uniform in all entries and the protected primes. -/
theorem exists_protected_diagonal_shear_factorization {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I (protectedRationals P)) :
    ∃ (L L' : List (TransvectionStruct I (protectedRationals P))) (D : I → protectedRationals P),
      L.length + L'.length ≤ 2 * (Fintype.card I) ^ 2 ∧
      M = (L.map toMatrix).prod * diagonal D * (L'.map toMatrix).prod := by
  let := isPrincipalIdealRing_protectedRationals P
  let := finite_maximalSpectrum_protectedRationals hP
  exact exists_semilocal_diagonal_shear_factorization M

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedCyclotomicDomain
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cyclotomic domains over the protected rationals

Divisibility by a monic polynomial descends through an injective coefficient
map. Hence the rational cyclotomic polynomial stays prime after restricting
coefficients to any protected subring of the rationals.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

/-- The cyclotomic quotient of the protected rationals is a domain for every
positive order, independently of the protected primes. -/
theorem protectedCyclotomic_isDomain (L : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    IsDomain (AdjoinRoot (cyclotomic n (protectedRationals L))) := by
  let φ := (protectedRationals L).subtype
  let P := cyclotomic n (protectedRationals L)
  have hP : P.Monic := cyclotomic.monic _ _
  have hQ : Prime (P.map φ) := by
    simpa [P] using (cyclotomic.irreducible_rat hn).prime
  apply AdjoinRoot.isDomain_of_prime
  refine ⟨hP.ne_zero, fun hu => hQ.not_isUnit (hu.map (Polynomial.mapRingHom φ)), ?_⟩
  intro a b hab
  have hab' := Polynomial.map_dvd φ hab
  rw [Polynomial.map_mul] at hab'
  exact (hQ.dvd_or_dvd hab').imp (map_dvd_map φ Subtype.val_injective hP).mp
    (map_dvd_map φ Subtype.val_injective hP).mp

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedCyclotomicRoots
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier roots over protected rationals

The monic cyclotomic quotient contains its tautological primitive root.
Every integer coprime to the protected primes is a unit in the coefficient
extension, including the orders of the Fourier kernels used in the shear.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

/-- The tautological root of the cyclotomic quotient has exact order `n`. -/
theorem protectedCyclotomic_primitive (L : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    IsPrimitiveRoot (AdjoinRoot.root (cyclotomic n (protectedRationals L))) n := by
  let := protectedCyclotomic_isDomain L n hn
  let : CharZero (ProtectedCyclotomic L n) := charZero_of_injective_ringHom
    (AdjoinRoot.of.injective_of_degree_ne_zero
      (degree_cyclotomic_pos n _ hn).ne')
  apply (isRoot_cyclotomic_iff_charZero hn).mp
  simpa only [map_cyclotomic] using AdjoinRoot.isRoot_root (cyclotomic n (protectedRationals L))

/-- All admissible integer orders stay invertible after adjoining a root. -/
theorem protectedCyclotomic_isUnit {L : Finset ℕ} (n : ℕ) {d : ℕ} (hd : d ≠ 0)
    (hc : ∀ p ∈ L, p.Coprime d) : IsUnit (d : ProtectedCyclotomic L n) := by
  simpa using (isUnit_natCast_protectedRationals hd hc).map
    (algebraMap (protectedRationals L) (ProtectedCyclotomic L n))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_BoundedEliminationUnits
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded factorization by invertible-coefficient shears

Mapping the two protected elimination words into the cyclotomic ring allows
each coefficient to split as a sum of two units. This gives at most four
times the square of the local dimension many unit shears. -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Matrix.TransvectionStruct

private theorem map_shear_word_with_unit_coefficients {R S I : Type*} [CommRing R] [CommRing S]
    [Fintype I] [DecidableEq I] (f : R →+* S) (split : ∀ x : S, ∃ t, IsUnit t ∧ IsUnit (x - t))
    (L : List (TransvectionStruct I R)) :
    ∃ T : List (TransvectionStruct I S), T.length = 2 * L.length ∧ (∀ t ∈ T, IsUnit t.c) ∧
      f.mapMatrix (L.map toMatrix).prod = (T.map toMatrix).prod := by
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons t L ih =>
    obtain ⟨T, hl, hu, hT⟩ := ih
    obtain ⟨a, ha, hb⟩ := split (f t.c)
    let b := f t.c - a
    let A : TransvectionStruct I S := ⟨t.i, t.j, t.hij, a⟩
    let B : TransvectionStruct I S := ⟨t.i, t.j, t.hij, b⟩
    refine ⟨A :: B :: T, by simp [hl]; omega, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ha
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hb
      exact hu _ hz
    · simp only [List.map_cons, List.prod_cons, map_mul, hT, ← Matrix.mul_assoc]
      congr 1
      change f.mapMatrix (transvection t.i t.j t.c) =
        transvection t.i t.j a * transvection t.i t.j b
      rw [transvection_mul_transvection_same _ _ t.hij, show a + b = f t.c by simp [b]]
      ext i j
      simp [transvection, Matrix.single_apply, Matrix.one_apply, apply_ite f]

/-- An integral local matrix splits over a protected coefficient extension, with
uniform length and with every transvection coefficient a unit in the extension. -/
theorem exists_integral_unit_shear_factorization {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {I S : Type*} [Fintype I] [DecidableEq I] [CommRing S] [Algebra (protectedRationals P) S]
    (split : ∀ x : S, ∃ t, IsUnit t ∧ IsUnit (x-t)) (M : Matrix I I ℤ) :
    ∃ (L L' : List (TransvectionStruct I S)) (D : I → S),
      L.length + L'.length ≤ 4 * (Fintype.card I) ^ 2 ∧
      (∀ t ∈ L, IsUnit t.c) ∧ (∀ t ∈ L', IsUnit t.c) ∧
      M.map (Int.castRingHom S) = (L.map toMatrix).prod * diagonal D * (L'.map toMatrix).prod := by
  let f := algebraMap (protectedRationals P) S
  obtain ⟨L, L', D, hlen, h⟩ := exists_protected_diagonal_shear_factorization hP
    (M.map (Int.castRingHom (protectedRationals P)))
  obtain ⟨T, hl, hu, hT⟩ := map_shear_word_with_unit_coefficients f split L
  obtain ⟨T', hl', hu', hT'⟩ := map_shear_word_with_unit_coefficients f split L'
  refine ⟨T, T', fun i => f (D i), by omega, hu, hu', ?_⟩
  have he := congrArg f.mapMatrix h
  simp only [map_mul, hT, hT'] at he
  simpa [RingHom.mapMatrix_apply, Matrix.map_map, Matrix.diagonal_map (map_zero f),
    Function.comp_def] using he

/-- Each cyclotomic quotient over a protected base ring has finite maximal spectrum. -/
theorem finite_maximalSpectrum_protectedCyclotomic {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    Finite (MaximalSpectrum (ProtectedCyclotomic P n)) := by
  let := finite_maximalSpectrum_protectedRationals hP
  let : Module.Finite (protectedRationals P) (ProtectedCyclotomic P n) :=
    (Polynomial.cyclotomic.monic n _).finite_adjoinRoot
  exact finite_maximalSpectrum_of_finite_algebra (protectedRationals P) _

/-- Over the protected eighth-root extension for odd primes, any coefficient
is a sum of two units, uniformly in the protected set. -/
theorem exists_unit_split_protected_eighth {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hodd : ∀ p ∈ P, Odd p) (x : ProtectedCyclotomic P 8) :
    ∃ t, IsUnit t ∧ IsUnit (x-t) := by
  let := finite_maximalSpectrum_protectedCyclotomic hP 8
  have h₂ : IsUnit (2 : ProtectedCyclotomic P 8) := by
    simpa using protectedCyclotomic_isUnit (L := P) 8 (d := 2) (by decide)
      (fun p hp => Nat.coprime_two_right.mpr (hodd p hp))
  exact exists_unit_split h₂ x

/-- Over the ninth-root extension protecting two, the tautological ninth root
supplies a third residue in every residue field. -/
theorem exists_unit_split_protected_ninth_at_two (x : ProtectedCyclotomic {2} 9) :
    ∃ t, IsUnit t ∧ IsUnit (x-t) := by
  let := finite_maximalSpectrum_protectedCyclotomic (P := {2}) (by simp [Nat.prime_two]) 9
  let := protectedCyclotomic_isDomain {2} 9 (by decide)
  have h₉ : IsUnit (9 : ProtectedCyclotomic {2} 9) := by
    simpa using protectedCyclotomic_isUnit (L := {2}) 9 (d := 9) (by decide)
      (by simpa using (by decide : Nat.Coprime 2 9))
  exact exists_unit_split_of_ninth_root (protectedCyclotomic_primitive {2} 9 (by decide)) h₉ x

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ExtensionCircuit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simulating a binary linear circuit over a finite free coefficient algebra -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section Ring

variable {K E I O D T : Type*} [CommRing K] [CommRing E] [Algebra K E] [Fintype D]

/-- Append a weighted sum of already available values, retaining prior readouts. -/
private theorem appendLinearRow {r : ℕ} (p : Program K I r) (t : Finset T) (c : T → K)
    (v : T → (I → K) → K) (hv : ∀ i, Available p (v i)) :
    ∃ n ≤ r + t.card, ∃ q : Program K I n, (∀ u, Available p u → Available q u) ∧
      Available q (fun x => ∑ i ∈ t, c i * v i x) := by
  classical
  induction t using Finset.induction with
  | empty =>
    exact ⟨r, by simp, p, fun _ h => h, .zero, fun x => by simp [Readout.eval]⟩
  | @insert i t hi ih =>
    obtain ⟨m, hm, q, hkeep, hsum⟩ := ih
    obtain ⟨n, hn, q', hk', hnew⟩ :=
      available_combine q (c i) 1 (hkeep _ (hv i)) hsum
    refine ⟨n, ?_, q', fun u hu => hk' u (hkeep u hu), ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      omega
    · simpa [Finset.sum_insert hi] using hnew

private theorem appendLinearRows [Fintype T] {r : ℕ} (p : Program K I r) (s : Finset O)
    (c : O → T → K) (v : O → T → (I → K) → K) (hv : ∀ o i, Available p (v o i)) :
    ∃ n ≤ r + s.card * Fintype.card T, ∃ q : Program K I n,
      (∀ u, Available p u → Available q u) ∧
      ∀ o ∈ s, Available q (fun x => ∑ i, c o i * v o i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨r, by simp, p, fun _ h => h, by simp⟩
  | @insert o s ho ih =>
    obtain ⟨m, hm, q, hkeep, hrows⟩ := ih
    obtain ⟨n, hn, q', hk', hnew⟩ :=
      appendLinearRow q Finset.univ (c o) (v o) (fun i => hkeep _ (hv o i))
    refine ⟨n, ?_, q', fun u hu => hk' u (hkeep u hu), ?_⟩
    · rw [Finset.card_insert_of_notMem ho, Nat.succ_mul]
      rw [Finset.card_univ] at hn
      omega
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hnew
      · exact hk' _ (hrows u hu)

private theorem repr_mul_coord (b : Module.Basis D K E) (a v : E) (d : D) :
    b.repr (a * v) d = ∑ t, b.repr (a * b t) d * b.repr v t := by
  calc
    _ = b.repr (a * (∑ t, b.repr v t • b t)) d := by rw [b.sum_repr]
    _ = _ := by
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      exact fun t _ => mul_comm _ _

private theorem simulateExtension (b : Module.Basis D K E) (d₀ : D) {r : ℕ}
    (p : Program E I r) :
    ∃ n ≤ 2 * (Fintype.card D)^2 * r, ∃ q : Program K I n,
      ∀ w d, Available q (fun x => b.repr (wireValue b d₀ p w x) d) := by
  classical
  induction p with
  | nil =>
    refine ⟨0, by simp, .nil, ?_⟩
    rintro (i | j) d
    · refine ⟨.scaled (b.repr (b d₀) d) (.inl i), fun x => ?_⟩
      by_cases hd : d₀ = d <;> simp [Readout.eval, wireValue, liftedInput, hd]
    · exact j.elim0
  | @step r p g ih =>
    obtain ⟨m, hm, q, hw⟩ := ih
    let c (d : D) : D ⊕ D → K :=
      Sum.elim (fun t => b.repr (g.leftCoeff * b t) d) (fun t => b.repr (g.rightCoeff * b t) d)
    let v : D ⊕ D → (I → K) → K := Sum.elim
      (fun t x => b.repr (wireValue b d₀ p g.left x) t)
      (fun t x => b.repr (wireValue b d₀ p g.right x) t)
    have hv (t : D ⊕ D) : Available q (v t) := by cases t <;> apply hw
    obtain ⟨n, hn, q', hk, hnew⟩ := appendLinearRows q Finset.univ c (fun _ => v) (fun _ => hv)
    refine ⟨n, ?_, q', ?_⟩
    · simp only [Finset.card_univ, Fintype.card_sum] at hn
      calc n ≤ m + Fintype.card D * (Fintype.card D + Fintype.card D) := hn
           _ ≤ 2 * (Fintype.card D)^2 * r + Fintype.card D * (Fintype.card D + Fintype.card D) :=
              Nat.add_le_add_right hm _
           _ = _ := by ring
    · rintro (i | j) d
      · exact hk _ (hw (.inl i) d)
      · refine Fin.cases ?_ (fun t => hk _ (hw (.inr t) d)) j
        convert hnew d (Finset.mem_univ d) using 1
        all_goals try with_reducible_and_instances rfl
        funext x
        change b.repr (g.leftCoeff * wireValue b d₀ p g.left x +
          g.rightCoeff * wireValue b d₀ p g.right x) d = _
        rw [map_add, Finsupp.add_apply, repr_mul_coord b g.leftCoeff, repr_mul_coord b g.rightCoeff]
        rw [Fintype.sum_sum_type]
        rfl

/-- Restrict an extension circuit to one basis input component, then read that
component at every output. A gate computes `d` linear combinations of `2d` ground
wires; each output scaling requires one linear combination of `d` ground wires. -/
theorem circuit_of_extensionBasis [Fintype I] [Fintype O]
    (b : Module.Basis D K E) (d₀ : D) (M : Matrix O I K) {s : ℕ}
    (p : Circuit E I O s) (hp : p.matrix = M.map (algebraMap K E)) :
    ∃ n ≤ 2 * (Fintype.card D)^2 * s + Fintype.card D * Fintype.card O,
      ∃ q : Circuit K I O n, q.matrix = M := by
  classical
  obtain ⟨m, hm, q, hw⟩ := simulateExtension b d₀ p.program
  let c (o : O) (t : D) := match p.output o with
    | .zero => 0
    | .scaled a _ => b.repr (a * b t) d₀
  let v (o : O) (t : D) (x : I → K) := match p.output o with
    | .zero => 0
    | .scaled _ w => b.repr (wireValue b d₀ p.program w x) t
  have hv (o : O) (t : D) : Available q (v o t) := by
    cases he : p.output o with
    | zero => exact ⟨.zero, fun x => by simp [v, he, Readout.eval]⟩
    | scaled a w => simpa [v, he] using hw w t
  obtain ⟨n, hn, q', _, hrows⟩ := appendLinearRows q Finset.univ c v hv
  have hav (o : O) : Available q' (fun x => (b.repr (p.eval (liftedInput b d₀ x) o)) d₀) := by
    convert hrows o (Finset.mem_univ o) using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    cases he : p.output o with
    | zero => simp [c, v, he, Circuit.eval, Readout.eval]
    | scaled a w =>
      simp only [Circuit.eval, he, Readout.eval, c, v]
      exact repr_mul_coord b _ _ _
  choose out hout using hav
  refine ⟨n, ?_, ⟨q', out⟩, ?_⟩
  · rw [Finset.card_univ] at hn
    calc n ≤ m + Fintype.card O * Fintype.card D := hn
         _ ≤ 2 * (Fintype.card D)^2 * s + Fintype.card O * Fintype.card D :=
            Nat.add_le_add_right hm _
         _ = _ := by rw [mul_comm (Fintype.card O)]
  · ext o i
    rw [Circuit.matrix_apply]
    change (out o).eval _ = _
    rw [hout]
    change b.repr (p.eval (liftedInput b d₀ (Pi.single i 1)) o) d₀ = M o i
    rw [p.eval_eq_mulVec, hp]
    simp only [Matrix.mulVec, dotProduct, liftedInput, Matrix.map_apply, ← Algebra.smul_def,
      smul_smul, ← Finset.sum_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp [Pi.single_apply, mul_ite]

/-- Complexity over the base ring from a chosen nonempty finite extension basis. -/
theorem complexity_le_of_extensionBasis [Fintype I] [Fintype O]
    (b : Module.Basis D K E) (d₀ : D) (M : Matrix O I K) :
    complexity M ≤ 2 * (Fintype.card D)^2 * complexity (M.map (algebraMap K E)) +
      Fintype.card D * Fintype.card O := by
  obtain ⟨s, hs, p, hp⟩ := realizableAtMost_complexity (M.map (algebraMap K E))
  obtain ⟨n, hn, q, hq⟩ := circuit_of_extensionBasis b d₀ M p hp
  exact (complexity_le_iff ..).mpr ⟨n,
    hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _), q, hq⟩

end Ring

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FractionFreeWires
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clearing rational coefficients in binary linear circuits

Store each rational wire multiplied by its own positive integer scale. Multiplying
by a literal adds its denominator to the scale. At a weighted sum, align the two
resulting scales by a common multiple. Both integer ratios become gate coefficients,
so every wire address and the exact number of binary gates are preserved.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {I O W : Type*} {r : ℕ}

/-- Clear all rational gate and readout weights, preserving every wire address.
The chosen alignment controls how both parent scales combine at each gate. -/
theorem Circuit.clearDenominatorsWith (p : Circuit ℚ I O r) (S : Submonoid ℕ)
    (L : WireAlignment S) (hp : p.DenominatorsIn S) (D : I → ℕ)
    (hD : ∀ i, 0 < D i ∧ D i ∈ S) :
    ∃ (q : Circuit ℤ I O r) (T : O → ℕ), q.wiring = p.wiring ∧
      (∀ o, 0 < T o ∧ T o ∈ S) ∧ ∀ (x : I → ℤ) (o : O),
        (q.eval x o : ℚ) = T o * p.eval (fun i => (x i : ℚ) / D i) o := by
  let u := clearProgram S L D hD p.program hp.1
  let d := Sum.elim D u.scale
  have hd (w) : 0 < d w ∧ d w ∈ S := by cases w with
    | inl i => exact hD i
    | inr j => exact u.supported j
  let v (o) := clearReadout S d hd (p.output o) (hp.2 o)
  refine ⟨⟨u.program, fun o => (v o).readout⟩, fun o => (v o).scale, ?_,
    fun o => (v o).supported, ?_⟩
  · exact congrArg₂ Circuit.mk u.wiring (funext fun o => (v o).wiring)
  · intro x o
    apply (v o).agrees
    intro w
    cases w with
    | inl i => exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hD i).1.ne')).symm
    | inr j => exact u.agrees x j

/-- The product alignment preserves any multiplicative support condition. -/
theorem Circuit.clearDenominators (p : Circuit ℚ I O r) (S : Submonoid ℕ)
    (hp : p.DenominatorsIn S) (D : I → ℕ) (hD : ∀ i, 0 < D i ∧ D i ∈ S) :
    ∃ (q : Circuit ℤ I O r) (T : O → ℕ),
      (∀ o, 0 < T o ∧ T o ∈ S) ∧ ∀ (x : I → ℤ) (o : O),
        (q.eval x o : ℚ) = T o * p.eval (fun i => (x i : ℚ) / D i) o := by
  obtain ⟨q, T, _, hT, he⟩ := p.clearDenominatorsWith S (WireAlignment.product S) hp D hD
  exact ⟨q, T, hT, he⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DenominatorPrimes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prime support of cleared denominators

The first dyadic list has finitely many odd denominator primes. A second list
that avoids all of them has only a power of two in common with the first scale.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Avoiding the prime two gives an odd integer scale for the positive list. -/
theorem odd_of_mem_denominatorsAvoiding_two {d : ℕ} (hd : d ∈ denominatorsAvoiding {2}) :
    Odd d := Nat.coprime_two_left.mp (hd 2 (Finset.mem_singleton_self 2))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ReadoutAlignment
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Aligning integral scales by free readouts

If the entries in an output block have individual integer scales, multiply each
readout by the product of the other scales in its block. This gives a common
scale for the block without adding gates. Products preserve positivity and
membership in the multiplicative submonoid used for clearing denominators.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I O : Type*} {s : ℕ}

theorem Circuit.eval_scaleReadouts [Semiring K] (p : Circuit K I O s) (a : O → K)
    (x : I → K) (o : O) : (p.scaleReadouts a).eval x o = a o * p.eval x o := by
  simp only [eval, scaleReadouts]
  cases p.output o <;> simp [Readout.eval, mul_assoc]

theorem otherOutputScale_mul [Fintype O] (T : O → ℕ) (o : O) :
    otherOutputScale T o * T o = ∏ i, T i := by
  classical
  exact Finset.prod_erase_mul _ T (Finset.mem_univ o)

private theorem scaleProduct_spec [Fintype O] (T : O → ℕ) (S : Submonoid ℕ)
    (hT : ∀ o, 0 < T o ∧ T o ∈ S) : 0 < ∏ i, T i ∧ (∏ i, T i) ∈ S :=
  ⟨Finset.prod_pos (fun i _ => (hT i).1), S.prod_mem (fun i _ => (hT i).2)⟩

private theorem rat_otherOutputScale_mul [Fintype O] (T : O → ℕ) (o : O) (v : ℚ) :
    (otherOutputScale T o : ℚ) * ((T o : ℚ) * v) = ((∏ i, T i : ℕ) : ℚ) * v := by
  rw [← mul_assoc, ← Nat.cast_mul, otherOutputScale_mul]

variable {B : Type*} {F : B → Type*}

theorem Circuit.eval_alignOutputs [Fintype O] (p : Circuit ℤ I O s) (T : O → ℕ)
    (x : I → ℤ) (o : O) :
    (p.alignOutputs T).eval x o = (otherOutputScale T o : ℤ) * p.eval x o :=
  p.eval_scaleReadouts _ _ _

/-- The common-scale integer circuit has the same gates and allowed scale. -/
theorem Circuit.alignOutputs_spec [Fintype O] (p : Circuit ℤ I O s) (T : O → ℕ)
    (S : Submonoid ℕ) (f : (I → ℤ) → O → ℚ) (hT : ∀ o, 0 < T o ∧ T o ∈ S)
    (hEval : ∀ x o, (p.eval x o : ℚ) = (T o : ℚ) * f x o) :
    (0 < ∏ i, T i ∧ (∏ i, T i) ∈ S) ∧
      ∀ x o, ((p.alignOutputs T).eval x o : ℚ) = ((∏ i, T i : ℕ) : ℚ) * f x o := by
  refine ⟨scaleProduct_spec T S hT, fun x o => ?_⟩
  rw [eval_alignOutputs, Int.cast_mul, Int.cast_natCast, hEval]
  exact rat_otherOutputScale_mul T o _

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralGridInputs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the two integral companion constructions

The fixed-convolution hypothesis comes from the formal integer polynomial
multiplication circuit. The tensor-power shear hypothesis comes from integer
binary linear gates. In both cases exactly the same cost bound works in every
characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section MapCoefficients

variable {R K I O W : Type*} [Semiring R] [Semiring K]

private theorem Program.value_mapCoeff (φ : R →+* K) {s : ℕ} (p : Program R I s) (x : I → R) :
    (p.mapCoeff φ).value (fun i => φ (x i)) = fun j => φ (p.value x j) := by
  induction p with
  | nil => funext j; exact j.elim0
  | step p g ih =>
    have hw (w : I ⊕ _) : Sum.elim (fun i => φ (x i)) ((p.mapCoeff φ).value (fun i => φ (x i))) w =
        φ (Sum.elim x (p.value x) w) := by cases w <;> simp [ih]
    funext j
    refine Fin.cases ?_ (fun k => congrFun ih k) j
    change (g.mapCoeff φ).eval _ = φ (g.eval _)
    simp only [BinaryGate.mapCoeff, BinaryGate.eval, map_add, map_mul, hw]

theorem Circuit.eval_mapCoeff {s : ℕ} (p : Circuit R I O s) (φ : R →+* K)
    (x : I → R) (o : O) :
    (p.mapCoeff φ).eval (fun i => φ (x i)) o = φ (p.eval x o) := by
  simp only [eval, mapCoeff, Program.value_mapCoeff]
  cases p.output o with
  | zero => simp [Readout.mapCoeff, Readout.eval]
  | scaled c w => cases w <;> simp [Readout.mapCoeff, Readout.eval]

theorem Circuit.matrix_mapCoeff {s : ℕ} (p : Circuit R I O s) (φ : R →+* K) :
    (p.mapCoeff φ).matrix = p.matrix.map φ := by
  classical
  ext o i
  have he : (Pi.single i (1 : K) : I → K) = fun j => φ ((Pi.single i (1 : R) : I → R) j) := by
    funext j
    by_cases h : j = i <;> simp [h]
  change (p.mapCoeff φ).eval (Pi.single i 1) o = φ (p.eval (Pi.single i 1) o)
  rw [he, eval_mapCoeff]

end MapCoefficients

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clearing open reductions over protected rationals

The coefficient embedding from the protected ring records the denominator
condition at every gate. An open reduction over that ring can therefore be
converted to an integer multiple with the same shorter convolution calls
and gate counts.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R I O : Type*} [Semiring R] {s n : ℕ} {B : Type*} {len : B → ℕ}

theorem Program.denominatorsIn_mapCoeff (p : Program R I s) (φ : R →+* ℚ)
    (S : Submonoid ℕ) (hφ : ∀ a, (φ a).den ∈ S) :
    (p.mapCoeff φ).DenominatorsIn S := by
  induction p with
  | nil => trivial
  | step p g ih => exact ⟨ih, hφ _, hφ _⟩

theorem Circuit.denominatorsIn_mapCoeff (p : Circuit R I O s) (φ : R →+* ℚ)
    (S : Submonoid ℕ) (hφ : ∀ a, (φ a).den ∈ S) :
    (p.mapCoeff φ).DenominatorsIn S := by
  refine ⟨p.program.denominatorsIn_mapCoeff φ S hφ, ?_⟩
  intro o
  unfold mapCoeff
  dsimp only
  cases h : p.output o with
  | zero => trivial
  | scaled c w => exact hφ c

theorem Circuit.denominatorsIn_protectedRationals {L : Finset ℕ}
    (p : Circuit (protectedRationals L) I O s) :
    (p.mapCoeff (protectedRationals L).subtype).DenominatorsIn (denominatorsAvoiding L) :=
  p.denominatorsIn_mapCoeff _ _ (fun a => a.property)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedCyclotomicDescent
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Descent from the cyclotomic orders of the integral tensor compiler

The cyclotomic power basis gives the exact simulation cost over the protected
rationals, independently of the set of protected primes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

variable {I O : Type*} [Fintype I] [Fintype O] {k s : ℕ}

/-- Simulate a circuit over a monic cyclotomic quotient in the power basis
of dimension `φ(k)`, restricting inputs and outputs to one component. -/
theorem circuit_of_cyclotomicOrder {R : Type*} [CommRing R] [Nontrivial R]
    (hk : 0 < k) (M : Matrix O I R) (p : Circuit (AdjoinRoot (cyclotomic k R)) I O s)
    (hp : p.matrix = M.map (algebraMap R _)) :
    ∃ n ≤ 2 * k.totient^2 * s + k.totient * Fintype.card O,
      ∃ q : Circuit R I O n, q.matrix = M := by
  let b := (AdjoinRoot.powerBasis' (cyclotomic.monic k R)).basis.reindex
    (finCongr (natDegree_cyclotomic k R))
  simpa only [Fintype.card_fin] using
    circuit_of_extensionBasis b (⟨0, Nat.totient_pos.mpr hk⟩ : Fin k.totient) M p hp

/-- For an integral matrix, descend all gate and readout coefficients to the
protected subring while keeping the matrix equal to its integer specialization. -/
theorem circuit_of_protectedCyclotomic (L : Finset ℕ) (hk : 0 < k)
    (M : Matrix O I ℤ) (p : Circuit (AdjoinRoot (cyclotomic k (protectedRationals L))) I O s)
    (hp : p.matrix = M.map (Int.castRingHom _)) :
    ∃ n ≤ 2 * k.totient^2 * s + k.totient * Fintype.card O,
      ∃ q : Circuit (protectedRationals L) I O n,
        q.matrix = M.map (Int.castRingHom _) := by
  let R := protectedRationals L
  apply circuit_of_cyclotomicOrder hk _ p
  rw [hp]
  ext o i
  exact (map_intCast (algebraMap R (AdjoinRoot (cyclotomic k R))) (M o i)).symm

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitRingCombine
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Combining two integral circuit outputs

The program first computes both circuits on their shared inputs. Each output then
uses at most one extra binary gate to combine the two available readouts. This
construction also works over arbitrary semirings.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R I O : Type*} [Semiring R]

private theorem combineReadouts {r : ℕ} (p : Program R I r) (t : Finset O)
    (f g : O → (I → R) → R) (hf : ∀ o, Available p (f o)) (hg : ∀ o, Available p (g o))
    (a b : R) :
    ∃ n ≤ r + t.card, ∃ q : Program R I n, (∀ h, Available p h → Available q h) ∧
      ∀ o ∈ t, Available q (fun x => a * f o x + b * g o x) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨r, by simp, p, fun _ h => h, by simp⟩
  | @insert o t ho ih =>
    obtain ⟨n, hn, q, hq, ht⟩ := ih
    obtain ⟨m, hm, q', hq', hnew⟩ := available_combine q a b (hq _ (hf o)) (hq _ (hg o))
    refine ⟨m, ?_, q', fun _ h => hq' _ (hq _ h), fun i hi => ?_⟩
    · rw [Finset.card_insert_of_notMem ho]
      omega
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hnew
      · exact hq' _ (ht i hi)

/-- Taking a pointwise linear combination requires at most one additional gate
per output. There are no constraints on the two scalars or on the inputs. -/
theorem circuit_sumPair (I O : Type*) [Fintype O] (a b : R) {s t : ℕ}
    (p : Circuit R I O s) (q : Circuit R I O t) :
    ∃ u ≤ s + t + Fintype.card O, ∃ z : Circuit R I O u, ∀ x o,
      z.eval x o = a * p.eval x o + b * q.eval x o := by
  obtain ⟨n, hn, r, hr⟩ := circuit_fanout p q
  have hp (o : O) : Available r.program (fun x => p.eval x o) :=
    ⟨r.output (.inl o), fun x => congrFun (hr x) (.inl o)⟩
  have hq (o : O) : Available r.program (fun x => q.eval x o) :=
    ⟨r.output (.inr o), fun x => congrFun (hr x) (.inr o)⟩
  obtain ⟨u, hu, z, _, hz⟩ := combineReadouts r.program Finset.univ _ _ hp hq a b
  choose out hout using fun o => hz o (Finset.mem_univ o)
  exact ⟨u, hu.trans (Nat.add_le_add_right hn _), ⟨z, out⟩, fun x o => hout o x⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedDescent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering a tensor circuit over the integers

Clearing a circuit over the rationals localized at two produces an odd scalar
multiple of the desired matrix. A second circuit can protect precisely the
prime factors of that multiplier, so Bézout combination recovers the original
integer matrix, with one extra binary gate per output.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {I O : Type*} [Fintype O] {s : ℕ}

/-- A linear circuit over the protected rationals gives an integral circuit of
identical size for one allowed positive multiple of its integer target. -/
theorem Circuit.clearProtectedMatrix {L : Finset ℕ} (M : Matrix O I ℤ)
    (p : Circuit (protectedRationals L) I O s)
    (hp : p.matrix = M.map (Int.castRingHom (protectedRationals L))) :
    ∃ (D : ℕ) (q : Circuit ℤ I O s), 0 < D ∧ D ∈ denominatorsAvoiding L ∧
      ∀ o i, q.matrix o i = (D : ℤ) * M o i := by
  classical
  let u := p.mapCoeff (protectedRationals L).subtype
  let S := denominatorsAvoiding L
  obtain ⟨q, T, hT, hq⟩ := u.clearDenominators S p.denominatorsIn_protectedRationals
    (fun _ => 1) (fun _ => ⟨Nat.one_pos, S.one_mem⟩)
  simp only [Nat.cast_one, div_one] at hq
  obtain ⟨hD, h⟩ := q.alignOutputs_spec T S _ hT hq
  refine ⟨_, q.alignOutputs T, hD.1, hD.2, fun o i => ?_⟩
  have he : (fun j => (((Pi.single i (1 : ℤ) : I → ℤ) j) : ℚ)) = Pi.single i (1 : ℚ) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  have hm : u.matrix = M.map (Int.castRingHom ℚ) := by
    rw [Circuit.matrix_mapCoeff, hp]
    rfl
  apply Int.cast_injective (α := ℚ)
  rw [Circuit.matrix_apply, h, he, ← Circuit.matrix_apply, hm]
  simp

/-- Uniformly bounded circuits at the prime two and at all prescribed sets of
odd primes give an integer circuit. The bound at odd primes is independent of
the set selected after clearing the first circuit. -/
theorem integralCircuit_of_protected (M : Matrix O I ℤ) {s₀ s₁ : ℕ}
    (atTwo : ∃ k ≤ s₀, ∃ p : Circuit (protectedRationals {2}) I O k,
      p.matrix = M.map (Int.castRingHom _))
    (atOdd : ∀ L : Finset ℕ, (∀ p ∈ L, Nat.Prime p) → (∀ p ∈ L, Odd p) →
      ∃ k ≤ s₁, ∃ p : Circuit (protectedRationals L) I O k,
        p.matrix = M.map (Int.castRingHom _)) :
    ∃ k ≤ s₀ + s₁ + Fintype.card O, ∃ p : Circuit ℤ I O k, p.matrix = M := by
  classical
  obtain ⟨k₀, hk₀, p, hp⟩ := atTwo
  obtain ⟨D, a, hD, htwo, ha⟩ := p.clearProtectedMatrix M hp
  have hodd := odd_of_mem_denominatorsAvoiding_two htwo
  have hpr (l) (hl : l ∈ D.primeFactors) : Nat.Prime l := Nat.prime_of_mem_primeFactors hl
  have hoddFactors (l) (hl : l ∈ D.primeFactors) : Odd l := by
    apply (hpr l hl).odd_of_ne_two
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hodd.coprime_two_left)
      (Nat.dvd_of_mem_primeFactors hl)
  obtain ⟨k₁, hk₁, q, hq⟩ := atOdd D.primeFactors hpr hoddFactors
  obtain ⟨E, b, _, hE, hb⟩ := q.clearProtectedMatrix M hq
  have hc : Nat.Coprime D E := by
    apply Nat.coprime_of_dvd
    intro l hl hlD
    exact hl.coprime_iff_not_dvd.mp (hE l (hl.mem_primeFactors hlD hD.ne'))
  obtain ⟨k, hk, z, hz⟩ := circuit_sumPair I O (D.gcdA E) (D.gcdB E) a b
  refine ⟨k, by omega, z, ?_⟩
  ext o i
  rw [Circuit.matrix_apply, hz, ← Circuit.matrix_apply, ← Circuit.matrix_apply, ha, hb]
  have hbez := Nat.gcd_eq_gcd_ab D E
  rw [hc.gcd_eq_one, Nat.cast_one] at hbez
  linear_combination -(M o i) * hbez

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedScalarDescent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integral recovery from the ninth- and eighth-root circuits

The ninth-root coefficient algebra has rank six, and the eighth-root algebra
has rank four. Descending both circuits and combining their cleared outputs
gives an integer circuit with a uniform cost bound.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

/-- Recover the integral matrix from its protected cyclotomic circuits.
The odd-prime circuit may depend on the set selected after the ninth-root
circuit is cleared. -/
theorem integralCircuit_of_protectedCyclotomic {I O : Type*} [Fintype I] [Fintype O]
    (M : Matrix O I ℤ) {s₃ s₂ : ℕ}
    (atTwo : ∃ k ≤ s₃, ∃ p : Circuit (AdjoinRoot (cyclotomic 9 (protectedRationals {2}))) I O k,
      p.matrix = M.map (Int.castRingHom _))
    (atOdd : ∀ L : Finset ℕ, (∀ p ∈ L, Nat.Prime p) → (∀ p ∈ L, Odd p) →
      ∃ k ≤ s₂, ∃ p : Circuit (AdjoinRoot (cyclotomic 8 (protectedRationals L))) I O k,
        p.matrix = M.map (Int.castRingHom _)) :
    ∃ k ≤ 72 * s₃ + 32 * s₂ + 11 * Fintype.card O, ∃ p : Circuit ℤ I O k, p.matrix = M := by
  have descend (L : Finset ℕ) {d s : ℕ} (hd : 0 < d)
      (h : ∃ k ≤ s, ∃ p : Circuit (AdjoinRoot (cyclotomic d (protectedRationals L))) I O k,
        p.matrix = M.map (Int.castRingHom _)) :
      ∃ k ≤ 2 * d.totient ^ 2 * s + d.totient * Fintype.card O,
        ∃ p : Circuit (protectedRationals L) I O k, p.matrix = M.map (Int.castRingHom _) := by
    obtain ⟨k, hk, p, hp⟩ := h
    obtain ⟨l, hl, q, hq⟩ := circuit_of_protectedCyclotomic L hd M p hp
    exact ⟨l, hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _), q, hq⟩
  obtain ⟨k, hk, p, hp⟩ := integralCircuit_of_protected M (descend {2} (by decide) atTwo)
    (fun L hL hodd => descend L (by decide) (atOdd L hL hodd))
  refine ⟨k, ?_, p, hp⟩
  rw [show (9 : ℕ).totient = 6 by decide, show (8 : ℕ).totient = 4 by decide] at hk
  omega

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TensorGrouping
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping bounded tensor factors into pairs

Pairing axes lets a construction on local widths at least four handle
arbitrary widths at least two. One dummy binary axis suffices in odd length.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Kronecker
noncomputable section

variable {R : Type*} [CommSemiring R]

/-- Pair axis `i` in the first half with its counterpart in the second.
The matrix of each pair is its local Kronecker product. -/
private theorem pairedGrid_bound {d k m : ℕ} {β C : ℝ}
    (hp : BoundedGridTensorEstimate R 4 (d^2) β C)
    (hk : k = m+m) (n : Fin k → ℕ) (hn : ∀ i, 2 ≤ n i ∧ n i ≤ d)
    (A : (i : Fin k) → Matrix (Fin (n i)) (Fin (n i)) R) :
    (complexity (gridTensor A) : ℝ) ≤ C * (↑(∏ i, n i) : ℝ) * (1 + (m : ℝ))^β := by
  classical
  subst k
  let l := Fin.castAdd m (n := m)
  let r := Fin.natAdd m (m := m)
  let b (i : Fin m) := n (l i) * n (r i)
  let e (i : Fin m) : Fin (n (l i)) × Fin (n (r i)) ≃ Fin (b i) := finProdFinEquiv
  let B (i : Fin m) := Matrix.reindex (e i) (e i) (A (l i) ⊗ₖ A (r i))
  have hb (i : Fin m) : 4 ≤ b i ∧ b i ≤ d^2 :=
    ⟨Nat.mul_le_mul (hn (l i)).1 (hn (r i)).1, by
      simpa only [b, pow_two] using Nat.mul_le_mul (hn (l i)).2 (hn (r i)).2⟩
  let f : (∀ i, Fin (n i)) ↪ (∀ i, Fin (b i)) :=
    ⟨fun x i => e i (x (l i), x (r i)), by
      intro x y h
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact congrArg Prod.fst ((e i).injective (congrFun h i))
      · exact congrArg Prod.snd ((e i).injective (congrFun h i))⟩
  have hAB : (gridTensor B).submatrix f f = gridTensor A := by
    ext x y
    change (∏ i : Fin m, (A (l i) ⊗ₖ A (r i))
      ((e i).symm (e i (x (l i), x (r i)))) ((e i).symm (e i (y (l i), y (r i))))) =
      ∏ i, A i (x i) (y i)
    simp [Fin.prod_univ_add, Finset.prod_mul_distrib, l, r]
  have hcost : complexity (gridTensor A) ≤ complexity (gridTensor B) := by
    rw [← hAB]
    exact (complexity_le_iff ..).mpr ((realizableAtMost_complexity _).submatrix f f)
  have hV : (∏ i, b i) = ∏ i, n i := by
    simp only [b, l, r, Fin.prod_univ_add, Finset.prod_mul_distrib]
  exact (Nat.cast_le (α := ℝ) |>.mpr hcost).trans (by simpa only [hV] using hp m b hb B)

/-- Fixing the extra binary coordinate at zero restricts a tensor product with
an extra identity factor to the original transform. -/
private theorem padBinaryGrid {k : ℕ} (n : Fin k → ℕ)
    (A : (i : Fin k) → Matrix (Fin (n i)) (Fin (n i)) R) :
    ∃ B : (i : Fin (k+1)) →
        Matrix (Fin (Fin.cons (α := fun _ => ℕ) 2 n i)) (Fin (Fin.cons (α := fun _ => ℕ) 2 n i)) R,
      complexity (gridTensor A) ≤ complexity (gridTensor B) := by
  let B : (i : Fin (k+1)) →
      Matrix (Fin (Fin.cons (α := fun _ => ℕ) 2 n i)) (Fin (Fin.cons (α := fun _ => ℕ) 2 n i)) R :=
    Fin.cons (1 : Matrix (Fin 2) (Fin 2) R) A
  let f : (∀ i, Fin (n i)) ↪ (∀ i, Fin (Fin.cons (α := fun _ => ℕ) 2 n i)) :=
    ⟨fun x => Fin.cons (0 : Fin 2) x, by
      intro x y h
      funext i
      exact congrFun h i.succ⟩
  have hAB : (gridTensor B).submatrix f f = gridTensor A := by
    ext x y
    change (∏ i, B i (f x i) (f y i)) = ∏ i, A i (x i) (y i)
    rw [Fin.prod_univ_succ]
    change (1 : Matrix (Fin 2) (Fin 2) R) 0 0 * (∏ i, A i (x i) (y i)) = _
    simp
  refine ⟨B, ?_⟩
  rw [← hAB]
  exact (complexity_le_iff ..).mpr ((realizableAtMost_complexity _).submatrix f f)

/-- A bound for paired widths `4 ≤ b ≤ d²` gives a bound for every tuple
of local widths `2 ≤ n ≤ d`. Padding an odd tuple at most doubles its volume. -/
theorem boundedGridTensorEstimate_of_paired {d : ℕ} {β C : ℝ} (hd : 2 ≤ d)
    (hβ : 0 ≤ β) (hC : 0 ≤ C) (hp : BoundedGridTensorEstimate R 4 (d^2) β C) :
    BoundedGridTensorEstimate R 2 d β (2*C) := by
  intro k n hn A
  let m := (k+1)/2
  have hm : m ≤ k := by dsimp [m]; omega
  have hw : (1 + (m : ℝ))^β ≤ (1 + (k : ℝ))^β :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_left hm 1) hβ
  by_cases he : k = m+m
  · have hpair : (complexity (gridTensor A) : ℝ) ≤
        C * (↑(∏ i, n i) : ℝ) * (1 + (m : ℝ))^β := pairedGrid_bound hp he n hn A
    apply hpair.trans
    gcongr
    linarith
  · have ho : k+1 = m+m := by dsimp [m] at he ⊢; omega
    obtain ⟨B, hB⟩ := padBinaryGrid n A
    have hpad (i : Fin (k+1)) : 2 ≤ Fin.cons (α := fun _ => ℕ) 2 n i ∧ Fin.cons (α := fun _ => ℕ) 2 n i ≤ d := by
      exact Fin.cases ⟨le_rfl, hd⟩ (fun j => hn j) i
    have hpair : (complexity (gridTensor B) : ℝ) ≤
        C * (↑(∏ i, Fin.cons (α := fun _ => ℕ) 2 n i) : ℝ) * (1 + (m : ℝ))^β :=
      pairedGrid_bound hp ho _ hpad B
    apply (Nat.cast_le (α := ℝ) |>.mpr hB).trans (hpair.trans ?_)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_mul, Nat.cast_ofNat]
    rw [show C * (2 * (↑(∏ i, n i) : ℝ)) = 2 * C * ↑(∏ i, n i) by ring]
    gcongr

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralTensorRecovery
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering bounded-width integral tensor circuits

The two coefficient rings need only provide circuits for local matrices in the
image of the integers. The binary constant is uniform over the prime set
selected by clearing the denominators of the ternary circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Recover grids of any permitted widths using the two cyclotomic circuits. -/
theorem boundedGridTensorEstimate_of_protectedGrids {lo hi : ℕ} {β B T : ℝ}
    (hβ : 0 ≤ β) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (ternary : IntegerImageGridTensorEstimate (ProtectedCyclotomic {2} 9) lo hi β T)
    (binary : ∀ L : Finset ℕ, (∀ l ∈ L, Nat.Prime l) → (∀ l ∈ L, Odd l) →
      IntegerImageGridTensorEstimate (ProtectedCyclotomic L 8) lo hi β B) :
    BoundedGridTensorEstimate ℤ lo hi β (72*T + 32*B + 11) := by
  intro k n hn A
  let V := (↑(∏ i, n i) : ℝ)
  let w := (1 + (k : ℝ))^β
  have hV : 0 ≤ V := Nat.cast_nonneg _
  have hw : 1 ≤ w := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hβ
  have realize (R : Type) [CommRing R] (c : ℝ) (h : IntegerImageGridTensorEstimate R lo hi β c) :
      RealizableAtMost ((gridTensor A).map (Int.castRingHom R)) ⌊c*V*w⌋₊ := by
    have hmap : (gridTensor A).map (Int.castRingHom R) =
        gridTensor (fun i => (A i).map (Int.castRingHom R)) := by
      ext x y
      simp [gridTensor]
    rw [← complexity_le_iff, hmap]
    exact Nat.le_floor (h k n hn A)
  obtain ⟨s, hs, p, hp⟩ := integralCircuit_of_protectedCyclotomic (gridTensor A)
    (realize (ProtectedCyclotomic {2} 9) T ternary)
    (fun L hL ho => realize (ProtectedCyclotomic L 8) B (binary L hL ho))
  have hm := (complexity_le_iff (gridTensor A) s).mpr ⟨s, le_rfl, p, hp⟩
  apply (Nat.cast_le (α := ℝ) |>.mpr hm).trans
  simp only [Fintype.card_pi, Fintype.card_fin] at hs
  have h : (s : ℝ) ≤ 72 * (⌊T*V*w⌋₊ : ℝ) + 32 * (⌊B*V*w⌋₊ : ℝ) + 11 * V := by
    dsimp only [V]
    exact_mod_cast hs
  change (s : ℝ) ≤ _ * V * w
  have hT' := Nat.floor_le (show 0 ≤ T*V*w by positivity)
  have hB' := Nat.floor_le (show 0 ≤ B*V*w by positivity)
  nlinarith only [h, hT', hB', mul_le_mul_of_nonneg_left hw hV]

/-- The integral tensor estimate for all widths `2 ≤ n ≤ d` follows from
protected-ring estimates for the integer grids of widths `4 ≤ n ≤ d²`. -/
theorem integralTensorEstimate_of_protectedPairs {d : ℕ} {β B T : ℝ} (hd : 2 ≤ d)
    (hβ : 0 ≤ β) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (ternary : IntegerImageGridTensorEstimate (ProtectedCyclotomic {2} 9) 4 (d^2) β T)
    (binary : ∀ L : Finset ℕ, (∀ l ∈ L, Nat.Prime l) → (∀ l ∈ L, Odd l) →
      IntegerImageGridTensorEstimate (ProtectedCyclotomic L 8) 4 (d^2) β B) :
    BoundedGridTensorEstimate ℤ 2 d β (2 * (72*T + 32*B + 11)) :=
  boundedGridTensorEstimate_of_paired hd hβ (by positivity)
    (boundedGridTensorEstimate_of_protectedGrids hβ hB hT ternary binary)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_SynchronizedKernelCost
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circuit cost of synchronized local kernel words

All local words run one Fourier stage at a time across the tensor factors.
The monomial slots collapse to free global scaled readouts.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R]

private theorem kernelMonomial_free {J : Type} [DecidableEq J]
    (e : Equiv.Perm J) (c : J → R) : RealizableAtMost (kernelMonomial e c) 0 := by
  let q : Circuit R J J 0 := ⟨.nil, fun j => .scaled (c j) (.inl (e j))⟩
  refine ⟨0, le_rfl, q, ?_⟩
  ext i j
  rw [Circuit.matrix_apply]
  by_cases h : e i = j <;>
    simp [q, Circuit.eval, Readout.eval, kernelMonomial, h]

variable {ι : Type} [Fintype ι] {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

omit [∀ i, Fintype (I i)] in
private theorem kernelMonomial_grid_free (e : ∀ i, Equiv.Perm (I i)) (c : ∀ i, I i → R) :
    RealizableAtMost (gridTensor fun i => kernelMonomial (e i) (c i)) 0 := by
  classical
  let q := Equiv.piCongrRight e
  let a := fun x : ∀ i, I i => ∏ i, c i (x i)
  convert kernelMonomial_free q a using 1
  all_goals try with_reducible_and_instances rfl
  ext x y
  change (∏ i, if e i (x i) = y i then c i (x i) else 0) =
    if q x = y then a x else 0
  by_cases h : q x = y
  · subst y
    simp [q, a]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, e i (x i) ≠ y i := not_forall.mp fun h' => h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem KernelWord.grid_cost {p n S : ℕ} {ζ : R} {A : ∀ i, Matrix (I i) (I i) R}
    (h : ∀ i, KernelWord p ζ n (A i))
    (hF : ∀ (F : ∀ i, Matrix (I i) (I i) R), (∀ i, PrimeFourierSectors p ζ (F i)) →
      RealizableAtMost (gridTensor F) S) : RealizableAtMost (gridTensor A) (n * S) := by
  classical
  induction n generalizing A with
  | zero =>
    rw [show A = fun i => 1 from funext fun i => (h i : A i = 1), gridTensor_one, Nat.zero_mul]
    exact kernelMonomial_free (Equiv.refl _) (fun _ => 1)
  | succ n ih =>
    choose e c F P hF' hP hdec using h
    have hstage (i) : Nonempty (PrimeFourierSectors p ζ (F i)) := by
      rcases hF' i with hi | hi
      · rw [hi]
        exact ⟨PrimeFourierSectors.one p ζ _⟩
      · exact hi
    rw [show A = _ from funext hdec, gridTensor_mul, gridTensor_mul]
    simpa [Nat.succ_mul, Nat.add_comm] using
      (((hF F (fun i => (hstage i).some)).mul (kernelMonomial_grid_free e c)).mul (ih hP))

/-- Each synchronized slot costs at most the per-sector transform estimate
times the full tensor volume, independently of the matrices in the word. -/
theorem KernelWord.grid_bound [DecidableEq ι] {p n : ℕ} {ζ : R} {A : ∀ i, Matrix (I i) (I i) R}
    (h : ∀ i, KernelWord p ζ n (A i)) {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hcost : ∀ k ≤ Fintype.card ι, (complexity (primeTransform p k ζ) : ℝ) ≤
      C * (p : ℝ)^k * (1 + (k : ℝ))^β) :
    (complexity (gridTensor A) : ℝ) ≤
      (n*C) * (Fintype.card (∀ i, I i) : ℝ) * (1 + (Fintype.card ι : ℝ))^β := by
  let S := C * (Fintype.card (∀ i, I i) : ℝ) * (1 + (Fintype.card ι : ℝ))^β
  have hs := KernelWord.grid_cost (S := ⌊S⌋₊) h (fun F D =>
    (complexity_le_iff _ _).mp (Nat.le_floor (primeFourierSectors_grid_bound D hβ hC hcost)))
  have hnat := (complexity_le_iff _ _).mpr hs
  have hS : 0 ≤ S := by dsimp [S] <;> positivity
  calc
    _ ≤ (n : ℝ) * (⌊S⌋₊ : ℝ) := by exact_mod_cast hnat
    _ ≤ (n : ℝ) * S := by gcongr; exact Nat.floor_le hS
    _ = _ := by dsimp [S] <;> ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedTensorSynthesis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform tensor circuits from protected local transvections

Local elimination gives two lists of unit transvections around one diagonal.
Padding to the length at the maximum dimension lets every factor share
the same sequence of Fourier stages.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Lift a bounded-slot implementation of each unit transvection to a
protected circuit for any list of prescribed integer matrices. -/
theorem integerImageGridTensorEstimate_of_unit_words {P : Finset ℕ}
    (hP : ∀ l ∈ P, Nat.Prime l) {R : Type*} [CommRing R] [Algebra (protectedRationals P) R]
    (split : ∀ x : R, ∃ y, IsUnit y ∧ IsUnit (x-y)) {p lo hi t : ℕ} {ζ : R}
    (words : ∀ m : ℕ, lo ≤ m → m ≤ hi → ∀ T : Matrix.TransvectionStruct (Fin m) R,
      IsUnit T.c → KernelWord p ζ t T.toMatrix)
    {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hc : ∀ k : ℕ, (complexity (primeTransform p k ζ) : ℝ) ≤ C * (p : ℝ)^k * (1+(k : ℝ))^β) :
    IntegerImageGridTensorEstimate R lo hi β (((t * (4 * hi^2) + 1 : ℕ) : ℝ) * C) := by
  intro k n hn A
  have hw (i : Fin k) : KernelWord p ζ (t * (4 * hi^2) + 1) ((A i).map (Int.castRingHom R)) := by
    obtain ⟨L, L', D, hlen, hu, hu', hd⟩ := exists_integral_unit_shear_factorization hP split (A i)
    have hs := words (n i) (hn i).1 (hn i).2
    apply KernelWord.of_factorization L L' D _ hd
      (fun T hT => hs T (hu T hT)) (fun T hT => hs T (hu' T hT))
    refine hlen.trans ?_
    simp only [Fintype.card_fin]
    gcongr
    exact (hn i).2
  simpa only [Fintype.card_pi, Fintype.card_fin] using KernelWord.grid_bound hw hβ hC
    (fun k _ => hc k)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_BinaryTensorSynthesis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded-width integral tensors over the protected eighth-root extension -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Each transvection with unit coefficient on a chosen pair of registers
in the protected eighth-root extension uses seven synchronized slots. -/
theorem protectedEighth_unitTransvection {P : Finset ℕ} (hodd : ∀ q ∈ P, Odd q)
    {m : ℕ} (hm : 2 ≤ m) (T : Matrix.TransvectionStruct (Fin m) (ProtectedCyclotomic P 8))
    (hT : IsUnit T.c) :
    KernelWord 2 (-1 : ProtectedCyclotomic P 8) 7 T.toMatrix := by
  let : IsDomain (ProtectedCyclotomic P 8) := protectedCyclotomic_isDomain P 8 (by decide)
  have h₂ : IsUnit (2 : ProtectedCyclotomic P 8) := protectedCyclotomic_isUnit 8 (d := 2)
    (by decide) (fun q hq => Nat.coprime_two_right.mpr (hodd q hq))
  have h := protectedHadamard_unitTransvection_kernelWord
    (protectedCyclotomic_primitive P 8 (by decide)) h₂ hT.unit
  rw [IsUnit.unit_spec] at h
  exact h.transvection_of_card_le (by decide) T.hij (by simpa using hm)

/-- A uniform binary Fourier tensor estimate gives a bound for all integral
local matrices on widths between `lo` and `hi`. The resulting constant is
independent of their entries, their count, and the protected odd primes. -/
theorem protectedBinary_integerImageGridTensorEstimate {P : Finset ℕ}
    (hP : ∀ q ∈ P, Nat.Prime q) (hodd : ∀ q ∈ P, Odd q) {lo hi : ℕ} (hlo : 2 ≤ lo)
    {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hc : ∀ k : ℕ, (complexity (primeTransform 2 k (-1 : ProtectedCyclotomic P 8)) : ℝ) ≤
      C * (2 : ℝ)^k * (1 + (k : ℝ))^β) :
    IntegerImageGridTensorEstimate (ProtectedCyclotomic P 8) lo hi β
      (((7 * (4 * hi^2) + 1 : ℕ) : ℝ) * C) :=
  integerImageGridTensorEstimate_of_unit_words hP (exists_unit_split_protected_eighth hP hodd)
    (fun _ hm _ T => protectedEighth_unitTransvection hodd (hlo.trans hm) T) hβ hC hc

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeClockProduct
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Products around a cyclic clock -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Fin.NatCast

variable {R : Type*} {b : ℕ} [NeZero b]

/-- Starting at any clock position visits every label exactly once. -/
theorem prod_clock_shift [CommMonoid R] (v : Fin b → R) (r : Fin b) :
    ∏ k ∈ Finset.range b, v (r + (k : Fin b)) = ∏ t, v t := by
  rw [← Fin.prod_univ_eq_prod_range]
  simpa using Equiv.prod_comp (Equiv.addLeft r) v

/-- Multiplication by a `b`-th root of unity increments its clock exponent. -/
theorem pow_clock_succ [Monoid R] (ξ : R) (hξ : ξ ^ b = 1) (r : Fin b) :
    ξ ^ (r + 1 : Fin b).val = ξ * ξ ^ r.val := by
  rw [← pow_succ']
  have hmod : (r + 1 : Fin b).val = (r.val + 1) % b := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rw [hmod]
  conv_rhs => rw [← Nat.mod_add_div (r.val + 1) b, pow_add, pow_mul, hξ, one_pow, mul_one]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimePencilCoefficients
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gaussian binomial coefficients at a primitive root of unity

The coefficient of an ordered monomial in a power of two quantum-commuting
variables obeys the Gaussian Pascal recurrence. A denominator-free identity
gives its vanishing in every interior position of a primitive-order row.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section Semiring
variable {K : Type*} [Semiring K] (q : K)

theorem quantumBinom_succ_succ (n k : ℕ) : quantumBinom q (n + 1) (k + 1) =
    q ^ (k + 1) * quantumBinom q n (k + 1) + quantumBinom q n k := rfl

theorem quantumBinom_eq_zero_of_lt {n k : ℕ} (hk : n < k) : quantumBinom q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [quantumBinom_succ_succ, ih (show n < k + 1 by omega), ih (show n < k by omega)]

@[simp] theorem quantumBinom_self (n : ℕ) : quantumBinom q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [quantumBinom_succ_succ, quantumBinom_eq_zero_of_lt q (Nat.lt_succ_self n), ih]

end Semiring

section CommRing
variable {K : Type*} [CommRing K] (q : K)

/-- Ratio between adjacent Gaussian coefficients without division. -/
theorem quantumBinom_ratio (n k : ℕ) (hk : k ≤ n) :
    (q ^ (k + 1) - 1) * quantumBinom q n (k + 1) =
      (q ^ (n - k) - 1) * quantumBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    by_cases he : k = n + 1
    · subst k
      simp [quantumBinom_eq_zero_of_lt q (Nat.lt_succ_self (n + 1))]
    have hkn : k ≤ n := by omega
    cases k with
    | zero =>
      have h := ih 0 (Nat.zero_le n)
      simp only [zero_add, pow_one, Nat.sub_zero, quantumBinom_zero_right, mul_one] at h ⊢
      rw [quantumBinom_succ_succ, pow_one, quantumBinom_zero_right, pow_succ]
      linear_combination q * h
    | succ k =>
      have hl := ih (k + 1) hkn
      have hr := ih k (by omega)
      have hpow₁ : q ^ (k + 2) * q ^ (n - (k + 1)) = q ^ (n + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hpow₂ : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [quantumBinom_succ_succ, Nat.succ_sub_succ_eq_sub]
      linear_combination q ^ (k + 2) * hl + hr +
        (hpow₁ - hpow₂) * quantumBinom q n (k + 1)

/-- Consecutive rows of the Gaussian binomial triangle satisfy a denominator-free identity. -/
theorem quantumBinom_mul_pred (n k : ℕ) (hk : k ≤ n) :
    (q ^ (k + 1) - 1) * quantumBinom q (n + 1) (k + 1) =
      (q ^ (n + 1) - 1) * quantumBinom q n k := by
  have hp : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [quantumBinom_succ_succ]
  linear_combination q ^ (k + 1) * quantumBinom_ratio q n k hk + hp * quantumBinom q n k

end CommRing

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimePencil
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Potter's identity for the matrix pencil

Normal ordering at a central scalar `q` gives the Gaussian binomial expansion.
At a primitive root of order `b` its mixed terms vanish. The result applies to
matrices and to other associative algebras over the coefficient domain.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section Expansion

variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] {q : K} {U V : A}

private theorem commuted_power (hVU : V * U = q • (U * V)) (k : ℕ) :
    V ^ k * U = q ^ k • (U * V ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ V, mul_assoc, hVU, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc,
      smul_smul, ← mul_assoc, pow_succ q, mul_comm q, mul_assoc]

private theorem collect_adjacent {M : Type*} [AddCommMonoid M] (n : ℕ) (a b c : ℕ → M)
    (h₀ : c 0 = a 0) (hs : ∀ k < n, c (k + 1) = a (k + 1) + b k)
    (hn : c (n + 1) = b n) :
    ∑ k ∈ Finset.range (n + 1), (a k + b k) = ∑ k ∈ Finset.range (n + 2), c k := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' a, Finset.sum_range_succ b,
    Finset.sum_range_succ c, Finset.sum_range_succ' c, h₀, hn,
    Finset.sum_congr rfl (fun k hk => hs k (Finset.mem_range.mp hk)), Finset.sum_add_distrib]
  abel

/-- Normal ordering when the reversed product picks up a scalar factor. -/
theorem quantumBinom_pow_add (hVU : V * U = q • (U * V)) (n : ℕ) :
    (U + V) ^ n = ∑ k ∈ Finset.range (n + 1),
      quantumBinom q n k • (U ^ (n - k) * V ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a k := (q ^ k * quantumBinom q n k) • (U ^ (n + 1 - k) * V ^ k)
    let b k := quantumBinom q n k • (U ^ (n - k) * V ^ (k + 1))
    let c k := quantumBinom q (n + 1) k • (U ^ (n + 1 - k) * V ^ k)
    rw [pow_succ, ih, Finset.sum_mul]
    calc
      _ = ∑ k ∈ Finset.range (n + 1), (a k + b k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : n + 1 - k = n - k + 1 := by
          have := Finset.mem_range.mp hk
          omega
        dsimp [a, b]
        rw [mul_add, smul_mul_assoc, smul_mul_assoc, mul_assoc, commuted_power hVU,
          mul_smul_comm, smul_smul, ← mul_assoc, hk', pow_succ U, pow_succ V,
          mul_comm (quantumBinom q n k), mul_assoc (U ^ (n - k)) (V ^ k) V]
      _ = ∑ k ∈ Finset.range (n + 2), c k := by
        apply collect_adjacent
        · simp [a, c, quantumBinom_zero_right]
        · intro k _
          simp only [a, b, c, quantumBinom_succ_succ, Nat.add_sub_add_right, add_smul]
        · simp [b, c, quantumBinom_self]

end Expansion

variable {K A : Type*} [CommRing K] [Semiring A] [Algebra K A]
  {q : K} {b : ℕ}

/-- When the interior Gaussian coefficients vanish, only the two pure powers survive. -/
theorem potter_pow_add_of_vanishing (hb : 0 < b)
    (hmix : ∀ k, 0 < k → k < b → quantumBinom q b k = 0) {U V : A}
    (hVU : V * U = q • (U * V)) : (U + V) ^ b = U ^ b + V ^ b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [quantumBinom_pow_add hVU, Finset.sum_range_succ, Finset.sum_range_succ']
  have hmixed : ∑ k ∈ Finset.range m,
      quantumBinom q (m + 1) (k + 1) • (U ^ ((m + 1) - (k + 1)) * V ^ (k + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have := Finset.mem_range.mp hk
    rw [hmix (k + 1) (by omega) (by omega), zero_smul]
  simp only [Nat.add_sub_add_right] at hmixed
  simp [hmixed]

/-- In an ordered family where later terms quantum-commute past all earlier ones,
the power of the pencil equals the sum of the powers of the summands. -/
theorem potter_fin_sum_of_vanishing (hb : 0 < b)
    (hmix : ∀ k, 0 < k → k < b → quantumBinom q b k = 0) {h : ℕ} (T : Fin h → A)
    (hcomm : ∀ i j, i < j → T j * T i = q • (T i * T j)) :
    (∑ i, T i) ^ b = ∑ i, T i ^ b := by
  induction h with
  | zero => simp [zero_pow hb.ne']
  | succ n ih =>
    have hVU : T (Fin.last n) * (∑ i : Fin n, T i.castSucc) =
        q • ((∑ i : Fin n, T i.castSucc) * T (Fin.last n)) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => hcomm _ _ i.castSucc_lt_last
    rw [Fin.sum_univ_castSucc T, potter_pow_add_of_vanishing hb hmix hVU, Fin.sum_univ_castSucc (fun i => T i ^ b)]
    rw [ih (fun i => T i.castSucc) (fun i j hij => hcomm _ _ hij)]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeClockShift
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Weighted clock and shift matrices for simultaneous matrix evaluation

The columns are indexed by tuples of cyclic digits. The term for digit `i`
increments that digit, multiplies by the chosen affine form for its old value,
and applies a clock factor on every earlier digit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Finset Fin.NatCast

noncomputable section

variable {R : Type*} [CommRing R]

private theorem weightedMapMatrix_mul {A : Type*} [Fintype A] [DecidableEq A]
    (f g : A → A) (w v : A → R) :
    weightedMapMatrix f w * weightedMapMatrix g v =
    weightedMapMatrix (f ∘ g) (fun c => w (g c) * v c) := by
  ext x c
  simp [weightedMapMatrix, Matrix.mul_apply, mul_ite, ite_mul]

private theorem weightedMapMatrix_pow {A : Type*} [Fintype A] [DecidableEq A]
    (f : A → A) (w : A → R) (n : ℕ) :
    weightedMapMatrix f w ^ n = weightedMapMatrix f^[n] (fun c => ∏ k ∈ range n, w (f^[k] c)) := by
  induction n with
  | zero => ext x c; by_cases hx : x = c <;> simp [weightedMapMatrix, hx]
  | succ n ih =>
    rw [pow_succ', ih, weightedMapMatrix_mul]
    rw [Function.iterate_succ']
    congr 1
    funext c
    rw [prod_range_succ, mul_comm]

private theorem smul_weightedMapMatrix {A : Type*} [DecidableEq A] (f : A → A) (w : A → R) (s : R) :
    s • weightedMapMatrix f w = weightedMapMatrix f (fun c => s * w c) := by
  ext x c
  simp [weightedMapMatrix, mul_ite]

variable {b h : ℕ} [NeZero b]

private theorem advanceDigit_iterate (i : Fin h) (x : Fin h → Fin b) (k : ℕ) (a : Fin h) :
    ((advanceDigit i)^[k] x) a = if a = i then x i + (k : Fin b) else x a := by
  induction k generalizing a with
  | zero => by_cases ha : a = i <;> simp [ha]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases ha : a = i
    · subst a
      simp [advanceDigit, ih, add_assoc]
    · simp [advanceDigit, ih, ha]

private theorem clockPrefix_iterate (ξ : R) (i : Fin h) (x : Fin h → Fin b) (k : ℕ) :
    clockPrefix ξ i ((advanceDigit i)^[k] x) = clockPrefix ξ i x := by
  apply Finset.prod_congr rfl
  intro a ha
  simp [advanceDigit_iterate, (Finset.mem_Iio.mp ha).ne]

omit [NeZero b] in
private theorem clockPrefix_period {ξ : R} (hξ : ξ ^ b = 1) (i : Fin h) (x : Fin h → Fin b) :
    clockPrefix ξ i x ^ b = 1 := by
  rw [clockPrefix, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro a _
  rw [← pow_mul, Nat.mul_comm, pow_mul, hξ, one_pow]

/-- After one full cycle of digit `i`, every row has accumulated the same product. -/
theorem qClockTerm_pow {ξ : R} (hξ : ξ ^ b = 1) (factors : Fin h → Fin b → R) (i : Fin h) :
    qClockTerm ξ factors i ^ b =
      (∏ t, factors i t) • (1 : Matrix (Fin h → Fin b) (Fin h → Fin b) R) := by
  have hstep : (advanceDigit (b := b) i)^[b] = id := by
    funext c a
    by_cases ha : a = i <;> simp [advanceDigit_iterate, ha]
  have hweights (c : Fin h → Fin b) :
      (∏ k ∈ range b, clockPrefix ξ i ((advanceDigit i)^[k] c) *
        factors i (((advanceDigit i)^[k] c) i)) = ∏ t, factors i t := by
    simp only [clockPrefix_iterate, advanceDigit_iterate, ite_true, if_true, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, clockPrefix_period hξ, one_mul]
    exact prod_clock_shift _ _
  rw [qClockTerm, weightedMapMatrix_pow, hstep]
  ext x c
  by_cases hx : x = c <;> simp [weightedMapMatrix, hx, hweights]

private theorem advanceDigit_comm {i j : Fin h} (hij : i ≠ j) :
    advanceDigit (b := b) j ∘ advanceDigit i = advanceDigit i ∘ advanceDigit j := by
  funext c t
  by_cases hi : t = i <;> by_cases hj : t = j <;>
    simp [advanceDigit, Function.comp_apply, *, Ne.symm hij]

private theorem clockPrefix_before (ξ : R) {i j : Fin h} (hij : i < j) (c : Fin h → Fin b) :
    clockPrefix ξ i (advanceDigit j c) = clockPrefix ξ i c := by
  apply prod_congr rfl
  intro k hk
  have hkj := (lt_trans (mem_Iio.mp hk) hij).ne
  simp [advanceDigit, hkj]

private theorem clockPrefix_after {ξ : R} (hξ : ξ ^ b = 1) {i j : Fin h} (hij : i < j)
    (c : Fin h → Fin b) : clockPrefix ξ j (advanceDigit i c) = ξ * clockPrefix ξ j c := by
  have hw (k : Fin h) : ξ ^ ((advanceDigit i c) k).val =
      (if i = k then ξ else 1) * ξ ^ (c k).val := by
    by_cases hk : k = i
    · subst k
      simpa [advanceDigit] using pow_clock_succ ξ hξ (c i)
    · simp [advanceDigit, hk, Ne.symm hk]
  simp only [clockPrefix, hw, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq_of_mem _ i (fun _ => ξ) (mem_Iio.mpr hij)]

/-- A later shift commutes past an earlier shift with one factor of `ξ`. -/
theorem qClockTerm_comm {ξ : R} (hξ : ξ ^ b = 1) (factors : Fin h → Fin b → R)
    {i j : Fin h} (hij : i < j) :
    qClockTerm ξ factors j * qClockTerm ξ factors i =
      ξ • (qClockTerm ξ factors i * qClockTerm ξ factors j) := by
  rw [qClockTerm, qClockTerm, weightedMapMatrix_mul, weightedMapMatrix_mul,
    smul_weightedMapMatrix, advanceDigit_comm hij.ne]
  congr 1
  funext c
  rw [clockPrefix_before ξ hij, clockPrefix_after hξ hij]
  simp [advanceDigit, hij.ne, Ne.symm hij.ne]
  ring

/-- With scalar clocks and affine weights, every entry of the term remains affine. -/
theorem qClockTerm_affine {σ : Type*} (ξ : R) (f : Fin h → Fin b → MvPolynomial σ R)
    (hf : ∀ i j, (f i j).totalDegree ≤ 1) (i : Fin h) (x y : Fin h → Fin b) :
    ((qClockTerm (MvPolynomial.C ξ) f i) x y).totalDegree ≤ 1 := by
  classical
  have hc : clockPrefix (MvPolynomial.C ξ : MvPolynomial σ R) i y =
      MvPolynomial.C (clockPrefix ξ i y) := by simp [clockPrefix, map_prod, map_pow]
  by_cases he : x = advanceDigit i y
  · simp only [qClockTerm, weightedMapMatrix, he, hc]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hf i (y i))
  · simp [qClockTerm, weightedMapMatrix, he]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCyclotomicExtension
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prime-power roots and repair nodes over the coefficient ring

Starting with a primitive prime-th root, adjoining a prime-power root of it
is a monic extension with an explicit power basis. The powers of the new
root stay distinct in every residue field. Their differences are therefore
units, as required for the Vandermonde repair of arbitrary erasure patterns.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem primeCyclotomicRoot_pow (ζ : R) (a : ℕ) :
    primeCyclotomicRoot ζ p a ^ (p ^ a) = algebraMap R _ ζ := by
  rw [AdjoinRoot.algebraMap_eq, ← sub_eq_zero, ← AdjoinRoot.eval₂_root,
    eval₂_sub, eval₂_C, eval₂_pow, eval₂_X]

/-- The cyclotomic relation and invertibility of the prime give the exact order
after any specialization to a nontrivial ring. -/
theorem primeCyclotomicRoot_map_primitive {ζ : R} (a : ℕ)
    (hp : IsUnit (p : R)) (hpow : ζ ^ p = 1)
    (hsum : ∑ i ∈ Finset.range p, ζ ^ i = 0)
    {S : Type*} [CommRing S] [Nontrivial S] (φ : PrimeCyclotomicExtension ζ p a →+* S) :
    IsPrimitiveRoot (φ (primeCyclotomicRoot ζ p a)) (p ^ (a + 1)) := by
  let ψ := φ.comp (algebraMap R (PrimeCyclotomicExtension ζ p a))
  have he : φ (primeCyclotomicRoot ζ p a) ^ (p ^ a) = ψ ζ := by
    rw [← map_pow, primeCyclotomicRoot_pow]
    rfl
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow
  · rw [he]
    intro hz
    have hx := congrArg ψ hsum
    simp only [map_sum, map_pow, hz, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, map_zero] at hx
    exact (by simpa using (hp.map ψ).ne_zero : (p : S) ≠ 0) hx
  · rw [pow_succ, pow_mul, he, ← map_pow, hpow, map_one]

/-- The consecutive powers of the new root give pairwise unit differences,
including over base rings with nontrivial residue characteristics. -/
theorem primeCyclotomicNodes_pairwise_of_sum {ζ : R} (a : ℕ)
    (hp : IsUnit (p : R)) (hpow : ζ ^ p = 1)
    (hsum : ∑ i ∈ Finset.range p, ζ ^ i = 0) {W : ℕ} (hW : W ≤ p ^ (a + 1)) :
    Pairwise (fun i j : Fin W => IsUnit
      (primeCyclotomicRoot ζ p a ^ i.val - primeCyclotomicRoot ζ p a ^ j.val)) := by
  classical
  intro i j hij
  by_contra h
  obtain ⟨I, hI, hm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr h)
  let : I.IsMaximal := hI
  let φ := Ideal.Quotient.mk I
  have hm' := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have eq : φ (primeCyclotomicRoot ζ p a) ^ i.val = φ (primeCyclotomicRoot ζ p a) ^ j.val := by
    simpa only [map_sub, map_pow, sub_eq_zero] using hm'
  exact hij (Fin.ext ((primeCyclotomicRoot_map_primitive a hp hpow hsum φ).pow_inj
    (i.isLt.trans_le hW) (j.isLt.trans_le hW) eq))

private theorem adjoinRoot_nontrivial_of_monic_Q556_p2 {R : Type*} [CommRing R] [Nontrivial R]
    {f : Polynomial R} (hf : f.Monic) (h : 0 < f.degree) : Nontrivial (AdjoinRoot f) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top, hf.isUnit_iff]
  rintro rfl
  simp at h

theorem primeCyclotomicExtension_nontrivial [Nontrivial R] (ζ : R) (a : ℕ) :
    Nontrivial (PrimeCyclotomicExtension ζ p a) := by
  have hpos := pow_pos (Fact.out : p.Prime).pos a
  apply adjoinRoot_nontrivial_of_monic_Q556_p2 (monic_X_pow_sub_C ζ hpos.ne')
  exact natDegree_pos_iff_degree_pos.mp (by rwa [natDegree_X_pow_sub_C])

/-- Raising the extension generator to the complementary prime power gives the
smaller clock root, with unit differences from one in all interior powers. -/
theorem primeCyclotomicRoot_power_data [Nontrivial R] {ζ : R} (a k : ℕ)
    (hk : k ≤ a + 1) (hp : IsUnit (p : R)) (hpow : ζ ^ p = 1)
    (hsum : ∑ i ∈ Finset.range p, ζ ^ i = 0) :
    let ξ := primeCyclotomicRoot ζ p a ^ p ^ (a + 1 - k)
    IsPrimitiveRoot ξ (p ^ k) ∧ ∀ i, 0 < i → i < p ^ k → IsUnit (ξ ^ i - 1) := by
  let : Nontrivial (PrimeCyclotomicExtension ζ p a) := primeCyclotomicExtension_nontrivial ζ a
  have hη := primeCyclotomicRoot_map_primitive a hp hpow hsum (RingHom.id _)
  let e := p ^ (a + 1 - k)
  have he : 0 < e := pow_pos (Fact.out : p.Prime).pos _
  have htotal : p ^ (a + 1) = e * p ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  refine ⟨hη.pow (pow_pos (Fact.out : p.Prime).pos _) htotal, ?_⟩
  intro i hi hlt
  have hindex : e * i < p ^ (a + 1) := by rw [htotal]; exact Nat.mul_lt_mul_of_pos_left hlt he
  have hz : 0 < p ^ (a + 1) := pow_pos (Fact.out : p.Prime).pos _
  have hne : (⟨e*i, hindex⟩ : Fin (p ^ (a + 1))) ≠ ⟨0, hz⟩ := by
    intro hh
    exact (Nat.mul_pos he hi).ne' (congrArg Fin.val hh)
  simpa only [← pow_mul, pow_zero] using
    (primeCyclotomicNodes_pairwise_of_sum a hp hpow hsum le_rfl hne)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCyclotomicPencil
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clock pencils over prime-power root extensions

In a finite free coefficient algebra the ring may have zero divisors.
The differences of powers of the new root are units, which suffices for
both Fourier orthogonality and cancellation in the Gaussian binomial identity.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R] {ξ : R} {b : ℕ}

/-- The Gaussian coefficients vanish in the interior even when the coefficient
ring has zero divisors, provided the differences of powers are units. -/
theorem quantumBinom_eq_zero_of_units (hpow : ξ ^ b = 1)
    (hunit : ∀ k, 0 < k → k < b → IsUnit (ξ ^ k - 1)) {k : ℕ} (hk : 0 < k) (hlt : k < b) :
    quantumBinom ξ b k = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  apply (hunit _ hk hlt).mul_right_inj.mp
  simpa only [hpow, sub_self, zero_mul, mul_zero] using quantumBinom_mul_pred ξ n k (by omega)

/-- The affine clock pencil over any coefficient ring carrying these roots. -/
theorem qClock_sum_pow_of_units [NeZero b] {h : ℕ} (hpow : ξ ^ b = 1)
    (hunit : ∀ k, 0 < k → k < b → IsUnit (ξ ^ k - 1)) (factors : Fin h → Fin b → R) :
    (∑ i, qClockTerm ξ factors i) ^ b =
      (∑ i, ∏ t, factors i t) • (1 : Matrix (Fin h → Fin b) (Fin h → Fin b) R) := by
  rw [potter_fin_sum_of_vanishing (NeZero.pos b) (fun _ => quantumBinom_eq_zero_of_units hpow hunit)
    _ (fun i j hij => qClockTerm_comm hpow factors hij)]
  simp only [qClockTerm_pow hpow, Finset.sum_smul]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeMonomialFactors
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded-degree polynomials as sums of fixed-length products -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MvPolynomial
noncomputable section

variable {K σ : Type*} [CommRing K] [Nontrivial K]

/-- Including a scalar in one factor and padding by ones gives exactly `b`
affine factors even for constant terms and monomials of degree exactly `b`. -/
theorem monomial_eq_prod_affine {d : σ →₀ ℕ} (c : K) {b : ℕ} (hb : 0 < b)
    (hd : d.sum (fun _ n => n) ≤ b) :
    ∃ f : Fin b → MvPolynomial σ K, (∀ i, (f i).totalDegree ≤ 1) ∧ monomial d c = ∏ i, f i := by
  classical
  have aux (m : Multiset σ) : ∀ n : ℕ, 0 < n → m.card ≤ n →
      ∃ f : Fin n → MvPolynomial σ K, (∀ i, (f i).totalDegree ≤ 1) ∧
        monomial m.toFinsupp c = ∏ i, f i := by
    induction m using Multiset.induction_on with
    | empty =>
      intro n hn _
      let j : Fin n := ⟨0, hn⟩
      refine ⟨fun i => if j = i then C c else 1, ?_, ?_⟩
      · intro i
        by_cases hi : j = i <;> simp [hi]
      · simp [Multiset.toFinsupp_zero, ← C_apply]
    | cons a m ih =>
      rintro (_ | n) hn hm
      · omega
      by_cases hn0 : n = 0
      · subst n
        refine ⟨fun _ => monomial (a ::ₘ m).toFinsupp c, ?_, by simp⟩
        intro _
        apply (totalDegree_monomial_le _ _).trans
        simpa only [← Finsupp.card_toMultiset, Multiset.toFinsupp_toMultiset] using hm
      · obtain ⟨f, hdeg, hf⟩ := ih n (Nat.pos_of_ne_zero hn0) (by simpa using hm)
        refine ⟨Fin.cons (X a) f, ?_, ?_⟩
        · intro i
          exact Fin.cases (by simp) (fun j => hdeg j) i
        · rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, ← hf]
          rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
            X, monomial_mul_monomial, one_mul]
  simpa only [Finsupp.toMultiset_toFinsupp] using aux d.toMultiset b hb
    (by simpa only [Finsupp.card_toMultiset, Function.id_def] using hd)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeQuery
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The quadratic query on two Fourier digits

The positive-sign transform uses the phase `ζ^(xX)`. Summing the
quadratic multiplier in both frequencies gives a scaled Fourier matrix
with the input digits exchanged and one diagonal phase on each side.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Kronecker

variable {ℓ : ℕ} [NeZero ℓ]

section Coefficients
variable {K : Type*} [CommRing K] {ζ : K}

theorem digitPhase_apply (hζ : IsPrimitiveRoot ζ ℓ) (x : ZMod ℓ) :
    digitPhase hζ x = ζ ^ x.val := rfl

/-- Translating the frequency sum by one multiplies it by `ζ^b`. A unit
difference therefore annihilates the sum only when the sum vanishes. -/
theorem digitPhase_orthogonality_of_unit_sub (hζ : IsPrimitiveRoot ζ ℓ)
    (hu : ∀ n : ℕ, 0 < n → n < ℓ → IsUnit (ζ ^ n - 1)) (b : ZMod ℓ) :
    ∑ z : ZMod ℓ, digitPhase hζ (z * b) = if b = 0 then (ℓ : K) else 0 := by
  by_cases hb : b = 0
  · simp [hb, ZMod.card]
  rw [ite_eq_right hb]
  let S := ∑ z : ZMod ℓ, digitPhase hζ (z * b)
  have hshift : digitPhase hζ b * S = S := calc
    _ = ∑ z : ZMod ℓ, digitPhase hζ ((1 + z) * b) := by
      simp [S, add_mul, AddChar.map_add_eq_mul, Finset.mul_sum]
    _ = S := Equiv.sum_comp (Equiv.addLeft (1 : ZMod ℓ)) (fun z : ZMod ℓ => digitPhase hζ (z * b))
  apply (hu b.val (ZMod.val_pos.mpr hb) b.val_lt).isRegular.left
  change (ζ^b.val - 1) * S = (ζ^b.val - 1) * 0
  rw [sub_mul, ← digitPhase_apply hζ b, hshift, one_mul, sub_self, mul_zero]

theorem PrimeSpectrumOrthogonal.of_unit_sub (hζ : IsPrimitiveRoot ζ ℓ)
    (hu : ∀ n : ℕ, 0 < n → n < ℓ → IsUnit (ζ ^ n - 1)) : PrimeSpectrumOrthogonal hζ :=
  ⟨digitPhase_orthogonality_of_unit_sub hζ hu⟩

/-- Summing a frequency digit produces a Kronecker delta at zero. -/
theorem digitPhase_orthogonality (hζ : IsPrimitiveRoot ζ ℓ) [h : PrimeSpectrumOrthogonal hζ]
    (b : ZMod ℓ) :
    ∑ z : ZMod ℓ, digitPhase hζ (z * b) = if b = 0 then (ℓ : K) else 0 :=
  h.sum_eq b

/-- The unnormalized sum, including for the manuscript's cyclotomic coefficient ring. -/
theorem sum_quadratic_query_phase (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (a : (ZMod ℓ)ˣ)
    (x y s t : ZMod ℓ) :
    (∑ X : ZMod ℓ, ∑ Z : ZMod ℓ,
      digitPhase hζ ((x - s) * X + (y - t) * Z + (a : ZMod ℓ) * X * Z)) =
        digitPhase hζ ((x - s) * ((a⁻¹ : (ZMod ℓ)ˣ) * (t - y))) * (ℓ : K) := by
  let freq : ZMod ℓ := (a⁻¹ : (ZMod ℓ)ˣ) * (t - y)
  have inner (X : ZMod ℓ) :
      (∑ Z : ZMod ℓ, digitPhase hζ ((x - s) * X + (y - t) * Z + (a : ZMod ℓ) * X * Z)) =
        if X = freq then digitPhase hζ ((x - s) * X) * (ℓ : K) else 0 := by
    have phase (Z : ZMod ℓ) :
        (x - s) * X + (y - t) * Z + (a : ZMod ℓ) * X * Z =
          (x - s) * X + Z * ((a : ZMod ℓ) * X - (t - y)) := by ring
    simp_rw [phase, AddChar.map_add_eq_mul]
    rw [← Finset.mul_sum, digitPhase_orthogonality]
    have heq : (a : ZMod ℓ) * X - (t - y) = 0 ↔ X = freq := by
      rw [sub_eq_zero, eq_comm, ← a.inv_mul_eq_iff_eq_mul, eq_comm]
    by_cases hX : X = freq
    · rw [ite_eq_left hX, ite_eq_left (heq.mpr hX)]
    · rw [ite_eq_right hX, ite_eq_right (heq.not.mpr hX), mul_zero]
  simp_rw [inner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true, freq]

end Coefficients

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimePredictor
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.mem_exceptionalShiftRowIndices _root_.OAI.LinearAlgebra.FiniteFourier.mem_exceptionalShiftRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The bounded-degree predictor for the window of digit counts

For fixed shifts of the prime-order queries, a linear combination of their
powers detects each shifted residue. Coefficient extraction from the integral
binomial series then produces the predictor without division by factorials.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open MvPolynomial
variable {ℓ m : ℕ} [NeZero ℓ] {K : Type*} [CommRing K] {ζ : K}

private theorem residueIndicator_degree (hζ : IsPrimitiveRoot ζ ℓ) (j : Fin m) (β u : ZMod ℓ) :
    (residueIndicator hζ j β u).totalDegree ≤ 1 := by
  unfold residueIndicator
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  cases subsingleton_or_nontrivial K with
  | inl h =>
    simp [Subsingleton.elim (ite _ _ _) (0 : QueryPolynomial ℓ m K)]
  | inr h => split <;> simp

private theorem eval_residueIndicator (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hu : IsUnit (ℓ : K)) (k : Fin m → ZMod ℓ)
    (j : Fin m) (β u : ZMod ℓ) :
    eval (queryPowerValues hζ k) (residueIndicator hζ j β u) =
      if k j + β = u then 1 else 0 := by
  let e := eval (queryPowerValues hζ k)
  have term (a : ZMod ℓ) :
      e (C (digitPhase hζ (a * (β-u))) * (if a = 0 then 1 else X (j,a))) =
        digitPhase hζ (a * (k j + β-u)) := by
    by_cases ha : a = 0
    · simp [e, ha]
    · simp only [e, ite_eq_right_iff.mpr (fun h => (ha h).elim), map_mul, eval_C, eval_X, queryPowerValues,
        ← AddChar.map_add_eq_mul]
      congr 1
      ring
  change e _ = _
  unfold residueIndicator
  rw [map_mul, map_sum, Finset.sum_congr rfl (fun a _ => term a),
    PrimeSpectrumOrthogonal.sum_eq (hζ := hζ)]
  by_cases h : k j + β = u <;> simp [e, sub_eq_zero, h, Ring.inverse_mul_cancel _ hu]

private theorem weightedDegree_mul {σ : Type*} {P Q : PowerSeries (MvPolynomial σ K)}
    (hP : weightedDegree P) (hQ : weightedDegree Q) : weightedDegree (P * Q) := by
  intro d
  rw [PowerSeries.coeff_mul]
  apply totalDegree_finsetSum_le
  intro ab hab
  exact (totalDegree_mul ..).trans <|
    (Nat.add_le_add (hP ab.1) (hQ ab.2)).trans_eq (Finset.HasAntidiagonal.mem_antidiagonal.mp hab)

private theorem weightedDegree_binomial {σ : Type*} (z : ℤ) :
    weightedDegree (PowerSeries.binomialSeries (MvPolynomial σ K) z) := by
  intro d
  rw [PowerSeries.binomialSeries_coeff, zsmul_eq_mul, mul_one]
  exact (totalDegree_C ((Ring.choose z d : ℤ) : K)).le.trans (Nat.zero_le d)

private theorem weightedDegree_count (hζ : IsPrimitiveRoot ζ ℓ) (j : Fin m) (β : ZMod ℓ) :
    weightedDegree (countSeries hζ j β) := by
  intro d
  rw [countSeries, PowerSeries.coeff_mk]
  split
  · simp
  · apply totalDegree_finsetSum_le
    intro u _
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C, zero_add]
    exact (residueIndicator_degree hζ j β u).trans (by omega)

/-- Coefficient h of the shifted generating series has query degree at most h. -/
private theorem weightedDegree_series (hζ : IsPrimitiveRoot ζ ℓ) (β : Fin m → ZMod ℓ) (u : ℤ) :
    weightedDegree (PowerSeries.binomialSeries (QueryPolynomial ℓ m K) (-u) *
      ∏ j, countSeries hζ j (β j)) := by
  apply weightedDegree_mul (weightedDegree_binomial _)
  apply Finset.prod_induction _ _ (fun _ _ h₁ h₂ => weightedDegree_mul h₁ h₂)
  · simpa using (weightedDegree_binomial (K := K) (σ := Fin m × ZMod ℓ) 0)
  · intro j _
    exact weightedDegree_count hζ j (β j)

private theorem eval_countSeries (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hu : IsUnit (ℓ : K)) (k β : Fin m → ZMod ℓ) (j : Fin m) :
    PowerSeries.map (eval (queryPowerValues hζ k)) (countSeries hζ j (β j)) =
      PowerSeries.binomialSeries K ((k j + β j).val : ℤ) := by
  ext d
  rw [PowerSeries.coeff_map, countSeries, PowerSeries.coeff_mk,
    PowerSeries.binomialSeries_coeff, Ring.choose_natCast, natCast_zsmul,
    nsmul_eq_mul, mul_one]
  split
  · rename_i hd
    simp [hd]
  · simp only [map_sum, map_mul, eval_C, eval_residueIndicator hζ hu, mul_ite, mul_one, mul_zero]
    simp

theorem countPredictor_totalDegree (hζ : IsPrimitiveRoot ζ ℓ) (β : Fin m → ZMod ℓ) (u : ℤ) (D : ℕ) :
    (countPredictor hζ β u D).totalDegree ≤ D := by
  unfold countPredictor
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro h hh
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  exact (weightedDegree_series hζ β u h).trans (by simpa using Finset.mem_range.mp hh)


private theorem eval_count_series_product (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hu : IsUnit (ℓ : K)) (k β : Fin m → ZMod ℓ) (u : ℤ) :
    PowerSeries.map (eval (queryPowerValues hζ k))
      (PowerSeries.binomialSeries (QueryPolynomial ℓ m K) (-u) *
        ∏ j, countSeries hζ j (β j)) =
      PowerSeries.binomialSeries K ((shiftedCount k β : ℤ) - u) := by
  let e := eval (queryPowerValues hζ k)
  have hmap : PowerSeries.map e
      (PowerSeries.binomialSeries (QueryPolynomial ℓ m K) (-u)) =
        PowerSeries.binomialSeries K (-u) := by
    ext t
    simp [PowerSeries.coeff_map, e, zsmul_eq_mul]
  have hprod (s : Finset (Fin m)) : (∏ j ∈ s, PowerSeries.binomialSeries K ((k j + β j).val : ℤ)) =
      PowerSeries.binomialSeries K (∑ j ∈ s, ((k j + β j).val : ℤ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.binomialSeries_add, ih]
  rw [map_mul, map_prod, hmap]
  simp_rw [eval_countSeries hζ hu]
  rw [hprod, ← PowerSeries.binomialSeries_add]
  congr 1
  simp [shiftedCount, sub_eq_add_neg, add_comm]

/-- On every frequency whose shifted count lies inside the integer window,
the predictor is the exact product of the query eigenvalues. -/
theorem eval_countPredictor_of_orthogonal (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hu : IsUnit (ℓ : K)) (k β : Fin m → ZMod ℓ)
    {u : ℤ} {D : ℕ} (hlo : u ≤ shiftedCount k β) (hhi : (shiftedCount k β : ℤ) ≤ u + D) :
    eval (queryPowerValues hζ k) (countPredictor hζ β u D) =
      ∏ j, digitPhase hζ (k j) := by
  let n := ((shiftedCount k β : ℤ) - u).toNat
  have hn : (n : ℤ) = (shiftedCount k β : ℤ) - u := Int.toNat_of_nonneg (sub_nonneg.mpr hlo)
  have hD : n ≤ D := by omega
  let P := PowerSeries.binomialSeries (QueryPolynomial ℓ m K) (-u) * ∏ j, countSeries hζ j (β j)
  have hcoeff (d : ℕ) : eval (queryPowerValues hζ k) (PowerSeries.coeff d P) =
      (n.choose d : K) := by
    rw [← PowerSeries.coeff_map]
    dsimp only [P]
    rw [eval_count_series_product hζ hu, ← hn, PowerSeries.binomialSeries_coeff,
      Ring.choose_natCast, natCast_zsmul, nsmul_eq_mul, mul_one]
  have hsum : ∑ h ∈ Finset.range (D+1), (ζ-1)^h * (n.choose h : K) = ζ^n := by
    calc
      _ = ∑ h ∈ Finset.range (n+1), (ζ-1)^h * (n.choose h : K) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i _ hi
        simp [Nat.choose_eq_zero_of_lt (by simpa using hi : n < i)]
      _ = ((ζ-1)+1)^n := by rw [add_pow]; simp
      _ = _ := by rw [sub_add_cancel]
  change eval _ (C _ * ∑ h ∈ Finset.range (D+1), C _ * PowerSeries.coeff h P) = _
  simp only [map_mul, map_sum, eval_C, hcoeff, hsum]
  have hphase : digitPhase hζ (n : ZMod ℓ) = ζ^n := AddChar.zmodChar_apply' _ _
  have hprod (s : Finset (Fin m)) : ∏ j ∈ s, digitPhase hζ (k j) = digitPhase hζ (∑ j ∈ s, k j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, AddChar.map_add_eq_mul, ih]
  rw [← hphase, ← AddChar.map_add_eq_mul, hprod]
  congr 1
  have hz : (n : ZMod ℓ) = (shiftedCount k β : ZMod ℓ) - (u : ZMod ℓ) := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod ℓ)) hn
  rw [hz]
  simp [shiftedCount, Finset.sum_add_distrib]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeMatrixRoot
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix evaluation of a bounded-degree polynomial

The construction uses common-width blocks for a finite family of polynomials.
A block width is `b^h`, including width one when the family has no monomials.
Every block row is an independent input.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MvPolynomial Matrix
noncomputable section

/-- The polynomial matrix identity remains valid under arbitrary specialization.
The target ring may have zero divisors. -/
theorem specialize_matrix_root {A R I : Type*} [CommRing A] [CommRing R] [Fintype I] [DecidableEq I]
    (g : A →+* R) {L : Matrix I I A} {p : A} {b : ℕ} (hL : L ^ b = p • 1) :
    (L.map g) ^ b = g p • 1 := by
  rw [← Matrix.map_pow, hL]
  ext i j
  by_cases hij : i = j <;> simp [hij]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeAffineStage
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient matrices for the predictor's pencil stages -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MvPolynomial Matrix Finset
noncomputable section

private theorem affine_expansion {σ K : Type*} [CommRing K] [Fintype σ] (p : MvPolynomial σ K)
    (hp : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + ∑ a, C (p.coeff (Finsupp.single a 1)) * X a := by
  classical
  ext d
  by_cases hd : d = 0
  · subst d
    simp [coeff_sum, coeff_C_mul, coeff_X]
  by_cases hsingle : ∃ i, d = Finsupp.single i 1
  · obtain ⟨a,rfl⟩ := hsingle
    simp [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, mul_ite, Ne.symm hd]
  · have hcoeff : p.coeff d = 0 := by
      apply notMem_support_iff.mp
      intro hm
      have hdeg := (le_totalDegree hm).trans hp
      have hpos : d.degree ≠ 0 := fun he => hd ((Finsupp.degree_eq_zero_iff d).mp he)
      exact hsingle ((Finsupp.sum_eq_one_iff d).mp (by
        change d.sum (fun _ k => k) ≠ 0 at hpos
        omega))
    have hne (a : σ) : Finsupp.single a 1 ≠ d := fun h => hsingle ⟨a, h.symm⟩
    simp [coeff_sum, coeff_C_mul, coeff_X, hcoeff, Ne.symm hd, hne]

/-- Every polynomial matrix with affine entries is the same fixed scalar
pencil at every assignment of the variables. -/
theorem affinePencil_coefficients {I σ K : Type*} [CommRing K] [Fintype σ]
    (L : Matrix I I (MvPolynomial σ K)) (hL : ∀ x y, (L x y).totalDegree ≤ 1) :
    ∃ (A₀ : Matrix I I K) (A : σ → Matrix I I K), ∀ q : σ → K,
      L.map (eval q) = A₀ + ∑ a, q a • A a := by
  let A₀ : Matrix I I K := fun i j => (L i j).coeff 0
  let A : σ → Matrix I I K := fun a i j => (L i j).coeff (Finsupp.single a 1)
  refine ⟨A₀, A, fun q => ?_⟩
  ext i j
  rw [Matrix.add_apply, Matrix.sum_apply]
  have h := congrArg (eval q) (affine_expansion (L i j) (hL i j))
  change eval q (L i j) = (L i j).coeff 0 + ∑ a, q a * (L i j).coeff (Finsupp.single a 1)
  simpa [mul_comm] using h

/-- Write any affine query-power matrix with only strictly positive powers,
combining all zero-power coefficients into one constant matrix. -/
theorem exists_queryPencil_coefficients {K I : Type*} [CommRing K] {ℓ m : ℕ} [NeZero ℓ]
    {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) (L : Matrix I I (MvPolynomial (Fin m × ZMod ℓ) K))
    (haff : ∀ i j, (L i j).totalDegree ≤ 1) :
    ∃ (A₀ : Matrix I I K) (A : Fin m → ZMod ℓ → Matrix I I K), ∀ k,
      L.map (eval (queryPowerValues hζ k)) =
        A₀ + ∑ j, ∑ a ∈ (univ : Finset (ZMod ℓ)).erase 0, queryPowerValues hζ k (j,a) • A j a := by
  classical
  obtain ⟨B,C,hBC⟩ := affinePencil_coefficients L haff
  refine ⟨B + ∑ j, C (j,0), fun j a => C (j,a), fun k => ?_⟩
  rw [hBC, Fintype.sum_prod_type]
  have hsplit (j : Fin m) :
      (∑ a, queryPowerValues hζ k (j,a) • C (j,a)) =
      C (j,0) + ∑ a ∈ (univ : Finset (ZMod ℓ)).erase 0, queryPowerValues hζ k (j,a) • C (j,a) := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod ℓ))]
    simp [queryPowerValues, add_comm]
  simp only [hsplit, sum_add_distrib, add_assoc]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindowMean
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mean of a uniformly shifted residue digit -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MeasureTheory ProbabilityTheory

/-- Translating a uniform residue digit preserves its mean representative. -/
theorem integral_shiftedDigit {ℓ : ℕ} [NeZero ℓ] (k : ZMod ℓ) :
    (∫ x, ((k + x).val : ℝ) ∂uniformOn (Set.univ : Set (ZMod ℓ))) = ((ℓ : ℝ) - 1) / 2 := by
  rw [integral_fintype .of_finite]
  simp only [measureReal_def, uniformOn_univ, Measure.count_singleton, one_div, ZMod.card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum]
  have shift := Equiv.sum_comp (Equiv.addLeft k) (fun x : ZMod ℓ => (x.val : ℝ))
  change (ℓ : ℝ)⁻¹ * (∑ x : ZMod ℓ, ((Equiv.addLeft k x).val : ℝ)) = _
  rw [shift]
  cases ℓ with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n + 1), (i.val : ℝ)) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ))]
    have hsum := Finset.sum_range_id_mul_two (n + 1)
    simp only [Nat.add_sub_cancel] at hsum
    have hreal : (∑ i ∈ Finset.range (n + 1), (i : ℝ)) * 2 = ((n : ℝ) + 1) * n := by
      rw [← Nat.cast_sum]
      exact_mod_cast hsum
    push_cast
    field_simp
    linarith

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindowHoeffding
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concentration of the shifted digit count

Under independent uniform shifts, the centered least representatives have
range width ℓ − 1. Hoeffding's inequality applied to their sum and its negative
gives a two-sided tail bound.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

variable {ℓ m : ℕ} [NeZero ℓ]

/-- Two-sided Hoeffding bound for the sum of the shifted least representatives. -/
theorem shiftedCount_tail (k : Fin m → ZMod ℓ)
    {B : ℝ} (hB : 0 ≤ B) :
    (uniformShiftMeasure ℓ m).real {β |
      B ≤ |(∑ j, ((k j + β j).val : ℝ)) - (m : ℝ) * ((ℓ : ℝ) - 1) / 2|} ≤
      2 * Real.exp (-2 * B ^ 2 / ((m : ℝ) * ((ℓ : ℝ) - 1) ^ 2)) := by
  let μ := uniformShiftMeasure ℓ m
  let Y (j : Fin m) (z : ZMod ℓ) : ℝ := (k j + z).val
  let X (j : Fin m) (z : ZMod ℓ) : ℝ := Y j z - ((ℓ : ℝ) - 1) / 2
  let c : ℝ≥0 := (‖(ℓ : ℝ) - 1‖₊ / 2) ^ 2
  have h : ∀ j : Fin m, HasSubgaussianMGF (fun β : Fin m → ZMod ℓ => X j (β j)) c μ := by
    intro j
    have hy (z : ZMod ℓ) : Y j z ∈ Set.Icc 0 ((ℓ : ℝ) - 1) := by
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have hz : (k j + z).val + 1 ≤ ℓ := (k j + z).val_lt
      change ((k j + z).val : ℝ) ≤ _
      exact le_sub_iff_add_le.mpr (by exact_mod_cast hz)
    have hg := hasSubgaussianMGF_of_mem_Icc
      (μ := uniformOn Set.univ) (measurable_of_finite (Y j)).aemeasurable
      (ae_of_all _ hy)
    change HasSubgaussianMGF (X j ∘ (fun β : Fin m → ZMod ℓ => β j)) c (Measure.pi fun _ => uniformOn Set.univ)
    apply HasSubgaussianMGF.of_map (measurable_pi_apply j).aemeasurable
    rw [(measurePreserving_eval (fun _ : Fin m => uniformOn (Set.univ : Set (ZMod ℓ))) j).map_eq]
    simpa only [sub_zero, X, integral_shiftedDigit (k j), Y, c] using hg
  have hind : iIndepFun (fun (j : Fin m) (β : Fin m → ZMod ℓ) => X j (β j)) μ :=
    iIndepFun_pi (μ := fun _ : Fin m => uniformOn (Set.univ : Set (ZMod ℓ)))
      (fun i => (measurable_of_finite (X i)).aemeasurable)
  let T (β : Fin m → ZMod ℓ) := ∑ j, X j (β j)
  have hsum : HasSubgaussianMGF T (∑ _ : Fin m, c) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hind (fun i _ => h i)
  have ht (β) : T β = (∑ j, ((k j + β j).val : ℝ)) - (m : ℝ) * ((ℓ : ℝ) - 1) / 2 := by
    simp [T, X, Y, Finset.sum_sub_distrib, mul_div_assoc]
  have hset : {β | B ≤ |(∑ j, ((k j + β j).val : ℝ)) - (m : ℝ) * ((ℓ : ℝ) - 1) / 2|} =
      {β | B ≤ T β} ∪ {β | B ≤ (-T) β} := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_union, ← ht, Pi.neg_apply, le_abs]
  have hℓ : (1 : ℝ) ≤ ℓ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ℓ)
  have he : -B ^ 2 / (2 * ((∑ _ : Fin m, c : ℝ≥0) : ℝ)) =
      -2 * B ^ 2 / ((m : ℝ) * ((ℓ : ℝ) - 1) ^ 2) := by
    have hd : 2 * ((∑ _ : Fin m, c : ℝ≥0) : ℝ) =
        ((m : ℝ) * ((ℓ : ℝ) - 1) ^ 2) / 2 := by
      simp [c, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hℓ)]
      ring
    rw [hd, div_div_eq_mul_div]
    ring
  rw [hset]
  apply (measureReal_union_le _ _).trans
  have hp := hsum.measure_ge_le hB
  have hn := hsum.neg.measure_ge_le hB
  rw [he] at hp hn
  linarith

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindowSize
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rounded spectral-repair window -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

/-- The exponential bound at the manuscript's rounded radius is at most `1/(2m³)`. -/
theorem repairWindow_exp_le {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) :
    2 * Real.exp (-2 * (repairWindowRadius ℓ m : ℝ) ^ 2 / (m * ((ℓ : ℝ) - 1) ^ 2)) ≤
      1 / (2 * (m : ℝ) ^ 3) := by
  let r := repairWindowR m
  let d : ℝ := (ℓ : ℝ) - 1
  let c : ℕ := ⌈Real.sqrt (2 * (m : ℝ) * r)⌉₊
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (by omega : 0 < (ℓ : ℤ) - 1)
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hradius : (repairWindowRadius ℓ m : ℝ) = d * c := by
    rw [repairWindowRadius, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have hr : 0 ≤ 2 * (m : ℝ) * r := by positivity
  have hs : 2 * (m : ℝ) * r ≤ (c : ℝ) ^ 2 := by
    calc
      _ = Real.sqrt (2 * (m : ℝ) * r) ^ 2 := (Real.sq_sqrt hr).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) _
  have he : -2 * (repairWindowRadius ℓ m : ℝ) ^ 2 / (m * d ^ 2) ≤ -4 * r := by
    apply (div_le_iff₀ (mul_pos hm₀ (sq_pos_of_pos hd))).mpr
    rw [hradius]
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg d)]
  have hc : 2 * (m : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2 * m)
  have he₂ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow : 2 * (m : ℝ) ≤ Real.exp r := by
    calc
      _ ≤ (2 : ℝ) ^ r := hc
      _ ≤ Real.exp 1 ^ r := pow_le_pow_left₀ (by norm_num) he₂ _
      _ = Real.exp r := by rw [← Real.exp_nat_mul]; simp
  have he₄ : Real.exp (-4 * r) = (Real.exp r ^ 4)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    norm_num
  calc
    _ ≤ 2 * Real.exp (-4 * r) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)
    _ = 2 / (Real.exp r) ^ 4 := by rw [he₄, div_eq_mul_inv]
    _ ≤ 2 / (2 * (m : ℝ)) ^ 4 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hpow _
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_nonneg (show 0 ≤ (m : ℝ) - 1 by exact_mod_cast (by omega : 0 ≤ (m : ℤ) - 1))
        (pow_nonneg hm₀.le 3), pow_nonneg hm₀.le 3]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindow
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.mem_exceptionalShiftRowIndices _root_.OAI.LinearAlgebra.FiniteFourier.mem_exceptionalShiftRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The exceptional shifts in the spectral-repair window

The product of the uniform coordinate laws assigns every full shift the same
weight. Its two-sided Hoeffding estimate therefore bounds the number of
exceptional rows at each frequency.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open MeasureTheory ProbabilityTheory
open scoped Classical

theorem repairWindowLower_add_degree (ℓ m : ℕ) :
    repairWindowLower ℓ m + repairWindowDegree ℓ m = repairWindowUpper ℓ m := by
  have h := Int.floor_le_ceil (repairWindowMean ℓ m)
  simp only [repairWindowDegree, repairWindowLower, repairWindowUpper,
    Int.floor_sub_natCast, Int.ceil_add_natCast]
  omega

theorem repairWindowDegree_le (ℓ m : ℕ) : repairWindowDegree ℓ m ≤ 2 * repairWindowRadius ℓ m + 1 := by
  have h := Int.ceil_le_floor_add_one (repairWindowMean ℓ m)
  simp only [repairWindowDegree, repairWindowLower, repairWindowUpper,
    Int.floor_sub_natCast, Int.ceil_add_natCast]
  omega

private theorem uniformShiftMeasure_finset {ℓ m : ℕ} [NeZero ℓ] (s : Finset (Fin m → ZMod ℓ)) :
    (uniformShiftMeasure ℓ m).real (s : Set (Fin m → ZMod ℓ)) =
      (s.card : ℝ) / (ℓ : ℝ) ^ m := by
  rw [uniformShiftMeasure, ← uniformOn_pi, Set.pi_univ, Measure.real,
    uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div]
  simp [ZMod.card]

/-- Rounding the endpoints outwards can only decrease the number of exceptional shifts. -/
theorem exceptionalShifts_subset_tail {ℓ m : ℕ} [NeZero ℓ] (k : Fin m → ZMod ℓ) :
    (exceptionalShifts k : Set (Fin m → ZMod ℓ)) ⊆ {β |
      (repairWindowRadius ℓ m : ℝ) ≤
        |(∑ j, ((k j + β j).val : ℝ)) - (m : ℝ) * ((ℓ : ℝ) - 1) / 2|} := by
  intro β hβ
  have hb : (shiftedCount k β : ℤ) < repairWindowLower ℓ m ∨
      repairWindowUpper ℓ m < (shiftedCount k β : ℤ) := by
    have hnot : ¬ (repairWindowLower ℓ m ≤ (shiftedCount k β : ℤ) ∧
        (shiftedCount k β : ℤ) ≤ repairWindowUpper ℓ m) := (Finset.mem_filter.mp hβ).2
    omega
  have hc : (shiftedCount k β : ℝ) = ∑ j, ((k j + β j).val : ℝ) := by
    simp [shiftedCount]
  change (repairWindowRadius ℓ m : ℝ) ≤ |(∑ j, ((k j + β j).val : ℝ)) - repairWindowMean ℓ m|
  rw [← hc, le_abs]
  rcases hb with hl | hr
  · right
    have h₁ : (shiftedCount k β : ℝ) < (repairWindowLower ℓ m : ℝ) := by exact_mod_cast hl
    unfold repairWindowLower at h₁
    linarith [Int.floor_le (repairWindowMean ℓ m - repairWindowRadius ℓ m)]
  · left
    have h₁ : (repairWindowUpper ℓ m : ℝ) < (shiftedCount k β : ℝ) := by exact_mod_cast hr
    unfold repairWindowUpper at h₁
    linarith [Int.le_ceil (repairWindowMean ℓ m + repairWindowRadius ℓ m)]

/-- At every frequency at most `ℓ^m/(2m³)` shifts miss the rounded count window. -/
theorem exceptionalShifts_card_le {ℓ m : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (k : Fin m → ZMod ℓ) : (exceptionalShifts k).card ≤ ℓ ^ m / (2 * m ^ 3) := by
  have htail := shiftedCount_tail k (B := (repairWindowRadius ℓ m : ℝ)) (Nat.cast_nonneg _)
  have hprob := (measureReal_mono (μ := uniformShiftMeasure ℓ m)
    (exceptionalShifts_subset_tail k)).trans (htail.trans (repairWindow_exp_le hℓ hm))
  rw [uniformShiftMeasure_finset] at hprob
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hℓ₀ : 0 < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hc := (div_le_div_iff₀ (pow_pos hℓ₀ m) (show 0 < 2 * (m : ℝ) ^ 3 by positivity)).mp hprob
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * m ^ 3)).2
  exact_mod_cast (show ((exceptionalShifts k).card : ℝ) * (2 * m ^ 3) ≤ (ℓ : ℝ) ^ m by
    simpa only [one_mul] using hc)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindowRows
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exceptional rows for repeated copies of each shift

A repair row is indexed by its shift and a repetition number. All copies of
one shift have the same shifted count at a given frequency.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {ℓ m : ℕ} [NeZero ℓ]

/-- Repetition preserves the bound on the exceptional fraction. -/
theorem exceptionalShiftRows_card_le (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (k : Fin m → ZMod ℓ) (B : ℕ) :
    (exceptionalShiftRows k B).card ≤ (ℓ ^ m * B) / (2 * m ^ 3) := by
  have hpos : 0 < 2 * m ^ 3 := by positivity
  have h := (Nat.le_div_iff_mul_le hpos).mp (exceptionalShifts_card_le hℓ hm k)
  apply (Nat.le_div_iff_mul_le hpos).mpr
  simpa [exceptionalShiftRows, Nat.mul_right_comm] using Nat.mul_le_mul_right B h

theorem exceptionalShiftRowIndices_card_le (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (k : Fin m → ZMod ℓ) (B : ℕ) :
    (exceptionalShiftRowIndices k B).card ≤ (ℓ ^ m * B) / (2 * m ^ 3) := by
  simpa [exceptionalShiftRowIndices] using exceptionalShiftRows_card_le hℓ hm k B

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindowPencil
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common-width pencil acting on repair rows

Each shift has a full block of independent input rows. In the spectral basis
the same specialized matrix acts on the block at each step.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix MvPolynomial

variable {ℓ m b h : ℕ} [NeZero ℓ] {K V ν : Type*} [CommRing K] [AddCommGroup V] [Module K V]
variable {ζ : K}

variable (hζ : IsPrimitiveRoot ζ ℓ) (S : V ≃ₗ[K] (ν → K)) (k : ν → Fin m → ZMod ℓ)
variable (L : (Fin m → ZMod ℓ) →
  Matrix (Fin h → Fin b) (Fin h → Fin b) (MvPolynomial (Fin m × ZMod ℓ) K))

/-- In a fixed shift block, repeated pencil steps act by the corresponding matrix power. -/
theorem countPencilStep_iterate_block (n : ℕ) (x : Fin (ℓ ^ m * b ^ h) → V)
    (β : Fin m → ZMod ℓ) (ω : ν) :
    (fun a => S ((countPencilStep hζ S k L)^[n] x (clockShiftRowEquivFin ℓ m b h (β, a))) ω) =
      ((L β).map (eval (queryPowerValues hζ (k ω)))) ^ n *ᵥ
        fun a => S (x (clockShiftRowEquivFin ℓ m b h (β, a))) ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    funext a
    simp only [Function.iterate_succ_apply', countPencilStep, Equiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply]

/-- After `b` stages, each scalar predictor multiplies every row in its own shift block. -/
theorem countPencilStep_iterate_predictor {u : ℤ} {D : ℕ}
    (hL : ∀ β, (L β) ^ b = countPredictor hζ β u D • 1)
    (x : Fin (ℓ ^ m * b ^ h) → V) (i : Fin (ℓ ^ m * b ^ h)) (ω : ν) :
    S ((countPencilStep hζ S k L)^[b] x i) ω =
      eval (queryPowerValues hζ (k ω))
        (countPredictor hζ ((shiftRowEquivFin ℓ m (b ^ h)).symm i).1 u D) * S (x i) ω := by
  obtain ⟨⟨β, a⟩, rfl⟩ := (clockShiftRowEquivFin ℓ m b h).surjective i
  have hact := congrFun (countPencilStep_iterate_block hζ S k L b x β ω) a
  rw [specialize_matrix_root _ (hL β), Matrix.smul_mulVec, Matrix.one_mulVec] at hact
  simpa [clockShiftRowEquivFin] using hact

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeOrdinaryPencil
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An ordinary pencil stage on the clock rows

Each coefficient matrix mixes rows inside a shift block. The nonconstant
terms apply powers of the corresponding queries to the resulting rows.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix MvPolynomial Finset

variable {K V ν : Type*} [CommRing K] [AddCommGroup V] [Module K V]
variable {ℓ m b h : ℕ} [NeZero ℓ] {ζ : K}

variable (Q : Fin m → Module.End K V)
variable (A₀ : (Fin m → ZMod ℓ) → Matrix (Fin h → Fin b) (Fin h → Fin b) K)
variable (A : (Fin m → ZMod ℓ) → Fin m → ZMod ℓ → Matrix (Fin h → Fin b) (Fin h → Fin b) K)

variable (hζ : IsPrimitiveRoot ζ ℓ) (S : V ≃ₗ[K] (ν → K)) (k : ν → Fin m → ZMod ℓ)
variable (hQ : ∀ j x ω, S (Q j x) ω = digitPhase hζ (k ω j) * S x ω)

include hQ in
/-- Every power of a query acts by the corresponding Fourier phase. -/
theorem queryPower_spectral_apply (j : Fin m) (a : ZMod ℓ) (x : V) (ω : ν) :
    S ((Q j ^ a.val) x) ω = queryPowerValues hζ (k ω) (j, a) * S x ω := by
  have hp (n : ℕ) : S ((Q j ^ n) x) ω = digitPhase hζ (k ω j) ^ n * S x ω := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, hQ, ih, pow_succ', mul_assoc]
  rw [hp]
  congr 1
  change _ = digitPhase hζ (a * k ω j)
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

include hQ in
/-- Under the query eigenvalue hypotheses, the ordinary stage equals the
specialized pencil on every frequency. -/
theorem queryPencilStage_eq_countPencilStep
    (L : (Fin m → ZMod ℓ) → Matrix (Fin h → Fin b) (Fin h → Fin b) (MvPolynomial (Fin m × ZMod ℓ) K))
    (hL : ∀ β u, (L β).map (eval (queryPowerValues hζ u)) =
      A₀ β + ∑ j, ∑ a ∈ (univ : Finset (ZMod ℓ)).erase 0, queryPowerValues hζ u (j, a) • A β j a) :
    queryPencilStage Q A₀ A = countPencilStep hζ S k L := by
  funext x i
  apply S.injective
  ext ω
  simp only [queryPencilStage, countPencilStep, LinearEquiv.apply_symm_apply, map_add, map_sum,
    Pi.add_apply, Finset.sum_apply, queryPower_spectral_apply Q hζ S k hQ, map_smul,
    Pi.smul_apply, smul_eq_mul, hL, add_mulVec, sum_mulVec, smul_mulVec]
  simp only [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRepairVandermonde
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Vandermonde checks for bounded-column repair -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Matrix

variable {R : Type*} [CommRing R] {W s j : ℕ}

/-- Any selection of at most `s` columns has a left inverse when differences
of distinct nodes are units. The first `j` checks already recover the `j` columns. -/
theorem repairCheck_leftInverse (ρ : Fin W → R)
    (hρ : Pairwise (fun u v => IsUnit (ρ u - ρ v))) (hjs : j ≤ s) (e : Fin j ↪ Fin W) :
    ∃ L : Matrix (Fin j) (Fin s) R, L * (repairCheck ρ s).submatrix id e = 1 := by
  let V := (Matrix.vandermonde (fun i => ρ (e i)))ᵀ
  let P : Matrix (Fin j) (Fin s) R := fun i t => if i.castLE hjs = t then 1 else 0
  have hV : IsUnit V.det := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde, IsUnit.prod_univ_iff]
    intro i
    apply IsUnit.prod_iff.mpr
    intro k hk
    exact hρ (e.injective.ne (Finset.mem_Ioi.mp hk).ne')
  have hP : P * (repairCheck ρ s).submatrix id e = V := by
    ext i u
    rw [Matrix.mul_apply]
    simp [P, V, Matrix.submatrix, repairCheck, ite_mul, Matrix.vandermonde_apply]
  exact ⟨V⁻¹ * P, by rw [Matrix.mul_assoc, hP, Matrix.nonsing_inv_mul _ hV]⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRepair
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Full-rate Hermite repair of a spectral prediction

All computations are at a common frequency. The repair table takes
the two syndromes `H (P X)` and `H X` and returns `a` and `z • a`.
The same pointwise pair of transposed check matrices applies to those outputs.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Polynomial
noncomputable section

variable {R : Type*} [CommRing R]

/-- At every ℓ-th root of unity the Hermite filter agrees with the constant
`z` modulo the square of `X - z`. This also holds in positive characteristic
and over rings with zero divisors. -/
theorem hermiteFilter_factor (ℓ : ℕ) {u z : R} (hu : u * (ℓ : R) = 1) (hz : z ^ ℓ = 1) :
    ∃ D : R[X], hermiteFilter ℓ u - C z = (X - C z)^2 * D := by
  let p := hermiteFilter ℓ u - C z
  have hv : p.eval z = 0 := by simp [p, hermiteFilter, pow_succ, hz]
  have hd : p.derivative.eval z = 0 := by
    simp [p, hermiteFilter, derivative_X_pow_succ, hz, hu]
  obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot.mpr hv : X - C z ∣ p)
  have he := congrArg (fun f : R[X] => f.derivative.eval z) hQ
  have hroot : Q.eval z = 0 := by simpa [hd, derivative_mul] using he.symm
  obtain ⟨D, hD⟩ := (dvd_iff_isRoot.mpr hroot : X - C z ∣ Q)
  exact ⟨D, hQ.trans (by rw [hD]; ring)⟩

private theorem restrictedSyndrome {W s j : ℕ} (H : Matrix (Fin s) (Fin W) R)
    (e : Fin j ↪ Fin W) (x p : Fin W → R) (z : R) (hsupp : ∀ i ∉ Set.range e, p i = z) :
    H *ᵥ (p * x) - z • H *ᵥ x =
      (H.submatrix id e) *ᵥ (fun i => (p (e i) - z) * x (e i)) := by
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  funext t
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro i hi
    change H t i * (p i * x i - z * x i) = 0
    rw [hsupp i hi, sub_self, mul_zero]
  · intro i
    change H t (e i) * ((p (e i) - z) * x (e i)) = H t (e i) * (p (e i) * x (e i) - z * x (e i))
    ring

/-- The manuscript's full-rate repair identity, with an explicit table independent
of the input. The two blocks are requested once. Evaluation of the filter uses
the first and `(ℓ+1)`-st powers of the predictor; the term `p i * Z i` uses another call. -/
theorem exists_hermiteRepairTable {W s j ℓ : ℕ} {u z : R} (hu : u * (ℓ : R) = 1)
    (hz : z ^ ℓ = 1) (p : Fin W → R) (H : Matrix (Fin s) (Fin W) R) (e : Fin j ↪ Fin W)
    (L : Matrix (Fin j) (Fin s) R) (hL : L * H.submatrix id e = 1)
    (hsupp : ∀ i ∉ Set.range e, p i = z) :
    ∃ T : ((Fin s → R) × (Fin s → R)) →ₗ[R] ((Fin s → R) × (Fin s → R)),
      ∀ (x : Fin W → R) (i : Fin W),
        let t := T (H *ᵥ (p * x), H *ᵥ x)
        let Z := Hᵀ *ᵥ t.1
        let FZ := Hᵀ *ᵥ t.2
        (p i - u * (p i ^ (ℓ + 1) - p i)) * x i - p i * Z i + FZ i = z * x i := by
  classical
  obtain ⟨D, hD⟩ := hermiteFilter_factor ℓ hu hz
  let d := fun i => D.eval (p (e i))
  refine ⟨hermiteRepairTable L d z, ?_⟩
  intro x i
  let err := fun k => (p (e k) - z) * x (e k)
  let a := Lᵀ *ᵥ diagonal d *ᵥ L *ᵥ (H *ᵥ (p * x) - z • H *ᵥ x)
  change _ - p i * (Hᵀ *ᵥ a) i + (Hᵀ *ᵥ (z • a)) i = _
  rw [Matrix.mulVec_smul]
  change _ - p i * (Hᵀ *ᵥ a) i + z * (Hᵀ *ᵥ a) i = _
  have hg (y : R) : y - u * (y ^ (ℓ + 1) - y) - z = (y-z)^2 * D.eval y := by
    simpa [hermiteFilter] using congrArg (Polynomial.eval y) hD
  by_cases hi : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hi
    have hleft : L *ᵥ (H *ᵥ (p*x) - z • H *ᵥ x) = err := by
      rw [restrictedSyndrome H e x p z hsupp, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
    have hright : (H.submatrix id e)ᵀ * Lᵀ = 1 := by rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    have hZ : (Hᵀ *ᵥ a) (e k) = D.eval (p (e k)) * ((p (e k) - z) * x (e k)) := by
      change ((H.submatrix id e)ᵀ *ᵥ a) k = _
      dsimp only [a]
      rw [hleft, Matrix.mulVec_mulVec, hright, Matrix.one_mulVec, Matrix.mulVec_diagonal]
    rw [hZ]
    linear_combination (x (e k)) * hg (p (e k))
  · rw [hsupp i hi, pow_succ, hz]
    ring

/-- The full-rate Hermite repair tables at all frequencies, using a common matrix
of Vandermonde checks. The number of rows of each table block is the uniform
exception bound, including the case of zero exceptions. -/
theorem exists_fullRateHermiteRepair {ν : Type*} {W s ℓ : ℕ} (ρ : Fin W → R)
    (hρ : Pairwise fun i j => IsUnit (ρ i - ρ j)) {u : R} (hu : u * (ℓ : R) = 1)
    (z : ν → R) (hz : ∀ v, z v ^ ℓ = 1) (p : ν → Fin W → R)
    (J : ν → Finset (Fin W)) (hsize : ∀ v, (J v).card ≤ s)
    (hsupp : ∀ v i, i ∉ J v → p v i = z v) :
    ∃ T : ν → ((Fin s → R) × (Fin s → R)) →ₗ[R] ((Fin s → R) × (Fin s → R)),
      ∀ (v : ν) (x : Fin W → R) (i : Fin W),
        let H := repairCheck ρ s
        let t := T v (H *ᵥ (p v * x), H *ᵥ x)
        let Z := Hᵀ *ᵥ t.1
        let FZ := Hᵀ *ᵥ t.2
        (p v i - u * (p v i ^ (ℓ + 1) - p v i)) * x i - p v i * Z i + FZ i = z v * x i := by
  classical
  let equiv (v : ν) := (J v).equivFin.symm
  let e (v : ν) : Fin (J v).card ↪ Fin W :=
    (equiv v).toEmbedding.trans (Function.Embedding.subtype _)
  choose L hL using fun v => repairCheck_leftInverse ρ hρ (hsize v) (e v)
  have hbad (v : ν) (i : Fin W) (hi : i ∉ Set.range (e v)) : p v i = z v := by
    apply hsupp v i
    intro himem
    exact hi ⟨(equiv v).symm ⟨i, himem⟩, congrArg Subtype.val ((equiv v).apply_symm_apply _)⟩
  choose T hT using fun v => exists_hermiteRepairTable hu (hz v) (p v)
    (repairCheck ρ s) (e v) (L v) (hL v) (hbad v)
  exact ⟨T, hT⟩

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRepairProgram
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The full-rate Hermite repair program in ordinary coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
noncomputable section

variable {R V ν : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem spectral_repairMixRows (S : V ≃ₗ[R] (ν → R)) {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) R) (x : Fin n → V) (i : Fin m) (v : ν) :
    S (repairMixRows H x i) v = (H *ᵥ fun j => S (x j) v) i := by
  simp [repairMixRows, Matrix.mulVec, dotProduct, Finset.sum_apply]

/-- One spectral table and at most `ℓ+2` uses of the predictor implement
the common multiplier on all original rows simultaneously. -/
theorem exists_correct_hermiteRepairProgram {W s ℓ : ℕ} (S : V ≃ₗ[R] (ν → R))
    (ρ : Fin W → R) (hρ : Pairwise fun i j => IsUnit (ρ i - ρ j))
    {u : R} (hu : u * (ℓ : R) = 1) (z : ν → R) (hz : ∀ ω, z ω ^ ℓ = 1)
    (p : ν → Fin W → R) (P : (Fin W → V) → (Fin W → V))
    (hP : ∀ (x : Fin W → V) (i : Fin W) (ω : ν), S (P x i) ω = p ω i * S (x i) ω)
    (J : ν → Finset (Fin W)) (hsize : ∀ ω, (J ω).card ≤ s)
    (hsupp : ∀ ω i, i ∉ J ω → p ω i = z ω) :
    ∃ T : ν → ((Fin s → R) × (Fin s → R)) →ₗ[R] ((Fin s → R) × (Fin s → R)),
      ∀ (x : Fin W → V) (i : Fin W),
        hermiteRepairProgram ℓ u P S (repairCheck ρ s) T x i = S.symm (z * S (x i)) := by
  obtain ⟨T, hT⟩ := exists_fullRateHermiteRepair ρ hρ hu z hz p J hsize hsupp
  refine ⟨T, fun x i => ?_⟩
  apply S.injective
  ext ω
  have hiter (k : ℕ) (y : Fin W → V) :
      S (P^[k] y i) ω = p ω i ^ k * S (y i) ω := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hP, ih, pow_succ]
      ring
  have h := hT ω (fun j => S (x j) ω) i
  dsimp only [hermiteRepairProgram]
  simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    LinearEquiv.apply_symm_apply, Pi.mul_apply, hiter, hP, spectral_repairMixRows, ordinaryRepairTable]
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ring_nf
  rfl

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindowWidth
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Width of the spectral-repair window

For at least two digits the base-two logarithm and both integer roundings
are absorbed into an explicit constant in the square-root width bound.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- The manuscript's rounded radius is at most
`4 (ℓ − 1) √(m log(2m))` for every radix and tuple length at least two. -/
theorem repairWindowRadius_le_sqrt_mul_log {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) :
    (repairWindowRadius ℓ m : ℝ) ≤
      (4 * ((ℓ : ℝ) - 1)) * Real.sqrt ((m : ℝ) * Real.log (2 * (m : ℝ))) := by
  let L := Real.log (2 * (m : ℝ))
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    all_goals try with_reducible_and_instances rfl
    norm_num
  have hL : 1 / 2 ≤ L :=
    hlog₂.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlogb : 0 ≤ L / Real.log 2 := by
    exact div_nonneg (by linarith) (by linarith)
  have hr : (repairWindowR m : ℝ) ≤ 4 * L := by
    have hceil := Nat.ceil_lt_add_one hlogb
    have he : repairWindowR m = ⌈L / Real.log 2⌉₊ := by
      rw [repairWindowR, ← Real.natCeil_logb_natCast]
      simp [Real.logb, L]
    rw [he]
    have hd : L / Real.log 2 ≤ 2 * L := by
      apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).2
      nlinarith [mul_nonneg (by linarith : 0 ≤ L) (by linarith : 0 ≤ Real.log 2 - 1/2)]
    linarith
  have h₁ : 1 ≤ (m : ℝ) * L := by
    nlinarith [(mul_nonneg (by linarith : 0 ≤ (m : ℝ) - 2) (by linarith : 0 ≤ L))]
  have hroot : 1 ≤ Real.sqrt ((m : ℝ) * L) := by
    simpa using Real.sqrt_le_sqrt h₁
  have hs : Real.sqrt (2 * (m : ℝ) * repairWindowR m) ≤ 3 * Real.sqrt ((m : ℝ) * L) := by
    calc
      _ ≤ Real.sqrt (9 * ((m : ℝ) * L)) := Real.sqrt_le_sqrt (by
        nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) m)])
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]; norm_num
  have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 * (m : ℝ) * repairWindowR m))
  rw [repairWindowRadius, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  change ((ℓ : ℝ) - 1) * _ ≤ (4 * ((ℓ : ℝ) - 1)) * Real.sqrt ((m : ℝ) * L)
  calc
    _ ≤ ((ℓ : ℝ) - 1) * (4 * Real.sqrt ((m : ℝ) * L)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast (by omega : 0 ≤ (ℓ : ℤ) - 1))
    _ = _ := by ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeWindowRepair
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral repair for the shifted-count predictors

The same number of independent rows is allocated to every shift. The concrete
exceptional sets are small enough for the fixed Vandermonde checks. One table
recovers the common product on every row at every frequency.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {ℓ m B : ℕ} [NeZero ℓ]

section Ring
variable {R : Type*} [CommRing R] {ζ : R}

theorem countQueryProduct_pow (hζ : IsPrimitiveRoot ζ ℓ) (k : Fin m → ZMod ℓ) :
    countQueryProduct hζ k ^ ℓ = 1 := by
  rw [countQueryProduct, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro j _
  rw [digitPhase_apply, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

end Ring

variable {K V ν : Type*} [Field K] [AddCommGroup V] [Module K V] {ζ : K}

omit [NeZero ℓ] in
/-- The integer interpolation window has the claimed square-root degree bound. -/
theorem repairWindowDegree_le_sqrt_mul_log (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) :
    (repairWindowDegree ℓ m : ℝ) ≤
      8 * ((ℓ : ℝ) - 1) * Real.sqrt ((m : ℝ) * Real.log (2 * m)) + 1 := by
  have h : (repairWindowDegree ℓ m : ℝ) ≤ 2 * (repairWindowRadius ℓ m : ℝ) + 1 := by
    exact_mod_cast repairWindowDegree_le ℓ m
  linarith only [h, repairWindowRadius_le_sqrt_mul_log hℓ hm]

omit [NeZero ℓ] in
theorem countPencilOrder_bounds (hℓ : 2 ≤ ℓ) (m : ℕ) :
    max 2 (repairWindowDegree ℓ m) ≤ countPencilOrder ℓ m ∧
      countPencilOrder ℓ m < ℓ * max 2 (repairWindowDegree ℓ m) := by
  let M := max 2 (repairWindowDegree ℓ m)
  have hM : 1 < M := lt_of_lt_of_le (by decide : 1 < 2) (le_max_left ..)
  have ht := Nat.clog_pos hℓ hM
  refine ⟨Nat.le_pow_clog hℓ _, ?_⟩
  change ℓ ^ Nat.clog ℓ M < ℓ * M
  rw [← Nat.succ_pred_eq_of_pos ht, pow_succ']
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self hℓ hM) (by omega)

omit [NeZero ℓ] in
/-- Explicit stage budget for the `ℓ+2` predictor applications in a repaired batch. -/
theorem countRepair_stages_le (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) :
    ((ℓ : ℝ) + 2) * countPencilOrder ℓ m ≤ ((ℓ : ℝ) + 2) * ℓ *
      (8 * ((ℓ : ℝ) - 1) * Real.sqrt ((m : ℝ) * Real.log (2 * m)) + 2) := by
  have h : (countPencilOrder ℓ m : ℝ) ≤ (ℓ : ℝ) * max 2 (repairWindowDegree ℓ m : ℝ) := by
    exact_mod_cast (countPencilOrder_bounds hℓ m).2.le
  have hd := repairWindowDegree_le_sqrt_mul_log hℓ hm
  have hnonneg : 0 ≤ 8 * ((ℓ : ℝ) - 1) *
      Real.sqrt ((m : ℝ) * Real.log (2 * m)) :=
    mul_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast (by omega : 0 ≤ (ℓ : ℤ) - 1)))
      (Real.sqrt_nonneg _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (Nat.cast_nonneg ℓ))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeFixedWidth
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common clock width independent of the coefficient ring

Index clock digits by the entire box of exponent vectors of polynomials of degree
at most `b`. Including unused monomials permits the cycle length, row count and
number of Vandermonde nodes to be chosen before extending the coefficient ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open MvPolynomial Matrix

private theorem family_box_factors {σ B R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] [Nontrivial R]
    {b : ℕ} (hb : 0 < b) (p : B → MvPolynomial σ R) (hp : ∀ v, (p v).totalDegree ≤ b) :
    ∃ f : B → (σ → Fin (b + 1)) → Fin b → MvPolynomial σ R,
      (∀ v a j, (f v a j).totalDegree ≤ 1) ∧ ∀ v, p v = ∑ a, ∏ j, f v a j := by
  classical
  let e := boxExponent (σ := σ) b
  have hs (v : B) : (p v).support ⊆ Finset.univ.map e := by
    intro d hd
    let a (i : σ) : Fin (b+1) := ⟨d i, Nat.lt_succ_of_le
      ((monomial_le_degreeOf i hd).trans ((degreeOf_le_totalDegree (p v) i).trans (hp v)))⟩
    exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩
  have hex (v : B) (a : σ → Fin (b+1)) :
      ∃ g : Fin b → MvPolynomial σ R, (∀ j, (g j).totalDegree ≤ 1) ∧
        monomial (e a) ((p v).coeff (e a)) = ∏ j, g j := by
    by_cases ha : e a ∈ (p v).support
    · exact monomial_eq_prod_affine _ hb ((le_totalDegree ha).trans (hp v))
    · refine ⟨fun _ => 0, by simp, ?_⟩
      simp [notMem_support_iff.mp ha, hb.ne']
  choose f hf he using hex
  refine ⟨f, hf, fun v => ?_⟩
  simp_rw [← he]
  calc
    p v = ∑ d ∈ (p v).support, monomial d ((p v).coeff d) := (p v).as_sum
    _ = ∑ d ∈ Finset.univ.map e, monomial d ((p v).coeff d) :=
      Finset.sum_subset (hs v) fun _ _ hd => by simp [notMem_support_iff.mp hd]
    _ = _ := Finset.sum_map ..

/-- Uniform size version of the simultaneous matrix-root identity. -/
theorem exists_fixed_width_matrix_roots {ℓ m b : ℕ} [NeZero ℓ] [NeZero b]
    {R B : Type*} [CommRing R] [Nontrivial R] {ξ : R}
    (hpow : ξ ^ b = 1) (hu : ∀ k, 0 < k → k < b → IsUnit (ξ^k-1)) (p : B → MvPolynomial (Fin m × ZMod ℓ) R)
    (hp : ∀ v, (p v).totalDegree ≤ b) :
    ∃ L : B → Matrix (Fin (primeClockDigits ℓ m b) → Fin b)
        (Fin (primeClockDigits ℓ m b) → Fin b) (MvPolynomial (Fin m × ZMod ℓ) R),
      (∀ v x y, ((L v) x y).totalDegree ≤ 1) ∧ ∀ v, (L v) ^ b = p v • 1 := by
  classical
  obtain ⟨g, hdeg, hsum⟩ := family_box_factors (NeZero.pos b) p hp
  let e : ((Fin m × ZMod ℓ) → Fin (b+1)) ≃ Fin (primeClockDigits ℓ m b) :=
    Fintype.equivFinOfCardEq (by simp [primeClockDigits])
  let f (v : B) (i : Fin (primeClockDigits ℓ m b)) := g v (e.symm i)
  refine ⟨fun v => ∑ i, qClockTerm (C ξ) (f v) i, ?_, ?_⟩
  · intro v x y
    dsimp only
    rw [Matrix.sum_apply x y _ (fun i => qClockTerm (C ξ) (f v) i)]
    exact totalDegree_finsetSum_le fun i _ =>
      qClockTerm_affine ξ (f v) (fun k j => hdeg v (e.symm k) j) i x y
  · intro v
    have hp' : (C ξ : MvPolynomial (Fin m × ZMod ℓ) R)^b = 1 := by rw [← map_pow, hpow, map_one]
    have hu' (k : ℕ) (hk : 0 < k) (hb : k < b) :
        IsUnit ((C ξ : MvPolynomial (Fin m × ZMod ℓ) R)^k-1) := by
      simpa only [map_sub, map_pow, map_one] using (hu k hk hb).map (C (σ := Fin m × ZMod ℓ))
    rw [qClock_sum_pow_of_units hp' hu' (f v), hsum v]
    congr 1
    exact e.symm.sum_comp (fun a => ∏ j, g v a j)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeFixedRepair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed repair pencil over a finite free coefficient extension

The common clock width and the pencil coefficients are chosen before the
number of columns of a Fourier row. The check table may depend on the
frequency tuple in each particular row length.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix MvPolynomial

variable {K : Type*} [CommRing K] [Nontrivial K] {ℓ m b : ℕ} [NeZero ℓ] [NeZero b] {ζ : K}

/-- The predictor pencil exists in any nontrivial coefficient ring carrying the
clock root and unit differences of its powers. -/
theorem exists_primeRepairPencil (hζ : IsPrimitiveRoot ζ ℓ) {ξ : K}
    (hpow : ξ^b = 1) (hu : ∀ k, 0 < k → k < b → IsUnit (ξ^k-1))
    (hD : repairWindowDegree ℓ m ≤ b) : Nonempty (PrimeRepairPencil ℓ m b hζ) := by
  obtain ⟨L,hdeg,hL⟩ := exists_fixed_width_matrix_roots hpow hu
    (fun β => countPredictor hζ β (repairWindowLower ℓ m) (repairWindowDegree ℓ m))
    (fun β => (countPredictor_totalDegree hζ β _ _).trans hD)
  choose A₀ A hstage using fun β => exists_queryPencil_coefficients hζ (L β) (hdeg β)
  exact ⟨⟨L, A₀, A, hstage, hL⟩⟩

omit [Nontrivial K] [NeZero b] in
/-- The fixed-width ordinary pencil and a spectral table recover the target on
every independent input row over the coefficient ring. -/
theorem PrimeRepairPencil.correct {hζ : IsPrimitiveRoot ζ ℓ} [PrimeSpectrumOrthogonal hζ]
    (p : PrimeRepairPencil ℓ m b hζ) (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) (u : K) (hu : u * (ℓ : K) = 1)
    (ρ : Fin (primePredictorRows ℓ m b) → K) (hρ : Pairwise fun i j => IsUnit (ρ i - ρ j))
    {V ν : Type*} [AddCommGroup V] [Module K V] (S : V ≃ₗ[K] (ν → K)) (k : ν → Fin m → ZMod ℓ)
    (Q : Fin m → Module.End K V)
    (hQ : ∀ j x ω, S (Q j x) ω = digitPhase hζ (k ω j) * S x ω) :
    let s := countRepairChecks ℓ m (b ^ primeClockDigits ℓ m b)
    ∃ T : ν → ((Fin s → K) × (Fin s → K)) →ₗ[K] ((Fin s → K) × (Fin s → K)),
      ∀ x i, hermiteRepairProgram ℓ u (queryPencilStage Q p.A₀ p.A)^[b]
        S (repairCheck ρ s) T x i = S.symm ((fun ω => countQueryProduct hζ (k ω)) * S (x i)) := by
  rw [queryPencilStage_eq_countPencilStep Q p.A₀ p.A hζ S k hQ p.L p.stage]
  apply exists_correct_hermiteRepairProgram S ρ hρ hu _ (fun ω => countQueryProduct_pow hζ (k ω))
    (fun ω => countPredictorEigenvalue hζ (k ω)) _
    (countPencilStep_iterate_predictor hζ S k p.L p.power)
    (fun ω => exceptionalShiftRowIndices (k ω) (b ^ primeClockDigits ℓ m b))
    (fun ω => exceptionalShiftRowIndices_card_le hℓ hm (k ω) _)
  intro ω i hi
  have hw := not_not.mp ((mem_exceptionalShiftRowIndices _ _).not.mp hi)
  exact eval_countPredictor_of_orthogonal hζ (isUnit_iff_exists_inv'.mpr ⟨u, hu⟩)
    _ _ hw.1 (by simpa only [repairWindowLower_add_degree] using hw.2)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeBitRectangles
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.vector_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The bit rectangles for the Hamming-distance correction

A cut at one position records either an entire common letter or the two
letters' common prefix and the source bit at their first disagreement.
The records at different positions are chosen independently.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {L b : ℕ}

/-- Every source label occurs in exactly one rectangle per cut pattern. -/
theorem card_bitSource_incidence (v : BitLabel L b) :
    Fintype.card {R : BitRectangle L b // v ∈ bitSources R} = (1 + b) ^ L := by
  calc
    _ = Fintype.card (BitCuts L b) := Fintype.card_congr (bitEndpointEquiv leftBitRecord v).symm
    _ = _ := by simp [BitCuts, Nat.add_comm]

/-- The same incidence count holds on the target side. -/
theorem card_bitTarget_incidence (w : BitLabel L b) :
    Fintype.card {R : BitRectangle L b // w ∈ bitTargets R} = (1 + b) ^ L := by
  calc
    _ = Fintype.card (BitCuts L b) := Fintype.card_congr (bitEndpointEquiv rightBitRecord w).symm
    _ = _ := by simp [BitCuts, Nat.add_comm]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleCounts
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cardinality and incidence bounds for charged rectangles -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Classical

variable {L b : ℕ}

private theorem card_chargedSupports_le (L t : ℕ) :
    Fintype.card ((j : Fin (t+1)) × ChargedSupport L j.val) ≤ 2 ^ L := by
  let f : ((j : Fin (t+1)) × ChargedSupport L j.val) → Finset (Fin L) := fun R => R.2.val
  have hf : Function.Injective f := by
    rintro ⟨j,S⟩ ⟨k,T⟩ he
    change S.val = T.val at he
    have hj : S.val.card = j.val := (Finset.mem_powersetCard.mp S.property).2
    have hk : T.val.card = k.val := (Finset.mem_powersetCard.mp T.property).2
    have hjk : j = k := Fin.ext (hj.symm.trans ((congrArg Finset.card he).trans hk))
    subst k
    exact congrArg (Sigma.mk j) (Subtype.ext he)
  simpa using Fintype.card_le_of_injective f hf

/-- A support of size at most `t` admits at most `(2^b)^t` common restrictions. -/
theorem card_chargedRectangle_le (L b t : ℕ) :
    Fintype.card (ChargedRectangle L b t) ≤ 2^L * (2^b)^t := by
  classical
  calc
    _ = ∑ j : Fin (t+1), ∑ S : ChargedSupport L j.val,
        Fintype.card (S.val → BitLetter b) := by simp only [ChargedRectangle, Fintype.card_sigma]
    _ ≤ ∑ j : Fin (t+1), ∑ _S : ChargedSupport L j.val, (2^b)^t := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro S _
      have hS := (Finset.mem_powersetCard.mp S.property).2
      simpa [BitLetter, hS] using Nat.pow_le_pow_right (by positivity : 0 < 2^b) (Nat.le_of_lt_succ j.isLt)
    _ = Fintype.card ((j : Fin (t+1)) × ChargedSupport L j.val) * (2^b)^t := by
      simp [Fintype.card_sigma, Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_chargedSupports_le L t)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleSystem
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Weighted rectangles realizing identity routing in the prime Fourier kernel

Each charged rectangle uses one common restriction on both endpoints. Each free
rectangle uses the first-disagreement partition. Its sources and targets have
zero pairing, so their endpoint Fourier transforms can be shared across queries.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

namespace PrimeRectangleSystem

variable {K : Type*} [CommRing K] {ℓ L b : ℕ} [Fact ℓ.Prime] (S : PrimeRectangleSystem K ℓ L b)

/-- The distinguished direction at each label has unit norm. -/
theorem norm_one (v : BitLabel L b) : ∑ i, S.a i * S.d v i * S.d v i = 1 := by
  rw [S.gram, routingGram_self]

/-- There is at least one common coordinate. -/
theorem dimension_pos : 0 < S.D := by
  by_contra! h
  have hn := S.norm_one (fun _ _ => false)
  have : IsEmpty (Fin S.D) := isEmpty_iff.mpr fun i => by have := i.isLt; omega
  simp at hn

end PrimeRectangleSystem

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteOps
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circuit bounds for operators on finite coordinate spaces -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K I J O P : Type*} [CommSemiring K]

namespace RealizesOp

variable [Fintype I] {s t : ℕ} {F : (I → K) → O → K}

theorem mulVec_iff (M : Matrix O I K) : RealizesOp M.mulVec s ↔ RealizableAtMost M s := by
  constructor
  · rintro ⟨N, hN, h⟩
    exact Matrix.mulVec_injective (funext h) ▸ hN
  · exact fun h => ⟨M, h, fun _ => rfl⟩

theorem of_toMatrix' [DecidableEq I] (F : (I → K) →ₗ[K] (O → K))
    (hF : RealizableAtMost (LinearMap.toMatrix' F) s) : RealizesOp F s :=
  ⟨LinearMap.toMatrix' F, hF, F.toMatrix'_mulVec⟩

theorem of_circuit {n : ℕ} (p : Circuit K I O n) (hn : n ≤ s)
    (hp : ∀ x, p.eval x = F x) : RealizesOp F s :=
  ⟨p.matrix, ⟨n, hn, p, rfl⟩, fun x => (p.eval_eq_mulVec x).symm.trans (hp x)⟩

theorem exists_circuit (hF : RealizesOp F s) :
    ∃ n ≤ s, ∃ p : Circuit K I O n, ∀ x, p.eval x = F x := by
  obtain ⟨M, ⟨n, hn, p, rfl⟩, hp⟩ := hF
  exact ⟨n, hn, p, fun x => (p.eval_eq_mulVec x).trans (hp x)⟩

theorem comp [Fintype O] {G : (O → K) → P → K}
    (hG : RealizesOp G t) (hF : RealizesOp F s) : RealizesOp (G ∘ F) (t + s) := by
  obtain ⟨M, hM, eM⟩ := hF
  obtain ⟨N, hN, eN⟩ := hG
  exact ⟨N * M, hN.mul hM, fun x => by rw [← mulVec_mulVec, eM, eN]; rfl⟩

theorem parallel [Fintype J] {G : (J → K) → P → K}
    (hF : RealizesOp F s) (hG : RealizesOp G t) :
    RealizesOp (fun x => Sum.elim (F (x ∘ Sum.inl)) (G (x ∘ Sum.inr))) (s + t) := by
  obtain ⟨M, hM, eM⟩ := hF
  obtain ⟨N, hN, eN⟩ := hG
  exact ⟨fromBlocks M 0 0 N, hM.fromBlocks hN, fun x => by simp [fromBlocks_mulVec, eM, eN]⟩

theorem fanout {G : (I → K) → P → K} (hF : RealizesOp F s) (hG : RealizesOp G t) :
    RealizesOp (fun x => Sum.elim (F x) (G x)) (s + t) := by
  obtain ⟨n, hn, p, hp⟩ := hF.exists_circuit
  obtain ⟨m, hm, q, hq⟩ := hG.exists_circuit
  obtain ⟨k, hk, r, hr⟩ := circuit_fanout p q
  exact of_circuit r (hk.trans (Nat.add_le_add hn hm)) (fun x => by rw [hr, hp, hq])

/-- Free readouts may permute, repeat or omit input wires. -/
theorem select (f : O → I) : RealizesOp (fun x : I → K => x ∘ f) 0 :=
  of_circuit ⟨.nil, fun o => .scaled 1 (.inl (f o))⟩ le_rfl
    (fun x => by funext o; simp [Circuit.eval, Readout.eval])

theorem id : RealizesOp (_root_.id : (I → K) → I → K) 0 := select _root_.id

theorem reindex [Fintype J] (hF : RealizesOp F s) (eI : I ≃ J) (eO : O ≃ P) :
    RealizesOp (fun x => F (x ∘ eI) ∘ eO.symm) s := by
  obtain ⟨n, hn, p, hp⟩ := hF.exists_circuit
  refine of_circuit (p.rewire (fun i => (1, eI i)) (fun o => (1, eO.symm o))) hn ?_
  intro x
  funext o
  simpa [Circuit.eval_rewire, Function.comp_def] using congrFun (hp (x ∘ eI)) (eO.symm o)

end RealizesOp

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteLocal
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pointwise linear circuits on a bank of work rows -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I O B : Type*} [CommSemiring K] [Fintype I] [Fintype B]

/-- Each label can run its own independent circuit, with the costs added over the labels. -/
theorem realizesOp_pointwise {F : B → (I → K) → O → K} {s : B → ℕ}
    (h : ∀ b, RealizesOp (F b) (s b)) :
    RealizesOp (fun (x : I × B → K) (p : O × B) => F p.2 (fun i => x (i, p.2)) p.1)
      (∑ b, s b) := by
  classical
  choose M hM hF using h
  refine ⟨Matrix.blockDiagonal M, RealizableAtMost.blockDiagonal_family hM, ?_⟩
  intro x
  funext ⟨o, b⟩
  change _ = F b (fun i => x (i, b)) o
  rw [← hF b (fun i => x (i, b))]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_mul]

/-- Applying an arbitrary matrix at each label costs at most the number of
labels times the size of one matrix. -/
theorem realizesOp_pointwise_matrix [Fintype O] (M : B → Matrix O I K) :
    RealizesOp (fun (x : I × B → K) (p : O × B) => (M p.2).mulVec (fun i => x (i, p.2)) p.1)
      (Fintype.card B * Fintype.card I * Fintype.card O) := by
  have h (b : B) : RealizesOp ((M b).mulVec) (Fintype.card O * Fintype.card I) :=
    ⟨M b, realizableAtMost_card_mul_card _, fun _ => rfl⟩
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using realizesOp_pointwise h

/-- A family of arbitrary linear maps on the work rows has cost linear in the label count. -/
theorem realizesOp_pointwise_linear [Fintype O] (L : B → (I → K) →ₗ[K] (O → K)) :
    RealizesOp (fun (x : I × B → K) (p : O × B) => L p.2 (fun i => x (i, p.2)) p.1)
      (Fintype.card B * Fintype.card I * Fintype.card O) := by
  classical
  simpa only [LinearMap.toMatrix'_mulVec] using
    (realizesOp_pointwise_matrix (fun b => LinearMap.toMatrix' (L b)))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteTable
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the spectral repair table

On each of the two blocks of check rows, the ordinary-to-spectral change
of coordinates is paid once in each direction. The table between the two
conversions acts independently at every spectral label.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I O : Type*} [Fintype I]

/-- Run the same circuit on independent rows, with the row index first. -/
theorem RealizesOp.rows [CommSemiring K] (B : Type*) [Fintype B] {F : (I → K) → O → K} {c : ℕ}
    (hF : RealizesOp F c) :
    RealizesOp (fun (x : B × I → K) (p : B × O) => F (fun i => x (p.1, i)) p.2)
      (Fintype.card B * c) := by
  have h := realizesOp_pointwise (fun _ : B => hF)
  simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Function.comp_def,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap] using
    h.reindex (Equiv.prodComm I B) (Equiv.prodComm O B)

/-- The two blocks of `s` check rows each undergo one forward and one inverse
spectral conversion. The middle table costs at most `(2*s)^2` gates per label. -/
theorem realizesOp_ordinaryRepairTable [CommRing K] {ν : Type*} [Fintype ν] {s f g : ℕ}
    (S : (I → K) ≃ₗ[K] (ν → K))
    (T : ν → ((Fin s → K) × (Fin s → K)) →ₗ[K] ((Fin s → K) × (Fin s → K)))
    (hf : RealizesOp S f) (hg : RealizesOp S.symm g) :
    RealizesOp (fun (x : (Fin s ⊕ Fin s) × I → K) (p : (Fin s ⊕ Fin s) × I) =>
      let t := ordinaryRepairTable S T (fun i a => x (.inl i, a)) (fun i a => x (.inr i, a))
      Sum.elim t.1 t.2 p.1 p.2)
      (2*s*f + Fintype.card ν * (2*s)^2 + 2*s*g) := by
  let B := Fin s ⊕ Fin s
  let e := LinearEquiv.sumArrowLequivProdArrow (Fin s) (Fin s) K K
  let L (v : ν) : (B → K) →ₗ[K] (B → K) := e.symm.toLinearMap.comp ((T v).comp e.toLinearMap)
  have h := (hg.rows B).comp ((realizesOp_pointwise_linear L).comp (hf.rows B))
  convert h using 1
  · funext x ⟨i, a⟩
    cases i <;> rfl
  · simp [B]
    ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteLabel
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Independent spectral coordinates for each rectangle label -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K L α β ν : Type*} [CommSemiring K]

theorem realizesOp_primeLabelSpectralEquiv [Fintype α] (L : Type*) [Fintype L]
    (S : (α → K) ≃ₗ[K] (ν → K)) {c : ℕ} (h : RealizesOp S c) :
    RealizesOp (primeLabelSpectralEquiv L S) (Fintype.card L * c) :=
  h.rows L

theorem realizesOp_primeLabelSpectralEquiv_symm [Fintype ν] (L : Type*) [Fintype L]
    (S : (α → K) ≃ₗ[K] (ν → K)) {c : ℕ} (h : RealizesOp S.symm c) :
    RealizesOp (primeLabelSpectralEquiv L S).symm (Fintype.card L * c) :=
  h.rows L

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeQueryTuple
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary kernel of the quadratic multiplier on digit tuples

Each paired coordinate contributes one chirp on each side of a swapped
Fourier transform and a factor of the inverse radix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [CommRing K] {ℓ : ℕ} [NeZero ℓ] {ζ : K}

variable {ι : Type*} [Fintype ι]
open scoped Classical

variable [Invertible (ℓ : K)]

private theorem singlePair_kernel (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (x y s t : ZMod ℓ) :
    (⅟ (ℓ : K))^2 * (∑ X : ZMod ℓ, ∑ Z : ZMod ℓ,
      digitPhase hζ ((x-s)*X + (y-t)*Z + X*Z)) =
    ⅟ (ℓ : K) * digitPhase hζ ((x-s)*(t-y)) := by
  have he := sum_quadratic_query_phase hζ 1 x y s t
  simp only [Units.val_one, one_mul, inv_one] at he
  rw [he]
  calc
    _ = (⅟ (ℓ : K) * (ℓ : K)) * (⅟ (ℓ : K) * digitPhase hζ ((x-s)*(t-y))) := by ring
    _ = _ := by rw [invOf_mul_self, one_mul]

/-- Fourier inversion on both tuples is a product of the one-pair kernels. -/
theorem primeTupleKernelRing_eq (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (x y s t : ι → ZMod ℓ) :
    primeTupleKernelRing hζ x y s t =
      (⅟ (ℓ : K)) ^ Fintype.card ι * digitPhase hζ (∑ i, (x i - s i) * (t i - y i)) := by
  let f (i : ι) (u v : ZMod ℓ) :=
    digitPhase hζ ((x i - s i) * u + (y i - t i) * v + u * v)
  have hsum :
      (∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ, ∏ i, f i (X i) (Z i)) =
        ∏ i, ∑ u : ZMod ℓ, ∑ v : ZMod ℓ, f i u v := by
    rw [Fintype.prod_sum (fun i u => ∑ v : ZMod ℓ, f i u v)]
    exact Finset.sum_congr rfl fun X _ => (Fintype.prod_sum (fun i v => f i (X i) v)).symm
  unfold primeTupleKernelRing
  simp_rw [digitPhase_sum]
  change _ * (∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ, ∏ i, f i (X i) (Z i)) = _
  rw [hsum, pow_mul]
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using
    Finset.prod_congr (s₁ := Finset.univ) rfl
      (fun i _ => singlePair_kernel hζ (x i) (y i) (s i) (t i))

/-- Input and output chirp factors and the swapped positive-sign Fourier phase. -/
theorem primeTupleKernelRing_eq_fourierPhase (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (x y s t : ι → ZMod ℓ) :
    primeTupleKernelRing hζ x y s t = (⅟ (ℓ : K)) ^ Fintype.card ι *
      digitPhase hζ (-(∑ i, x i * y i)) * digitPhase hζ (-(∑ i, s i * t i)) *
      digitPhase hζ (∑ i, (x i * t i + y i * s i)) := by
  rw [primeTupleKernelRing_eq, mul_assoc, mul_assoc, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeQueryProduct
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Product of the prime-tensor query multipliers -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable {ℓ : ℕ} {C J U K : Type*} [Fintype C] [Fintype J] [Fintype U] [CommRing K]

/-- Congruence of the number of distinguished digits to one makes the repeated
auxiliary terms contribute precisely once. -/
theorem sum_primeQueryExponent (hm : Fintype.card J ≡ 1 [MOD ℓ])
    (X Z : C → J ⊕ U → ZMod ℓ) :
    ∑ j, primeQueryExponent X Z j = ∑ c, ∑ i, X c i * Z c i := by
  have hc : (Fintype.card J : ZMod ℓ) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).2 hm
  unfold primeQueryExponent
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, one_mul]

/-- The multiplier of the entire product is the dot-product phase. -/
theorem prod_primeQueryMultiplier (ψ : AddChar (ZMod ℓ) K) (hm : Fintype.card J ≡ 1 [MOD ℓ])
    (X Z : C → J ⊕ U → ZMod ℓ) :
    ∏ j, primeQueryMultiplier ψ X Z j = ψ (∑ c, ∑ i, X c i * Z c i) := by
  rw [← sum_primeQueryExponent hm X Z]
  exact congrArg Additive.toMul (map_sum ψ.toAddMonoidHom (primeQueryExponent X Z) _).symm

open scoped Classical in
/-- Fourier inversion of the product of the query multipliers on all frequency
tuples gives the ordinary kernel of the quadratic dot-product phase. -/
theorem primeQueryProduct_kernel_ring [NeZero ℓ] [Invertible (ℓ : K)] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ)
    (hm : Fintype.card J ≡ 1 [MOD ℓ]) (x y s t : C × (J ⊕ U) → ZMod ℓ) :
    (⅟ (ℓ : K)) ^ (2 * Fintype.card (C × (J ⊕ U))) *
        (∑ X : C × (J ⊕ U) → ZMod ℓ, ∑ Z : C × (J ⊕ U) → ZMod ℓ,
          digitPhase hζ (∑ i, ((x i - s i) * X i + (y i - t i) * Z i)) *
            ∏ j, primeQueryMultiplier (digitPhase hζ) (Function.curry X) (Function.curry Z) j) =
      primeTupleKernelRing hζ x y s t := by
  unfold primeTupleKernelRing
  congr 1
  refine Finset.sum_congr (by ext; simp) fun X _ ↦ ?_
  refine Finset.sum_congr (by ext; simp) fun Z _ ↦ ?_
  rw [prod_primeQueryMultiplier _ hm, ← AddChar.map_add_eq_mul]
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, Function.curry_apply]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeSpectrumEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier inversion for a pair of digit tuples

The additive character of a primitive root pairs each digit with its corresponding
frequency. Orthogonality on each coordinate gives the normalized negative-sign inverse.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical

variable {ι : Type*} [Fintype ι] {ℓ : ℕ}

variable [NeZero ℓ] {K : Type*} [CommRing K] {ζ : K}

variable [Invertible (ℓ : K)]

theorem primeSpectrumEquiv_apply (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (v : PrimeSpectrumDigits ι ℓ → K) (ω : PrimeSpectrumDigits ι ℓ) :
    primeSpectrumEquiv hζ v ω = ∑ x, digitPhase hζ (primeSpectrumPair x ω) * v x := rfl

theorem primeSpectrumEquiv_symm_apply (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (v : PrimeSpectrumDigits ι ℓ → K) (x : PrimeSpectrumDigits ι ℓ) :
    (primeSpectrumEquiv hζ).symm v x = (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
      ∑ ω, digitPhase hζ (-(primeSpectrumPair x ω)) * v ω := rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeSpectrumQueries
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary matrices of diagonal Fourier multipliers on paired tuples

Conjugating a pointwise multiplier by the positive-sign Fourier transform
gives its normalized inversion sum. Query powers and the full dot-product
query use the same conjugating equivalence.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open scoped Classical

variable {K ι : Type*} [CommRing K] [Fintype ι] {ℓ : ℕ} [NeZero ℓ] [Invertible (ℓ : K)] {ζ : K}

/-- The Fourier values of the ordinary conjugate are pointwise eigenvalues. -/
theorem primeSpectrumEquiv_multiplier (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (f v : PrimeSpectrumDigits ι ℓ → K) (ω : PrimeSpectrumDigits ι ℓ) :
    primeSpectrumEquiv hζ (primeSpectrumMultiplier hζ f v) ω = f ω * primeSpectrumEquiv hζ v ω := by
  rw [primeSpectrumMultiplier_apply, LinearEquiv.apply_symm_apply, Pi.mul_apply]

/-- Ordinary matrix entries are the inversion sum at the input minus the output. -/
theorem primeSpectrumMultiplier_matrix (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (f : PrimeSpectrumDigits ι ℓ → K) (s x : PrimeSpectrumDigits ι ℓ) :
    (primeSpectrumMultiplier hζ f).toMatrix' s x = (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
      ∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ,
        digitPhase hζ (∑ i, ((x.1 i - s.1 i) * X i + (x.2 i - s.2 i) * Z i)) * f (X, Z) := by
  rw [LinearMap.toMatrix'_apply, primeSpectrumMultiplier_apply, primeSpectrumEquiv_symm_apply]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Z _ => ?_
  simp only [Pi.mul_apply, primeSpectrumEquiv_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  rw [mul_comm (f (X, Z)), ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [primeSpectrumPair, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem primeSpectrumEquiv_query (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (k : PrimeSpectrumDigits ι ℓ → ZMod ℓ)
    (v : PrimeSpectrumDigits ι ℓ → K) (ω : PrimeSpectrumDigits ι ℓ) :
    primeSpectrumEquiv hζ (primeSpectrumQuery hζ k v) ω =
      digitPhase hζ (k ω) * primeSpectrumEquiv hζ v ω :=
  primeSpectrumEquiv_multiplier hζ _ _ _

theorem primeSpectrumMultiplier_pow (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (f : PrimeSpectrumDigits ι ℓ → K)
    (n : ℕ) : (primeSpectrumMultiplier hζ f) ^ n = primeSpectrumMultiplier hζ (f ^ n) :=
  ((primeSpectrumMultiplierHom hζ).map_pow f n).symm

/-- Raising a query to a digit power multiplies its exponent by that digit. -/
theorem primeSpectrumQuery_pow (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (k : PrimeSpectrumDigits ι ℓ → ZMod ℓ)
    (a : ZMod ℓ) : (primeSpectrumQuery hζ k) ^ a.val =
      primeSpectrumQuery hζ (fun ω => a * k ω) := by
  unfold primeSpectrumQuery
  rw [primeSpectrumMultiplier_pow]
  congr 1
  funext ω
  rw [Pi.pow_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem primeSpectrumQuery_pow_matrix (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (k : PrimeSpectrumDigits ι ℓ → ZMod ℓ)
    (a : ZMod ℓ) (s x : PrimeSpectrumDigits ι ℓ) :
    ((primeSpectrumQuery hζ k) ^ a.val).toMatrix' s x = (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
      ∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ,
        digitPhase hζ (∑ i, ((x.1 i - s.1 i) * X i + (x.2 i - s.2 i) * Z i)) *
          digitPhase hζ (a * k (X, Z)) := by
  rw [primeSpectrumQuery_pow]
  exact primeSpectrumMultiplier_matrix hζ _ s x

variable {C J U : Type*} [Fintype C] [Fintype J] [Fintype U]

/-- The repaired product has the ordinary matrix of the unshifted quadratic tuple query. -/
theorem primeSpectrumQueryProduct_matrix (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hm : Fintype.card J ≡ 1 [MOD ℓ]) :
    (primeSpectrumMultiplier hζ (fun ω : PrimeSpectrumDigits (C × (J ⊕ U)) ℓ =>
      ∏ j, primeQueryMultiplier (digitPhase hζ) (Function.curry ω.1) (Function.curry ω.2) j)).toMatrix' =
      Matrix.of (fun s x => primeTupleKernelRing hζ x.1 x.2 s.1 s.2) := by
  let f (ω : PrimeSpectrumDigits (C × (J ⊕ U)) ℓ) :=
    ∏ j, primeQueryMultiplier (digitPhase hζ) (Function.curry ω.1) (Function.curry ω.2) j
  ext s x
  refine (primeSpectrumMultiplier_matrix hζ f s x).trans ?_
  rw [Matrix.of_apply, ← primeQueryProduct_kernel_ring hζ hm x.1 x.2 s.1 s.2]
  congr 1
  refine Finset.sum_congr (by ext; simp) fun X _ => ?_
  exact Finset.sum_congr (by ext; simp) fun Z _ => rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeBatchParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parameters and ordinary stages of the repaired Fourier batch -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {K : Type*} [CommRing K] {ℓ m b L v f D : ℕ} [NeZero ℓ] [Invertible (ℓ : K)]
  {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]

theorem primeBatchQuery_spectral (j : Fin m)
    (x : BitLabel L v × primeRowDigits ℓ m D f → K) (ω : BitLabel L v × primeRowDigits ℓ m D f) :
    primeLabelSpectralEquiv _ (primeSpectrumEquiv hζ) (primeBatchQuery hζ L v m D f j x) ω =
      digitPhase hζ (primeQueryExponent (Function.curry ω.2.1) (Function.curry ω.2.2) j) *
        primeLabelSpectralEquiv _ (primeSpectrumEquiv hζ) x ω :=
  primeSpectrumEquiv_query hζ _ (fun a => x (ω.1,a)) ω.2

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteRows
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Serial and parallel circuits on ordinary work rows -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K α : Type*} [CommSemiring K] [Fintype α]
  {I J O I' O' : Type*} [Fintype I] [Fintype J] [Fintype I']

theorem RealizesRows.comp {F : (I → α → K) → J → α → K}
    {G : (J → α → K) → O → α → K} {c d : ℕ}
    (hG : RealizesRows G d) (hF : RealizesRows F c) : RealizesRows (G ∘ F) (d+c) :=
  RealizesOp.comp hG hF

theorem RealizesRows.id : RealizesRows (id : (I → α → K) → _) 0 :=
  RealizesOp.id

theorem RealizesRows.parallel {F : (I → α → K) → O → α → K}
    {G : (I' → α → K) → O' → α → K} {c d : ℕ}
    (hF : RealizesRows F c) (hG : RealizesRows G d) :
    RealizesRows (fun x => Sum.elim (F (x ∘ Sum.inl)) (G (x ∘ Sum.inr))) (c+d) := by
  refine Eq.mp ?_ ((RealizesOp.parallel hF hG).reindex
    (Equiv.sumProdDistrib I I' α).symm (Equiv.sumProdDistrib O O' α).symm)
  unfold RealizesRows
  congr 1
  funext x p
  rcases p with ⟨i | j, a⟩ <;> rfl

theorem RealizesRows.fanout {F : (I → α → K) → O → α → K}
    {G : (I → α → K) → O' → α → K} {c d : ℕ}
    (hF : RealizesRows F c) (hG : RealizesRows G d) :
    RealizesRows (fun x => Sum.elim (F x) (G x)) (c+d) := by
  refine Eq.mp ?_ ((RealizesOp.fanout hF hG).reindex (Equiv.refl _) (Equiv.sumProdDistrib O O' α).symm)
  unfold RealizesRows
  congr 1
  funext x p
  rcases p with ⟨i | j, a⟩ <;> rfl

theorem RealizesRows.iterate {F : (I → α → K) → I → α → K}
    {c : ℕ} (hF : RealizesRows F c) (n : ℕ) : RealizesRows (F^[n]) (n*c) := by
  induction n with
  | zero => simpa using (RealizesRows.id (I := I) (α := α) (K := K))
  | succ n ih => simpa [Function.iterate_succ, Nat.succ_mul] using ih.comp hF

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteBatch
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extracting the independent transforms from a Hermite work array -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K α L : Type*} [CommSemiring K] [Fintype α] [Fintype L] {W c : ℕ}

/-- At the end of a repair, a row stores one output vector per label.
Reading these vectors together gives the block diagonal over labels and rows. -/
theorem RealizesRows.labelBlocks [DecidableEq L] (A : L → Matrix α α K)
    (h : RealizesRows (fun (x : Fin W → L × α → K) w (p : L × α) =>
      (A p.1).mulVec (fun i => x w (p.1, i)) p.2) c) :
    RealizableAtMost (Matrix.blockDiagonal (fun p : L × Fin W => A p.1)) c := by
  let e : Fin W × (L × α) ≃ α × (L × Fin W) :=
    ⟨fun p => (p.2.2, p.2.1, p.1), fun p => (p.2.2, p.2.1, p.1), fun _ => rfl, fun _ => rfl⟩
  apply (RealizesOp.mulVec_iff _).mp
  convert RealizesOp.reindex h e e using 1
  all_goals try with_reducible_and_instances rfl
  funext x ⟨o, b⟩
  change (blockDiagonal (fun p : L × Fin W => A p.1)).mulVec x (o, b) =
    (A b.1).mulVec (fun i => x (i, b)) o
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_mul]

/-- If all labels request the same matrix, the work array supplies their full
product batch, with the independent inputs numbered consecutively. -/
theorem RealizesRows.uniformLabelBatch (M : Matrix α α K)
    (h : RealizesRows (fun (x : Fin W → L × α → K) w (p : L × α) =>
      M.mulVec (fun i => x w (p.1, i)) p.2) c) :
    RealizableAtMost (Matrix.blockDiagonal (fun _ : Fin (Fintype.card L * W) => M)) c := by
  classical
  let copies := ((Fintype.equivFin L).prodCongr (Equiv.refl (Fin W))).trans finProdFinEquiv
  let e := (Equiv.refl α).prodCongr copies
  convert (h.labelBlocks (fun _ => M)).reindex e e using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  simp [e, Matrix.blockDiagonal_apply, Matrix.reindex]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteCost
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary circuit cost of the full-rate Hermite repair

The first predictor output is retained across both branches. The check rows
undergo one spectral conversion in each direction. All the remaining mixing
acts independently at each ordinary coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section
open Matrix

variable {K α ν : Type*} [CommRing K] [Fintype α] [Fintype ν]

private theorem realizesRows_repairMixRows {m n : ℕ} (H : Matrix (Fin m) (Fin n) K) :
    RealizesRows (α := α) (repairMixRows (V := α → K) H) (Fintype.card α * n * m) := by
  have h := realizesOp_pointwise_matrix (fun _ : α => H)
  unfold RealizesRows
  simpa [repairMixRows, Finset.sum_apply, Matrix.mulVec, dotProduct] using h

private theorem realizesRows_takeLeft {I J : Type*} [Fintype I] [Fintype J] :
    RealizesRows (fun (x : (I ⊕ J) → α → K) => x ∘ Sum.inl) 0 :=
  RealizesOp.select (fun (p : I × α) => (Sum.inl p.1, p.2))

/-- Arithmetic circuit for the repaired predictor. Each stage of the pencil is
charged exactly `(ℓ+2)b` times, and each of the `2s` check rows is converted
once in each direction. The auxiliary local constant is independent of the row length. -/
theorem realizesRows_hermiteRepairProgram {W s ℓ b ps sf si : ℕ} (u : K)
    (P : (Fin W → α → K) → Fin W → α → K) (S : (α → K) ≃ₗ[K] (ν → K))
    (H : Matrix (Fin s) (Fin W) K)
    (T : ν → ((Fin s → K) × (Fin s → K)) →ₗ[K] ((Fin s → K) × (Fin s → K)))
    (hcard : Fintype.card ν = Fintype.card α)
    (hP : RealizesRows P ps) (hf : RealizesOp S sf) (hi : RealizesOp S.symm si) :
    RealizesRows (hermiteRepairProgram ℓ u (P^[b]) S H T)
      (((ℓ+2)*b)*ps + 2*s*(sf+si) + hermiteLocalCost W s * Fintype.card α) := by
  classical
  let pred := P^[b]
  let mix := repairMixRows (V := α → K) H
  let unmix := repairMixRows (V := α → K) Hᵀ
  let table := fun (x : (Fin s ⊕ Fin s) → α → K) =>
    let t := ordinaryRepairTable S T (x ∘ Sum.inl) (x ∘ Sum.inr)
    Sum.elim t.1 t.2
  have hp : RealizesRows pred (b*ps) := hP.iterate b
  have hid := RealizesRows.id (I := Fin W) (α := α) (K := K)
  have hm : RealizesRows mix (Fintype.card α * W * s) := realizesRows_repairMixRows H
  have hu : RealizesRows unmix (Fintype.card α * s * W) := realizesRows_repairMixRows Hᵀ
  have ht : RealizesRows table (2*s*sf + Fintype.card ν * (2*s)^2 + 2*s*si) := by
    exact realizesOp_ordinaryRepairTable S T hf hi
  -- After the check table, transform only the first decoded block by the predictor.
  have hcor := (hp.parallel hid).comp ((hu.parallel hu).comp (ht.comp (hm.parallel hm)))
  -- The higher power uses the retained first predictor output.
  have hpow := ((hp.iterate ℓ).fanout hid).comp
    (realizesRows_takeLeft (I := Fin W) (J := Fin W) (α := α) (K := K))
  have hbranches := (hcor.fanout hpow).comp (hp.fanout hid)
  let finish : (((Fin W ⊕ Fin W) ⊕ (Fin W ⊕ Fin W)) → K) →ₗ[K] (Fin W → K) :=
    LinearMap.pi fun i =>
      let a := LinearMap.proj (Sum.inr (Sum.inr i))
      let a' := LinearMap.proj (Sum.inr (Sum.inl i))
      let c := LinearMap.proj (Sum.inl (Sum.inl i))
      let d := LinearMap.proj (Sum.inl (Sum.inr i))
      a - u • (a' - a) - c + d
  have hfinish : RealizesRows
      (fun (x : ((Fin W ⊕ Fin W) ⊕ (Fin W ⊕ Fin W)) → α → K) i a => finish (fun j => x j a) i) (Fintype.card α * (W+W+(W+W)) * W) := by
    simpa [RealizesRows] using realizesOp_pointwise_linear (fun _ : α => finish)
  have h := hfinish.comp hbranches
  convert h using 1
  · rfl
  · rw [hcard]
    unfold hermiteLocalCost
    ring

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteLabelCost
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cost of all independent outputs of a labeled query pencil -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K α ν L : Type*} [CommRing K] [Fintype α] [Fintype ν] [Fintype L]

/-- A correct repaired pencil gives the common matrix on every label and every
independent input. The first term counts the work local to an array coordinate.
The second charges all pencil stages and the four spectral conversions per check
row, in units of a single-axis transform over its fibers. -/
theorem realizableAtMost_hermiteLabelBatch
    {W s ℓ b C stageCalls axes fibers base : ℕ} (u : K)
    (P : (Fin W → L × α → K) → Fin W → L × α → K) (S : (α → K) ≃ₗ[K] (ν → K))
    (H : Matrix (Fin s) (Fin W) K)
    (T : L × ν → ((Fin s → K) × (Fin s → K)) →ₗ[K] ((Fin s → K) × (Fin s → K)))
    (z : ν → K) (M : Matrix α α K) (hcard : Fintype.card ν = Fintype.card α)
    (hP : RealizesRows P (C * Fintype.card α + stageCalls * fibers * base))
    (hf : RealizesOp S (axes * fibers * base))
    (hi : RealizesOp S.symm (axes * fibers * base))
    (hrepair : ∀ x w, hermiteRepairProgram ℓ u (P^[b]) (primeLabelSpectralEquiv L S)
      H T x w = (primeLabelSpectralEquiv L S).symm
        ((fun p : L × ν => z p.2) * primeLabelSpectralEquiv L S (x w)))
    (hM : ∀ x, S.symm (z * S x) = M.mulVec x) :
    RealizableAtMost (Matrix.blockDiagonal (fun _ : Fin (Fintype.card L * W) => M))
      ((((ℓ+2)*b)*C + hermiteLocalCost W s * Fintype.card L) * Fintype.card α +
        (((ℓ+2)*b)*stageCalls + 4*s*Fintype.card L*axes) * fibers * base) := by
  have h := realizesRows_hermiteRepairProgram (ℓ := ℓ) (b := b) u P
    (primeLabelSpectralEquiv L S) H T (by simp [hcard]) hP
    (realizesOp_primeLabelSpectralEquiv L S hf) (realizesOp_primeLabelSpectralEquiv_symm L S hi)
  have heq : hermiteRepairProgram ℓ u (P^[b]) (primeLabelSpectralEquiv L S) H T =
      fun (x : Fin W → L × α → K) w p => M.mulVec (fun i => x w (p.1, i)) p.2 := by
    funext x w p
    rw [hrepair]
    exact congrFun (hM (fun i => x w (p.1, i))) p.2
  rw [heq] at h
  convert h.uniformLabelBatch M using 1
  all_goals try with_reducible_and_instances rfl
  simp only [Fintype.card_prod]
  ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Upper
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cost of descent for a geometric grid

An extension-field word is simulated on all coordinates of a basis. A
monomial slot requires multiplication by fixed extension scalars. A shear
slot acts independently on the base coordinates. When a word implements a
ground-field matrix, the resulting ground-field circuit realizes one copy
per basis coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

noncomputable section

variable {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
variable {D : Type*} [Fintype D] [DecidableEq D] {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Repeat a packed circuit and restrict its last batch to the required number
of inputs. The cost counts every gate over the ground field. -/
theorem realizable_from_packed {R : Type*} [CommSemiring R] {J : Type*} (T : Matrix J I R) {s : ℕ}
    (hp : RealizableAtMost (Matrix.blockDiagonal (fun _ : D => T)) s)
    (hd : 0 < Fintype.card D) (h : ℕ) :
    RealizableAtMost (Matrix.blockDiagonal (fun _ : Fin h => T)) ((h ⌈/⌉ Fintype.card D) * s) := by
  classical
  let q := h ⌈/⌉ Fintype.card D
  have hcap : h ≤ Fintype.card D * q := (ceilDiv_le_iff_le_mul hd).mp le_rfl
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin h) (β := D × Fin q)
    (by simpa using hcap)
  have hbatch := (hp.blockDiagonal (Fin q)).submatrix (batchEmbedding J f) (batchEmbedding I f)
  rw [Fintype.card_fin] at hbatch
  convert hbatch using 1
  all_goals try with_reducible_and_instances rfl
  ext ⟨j,u⟩ ⟨i,v⟩
  change (if u = v then T j i else 0) =
    if (f u).2 = (f v).2 then (if (f u).1 = (f v).1 then T j i else 0) else 0
  by_cases huv : u = v
  · simp [huv]
  · have hf : f u ≠ f v := fun he => huv (f.injective he)
    by_cases h₂ : (f u).2 = (f v).2
    · have h₁ : (f u).1 ≠ (f v).1 := fun h₁ => hf (Prod.ext h₁ h₂)
      simp [huv, h₁, h₂]
    · simp [huv, h₂]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeBatch
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Batching active and inactive digits in a tensor-power Fourier transform -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Kronecker

theorem primeTransform_add {K : Type*} [CommSemiring K] (ℓ a h : ℕ) (ζ : K) :
    primeTransform ℓ (a + h) ζ =
      (primeTransform ℓ a ζ ⊗ₖ primeTransform ℓ h ζ).submatrix
        (digitSplitEquiv ℓ a h) (digitSplitEquiv ℓ a h) := by
  ext i j
  exact Fin.prod_univ_add (fun d => ζ ^ ((i d).val * (j d).val))

/-- Apply a packed first transform along each row, padding its last batch, followed
by independent copies of the second transform on the other coordinate. -/
theorem complexity_kronecker_split_batch {K : Type*} [CommSemiring K] {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (A : Matrix I I K)
    (B : Matrix J J K) (W : ℕ) (hW : 0 < W) :
    complexity (A ⊗ₖ B) ≤
      (Fintype.card J ⌈/⌉ W) * complexity (Matrix.blockDiagonal (fun _ : Fin W => A)) +
      Fintype.card I * complexity B := by
  let e := (Equiv.refl I).prodCongr (Fintype.equivFin J)
  have hp := realizable_from_packed A
    (realizableAtMost_complexity (Matrix.blockDiagonal (fun _ : Fin W => A)))
    (by simpa using hW) (Fintype.card J)
  have hA : RealizableAtMost (A ⊗ₖ (1 : Matrix J J K))
      ((Fintype.card J ⌈/⌉ W) * complexity (Matrix.blockDiagonal (fun _ : Fin W => A))) := by
    rw [Matrix.kronecker_one]
    have hs := hp.submatrix e e.toEmbedding
    convert hs using 1
    · ext x y
      simp [e, Matrix.blockDiagonal_apply]
    · simp
  have hB : RealizableAtMost ((1 : Matrix I I K) ⊗ₖ B) (Fintype.card I * complexity B) := by
    rw [Matrix.one_kronecker]
    exact ((realizableAtMost_complexity B).blockDiagonal I).reindex _ _
  apply (complexity_le_iff ..).mpr
  simpa [← Matrix.mul_kronecker_mul] using hA.mul hB

/-- A circuit bound for a single digit transform from a packed transform on
the first `a` digits and unbatched transforms on the `h` remaining digits. -/
theorem primeTransform_complexity_split_batch {K : Type*} [CommSemiring K] (ℓ a h W : ℕ) (ζ : K)
    (hW : 0 < W) :
    complexity (primeTransform ℓ (a + h) ζ) ≤
      (ℓ ^ h ⌈/⌉ W) * complexity (Matrix.blockDiagonal (fun _ : Fin W => primeTransform ℓ a ζ)) +
      ℓ ^ a * complexity (primeTransform ℓ h ζ) := by
  have hp := complexity_kronecker_split_batch (primeTransform ℓ a ζ) (primeTransform ℓ h ζ) W hW
  let e := digitSplitEquiv ℓ a h
  rw [primeTransform_add]
  exact (complexity_le_iff ..).mpr (by
    simpa [e] using ((complexity_le_iff ..).mp hp).submatrix e e.toEmbedding)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeKernel
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite batch reduction for the fixed-prime Fourier kernel

The repair and rectangle routing of the companion paper produce a batch on
`A * f` digits, with `W` independent rows and `σ` calls on a single f-digit
axis. The finite saving is `σ / W < A ^ θ`. Inactive digits provide batches,
and increasing the number reserved for this purpose absorbs the final
partially filled batch.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter
open scoped Topology

variable {K : Type*} [CommSemiring K]

private theorem exists_padding {ℓ A W σ : ℕ} {θ : ℝ} (hℓ : 1 < ℓ)
    (hs : (σ : ℝ) / W < (A : ℝ) ^ θ) :
    ∃ r : ℕ, A ≤ r ∧ (σ : ℝ) / W * (1 + (W : ℝ) / (ℓ : ℝ) ^ r) < (A : ℝ) ^ θ := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hℓ : (1 : ℝ) < ℓ)
  have hl : Tendsto (fun r : ℕ => (σ : ℝ) / W * (1 + (W : ℝ) / (ℓ : ℝ) ^ r))
      atTop (𝓝 ((σ : ℝ) / W)) := by
    simpa using ((ht.const_div_atTop (W : ℝ)).const_add 1).const_mul ((σ : ℝ) / W)
  exact ((eventually_ge_atTop A).and (hl.eventually_lt_const hs)).exists

/-- Solve the single-array recurrence after reserving enough inactive digits
that `A * (1 + f) ≤ 1 + k` in every recursive call. -/
private theorem power_bound_of_recursion {T : ℕ → ℝ} {A k₀ : ℕ} {b C θ small : ℝ}
    (hA : 0 < A) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hs : b < (A : ℝ) ^ θ)
    (hsmall : 0 ≤ small) (hbase : ∀ k < k₀, T k ≤ small)
    (hstep : ∀ k, k₀ ≤ k → ∃ f < k, A * (1 + f) ≤ 1 + k ∧ T k ≤ C + b * T f) :
    ∀ k : ℕ, T k ≤ max (1 + small) (C / ((A : ℝ) ^ θ - b)) * (1 + (k : ℝ)) ^ θ := by
  let D := max (1 + small) (C / ((A : ℝ) ^ θ - b))
  have hD : 0 < D := lt_of_lt_of_le (by linarith : 0 < 1 + small) (le_max_left _ _)
  have hC : C ≤ D * ((A : ℝ) ^ θ - b) := (div_le_iff₀ (sub_pos.mpr hs)).mp (le_max_right _ _)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hone (u : ℕ) : 1 ≤ (1 + (u : ℝ)) ^ θ :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) u]) hθ
    by_cases hk : k < k₀
    · calc
        T k ≤ small := hbase k hk
        _ ≤ D := (by linarith : small ≤ 1 + small).trans (le_max_left _ _)
        _ ≤ D * (1 + (k : ℝ)) ^ θ := le_mul_of_one_le_right hD.le (hone k)
    · obtain ⟨f, hfk, hsize, hrec⟩ := hstep k (by omega)
      have hsize' : (A : ℝ) * (1 + (f : ℝ)) ≤ 1 + (k : ℝ) := by exact_mod_cast hsize
      have hpow := Real.rpow_le_rpow (by positivity) hsize' hθ
      rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity)] at hpow
      have hcost := le_mul_of_one_le_right (mul_nonneg hD.le (sub_nonneg.mpr hs.le)) (hone f)
      calc
        T k ≤ C + b * T f := hrec
        _ ≤ C + b * (D * (1 + (f : ℝ)) ^ θ) := by gcongr; exact ih f hfk
        _ ≤ D * ((A : ℝ) ^ θ * (1 + (f : ℝ)) ^ θ) := by linarith [hC.trans hcost]
        _ ≤ D * (1 + (k : ℝ)) ^ θ := mul_le_mul_of_nonneg_left hpow hD.le

/-- Real-valued upper bound on the integer number of batches, accounting
for the last, possibly padded, batch. -/
private theorem ceil_div_real_le (H W : ℕ) (hW : 0 < W) :
    ((H ⌈/⌉ W : ℕ) : ℝ) ≤ (H : ℝ) / W + 1 := by
  rw [Nat.ceilDiv_eq_add_pred_div, show H + W - 1 = H + (W - 1) by omega]
  have hn := Nat.div_mul_le_self (H + (W - 1)) W
  have h : (H + (W-1)) / W * W ≤ H + W := by omega
  have h' : (((H + (W-1)) / W : ℕ) : ℝ) * W ≤ (H : ℝ) + W := by exact_mod_cast h
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  calc
    _ ≤ ((H : ℝ) + W) / W := (le_div_iff₀ hW').mpr h'
    _ = (H : ℝ) / W + 1 := by field_simp


private theorem normalized_split {x y z V U H W σ C : ℝ}
    (hV : 0 < V) (hU : 0 < U) (hH : 1 ≤ H) (hW : 1 ≤ W) (hC : 0 ≤ C)
    (h : x ≤ (H / W + 1) * (C * V + σ * (V / U) * y) + V * z) :
    x / (V * H) ≤ 2 * C + z / H + σ / W * (1 + W / H) * (y / U) := by
  have hp : 0 < H := by linarith
  have hw : 0 < W := by linarith
  have hinv : 1 / W + 1 / H ≤ 2 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hW,
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hH]
  calc
    x / (V * H) ≤ ((H / W + 1) * (C * V + σ * (V / U) * y) + V * z) / (V * H) :=
      div_le_div_of_nonneg_right h (mul_pos hV hp).le
    _ = C * (1 / W + 1 / H) + z / H + σ / W * (1 + W / H) * (y / U) := by
      field_simp
      ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hinv hC]

private theorem primeTransform_bound_padded {ℓ A W σ C r : ℕ} {ζ : K} {θ : ℝ}
    (hℓ : 1 < ℓ) (hA : 0 < A) (hW : 0 < W) (hθ : 0 ≤ θ) (hr : A ≤ r)
    (hsave : (σ : ℝ) / W * (1 + (W : ℝ) / (ℓ : ℝ)^r) < (A : ℝ)^θ)
    (hbatch : PrimeKernelBatch ℓ A W σ C ζ) :
    ∀ k : ℕ, (complexity (primeTransform ℓ k ζ) : ℝ) ≤
      paddedKernelConstant ℓ A W σ C r θ * (ℓ : ℝ) ^ k * (1 + (k : ℝ)) ^ θ := by
  let V (k : ℕ) : ℝ := (ℓ : ℝ) ^ k
  let S (k : ℕ) : ℝ := complexity (primeTransform ℓ k ζ)
  let T (k : ℕ) : ℝ := S k / V k
  let b := (σ : ℝ) / W * (1 + (W : ℝ) / V r)
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hV (k : ℕ) : 1 ≤ V k := one_le_pow₀ (by exact_mod_cast hℓ.le)
  have hpV (k : ℕ) : 0 < V k := zero_lt_one.trans_le (hV k)
  have hS (k : ℕ) : 0 ≤ S k := Nat.cast_nonneg _
  have hT (k : ℕ) : 0 ≤ T k := div_nonneg (hS k) (hV k |>.trans' zero_le_one)
  let small := V (r + A)
  have hsmall (k : ℕ) (hk : k < r + A) : T k ≤ small := by
    have dense : complexity (primeTransform ℓ k ζ) ≤ ℓ^k * ℓ^k := by
      simpa using (complexity_le_iff _ _).mpr (realizableAtMost_card_mul_card (primeTransform ℓ k ζ))
    calc
      T k ≤ V k := (div_le_iff₀ (hpV k)).mpr (by dsimp [S, V]; exact_mod_cast dense)
      _ ≤ small := pow_le_pow_right₀ (by exact_mod_cast hℓ.le) hk.le
  have hb : 0 ≤ b := mul_nonneg (by positivity) (by linarith [div_nonneg (Nat.cast_nonneg W) (hpV r).le])
  have hstep (k : ℕ) (hk : r + A ≤ k) : ∃ f < k, A * (1 + f) ≤ 1 + k ∧
      T k ≤ (2 * C + small) + b * T f := by
    let f := (k - r) / A
    let h := r + (k - r) % A
    have dh : A * f + h = k := by
      have := Nat.mod_add_div (k - r) A
      dsimp [f, h]
      omega
    have hf : 0 < f := Nat.div_pos (by omega) hA
    have hrl : r ≤ h := Nat.le_add_right _ _
    have hrem : h < r + A := Nat.add_lt_add_left (Nat.mod_lt _ hA) _
    have haf : f ≤ A * f := Nat.le_mul_of_pos_left _ hA
    refine ⟨f, by omega, by rw [Nat.mul_add, Nat.mul_one]; omega, ?_⟩
    have hsplit := primeTransform_complexity_split_batch ℓ (A*f) h W ζ hW
    have hactive := (complexity_le_iff _ _).mpr (hbatch f hf)
    have raw := hsplit.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hactive) _)
    have hraw : S k ≤ ((ℓ ^ h ⌈/⌉ W : ℕ) : ℝ) *
        ((C : ℝ) * V (A*f) + σ * V ((A-1)*f) * S f) + V (A*f) * S h := by
      dsimp only [V, S]
      rw [← dh]
      exact_mod_cast raw
    have hVol : V ((A-1)*f) = V (A*f) / V f := by
      apply (eq_div_iff (hpV f).ne').mpr
      dsimp [V]
      rw [← pow_add]
      congr 1
      rw [← Nat.succ_mul, show (A - 1).succ = A by omega]
    have hH : V r ≤ V h := pow_le_pow_right₀ (by exact_mod_cast hℓ.le) hrl
    have hh := ceil_div_real_le (ℓ ^ h) W hW
    push_cast at hh
    have hbudget : S k ≤ (V h / W + 1) *
        ((C : ℝ) * V (A*f) + σ * (V (A*f) / V f) * S f) + V (A*f) * S h := by
      rw [← hVol]
      exact hraw.trans (add_le_add_left (mul_le_mul_of_nonneg_right hh
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hpV _).le)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hpV _).le) (hS _)))) _)
    have hnorm := normalized_split (hpV _) (hpV f) (hV h) hW' (Nat.cast_nonneg C) hbudget
    have htotal : V (A*f) * V h = V k := by dsimp [V]; rw [← pow_add, dh]
    rw [htotal] at hnorm
    have hcoeff : (σ : ℝ) / W * (1 + (W : ℝ) / V h) ≤ b :=
      mul_le_mul_of_nonneg_left (add_le_add_right
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hpV r) hH) _) (by positivity)
    exact hnorm.trans (add_le_add (add_le_add_right (hsmall h hrem) _)
      (mul_le_mul_of_nonneg_right hcoeff (hT f)))
  have hbound := power_bound_of_recursion hA hb hθ hsave (hpV (r + A)).le hsmall hstep
  intro k
  have hh := (div_le_iff₀ (hpV k)).mp (hbound k)
  change S k ≤ max (1 + small) ((2 * C + small) / ((A : ℝ)^θ - b)) * V k * (1 + (k : ℝ))^θ
  linarith only [hh]

universe u

/-- Fixed arity, width, call count and local cost give a constant uniform
in the field and primitive root in the companion prime-tensor estimate. -/
theorem uniform_primeTransform_bound_of_batch {ℓ A W σ C : ℕ} {θ : ℝ}
    (hℓ : 1 < ℓ) (hA : 0 < A) (hW : 0 < W) (hθ : 0 ≤ θ)
    (hsaving : (σ : ℝ) / W < (A : ℝ) ^ θ) :
    ∃ D > (0 : ℝ), ∀ (F : Type u) [CommSemiring F] (ζ : F), PrimeKernelBatch ℓ A W σ C ζ →
      ∀ k : ℕ, (complexity (primeTransform ℓ k ζ) : ℝ) ≤ D * (ℓ : ℝ)^k * (1 + (k : ℝ))^θ := by
  obtain ⟨r, hr, hsave⟩ := exists_padding hℓ hsaving
  refine ⟨paddedKernelConstant ℓ A W σ C r θ, ?_, fun _ _ _ hb =>
    primeTransform_bound_padded hℓ hA hW hθ hr hsave hb⟩
  exact lt_of_lt_of_le (show 0 < 1 + (ℓ : ℝ)^(r+A) by positivity) (le_max_left _ _)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeTemplate
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compilation of a prime-kernel template

The oracle used by the repair and routing construction is an ordinary circuit
on one `f`-digit axis of a work row. Other live coordinates pass through the
call. This file keeps the local gate count and the number of axis calls
separate until the template is instantiated.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [CommSemiring K]

/-- Substitute an actual f-digit Fourier circuit in every axis call. -/
theorem PrimeTemplateProgram.compile {ℓ f F : ℕ} {ζ : K} {I O : Type} {M : Matrix O I K}
    {c s : ℕ} (p : PrimeTemplateProgram ℓ f F ζ M c s) :
    RealizableAtMost M (c + s * F * complexity (primeTransform ℓ f ζ)) := by
  induction p with
  | localCircuit hp => simpa using hp
  | axis T =>
    classical
    have haxis := (realizableAtMost_complexity (primeTransform ℓ f ζ)).blockDiagonal (Fin F)
    have hpass : RealizableAtMost (1 : Matrix T T K) 0 := by
      refine ⟨0, le_rfl, ⟨.nil, fun i => .scaled 1 (.inl i)⟩, ?_⟩
      ext i j
      simp [Circuit.matrix, Circuit.eval, Readout.eval, Matrix.one_apply, Pi.single_apply]
    simpa using haxis.fromBlocks hpass
  | serial _ _ ihM ihN =>
    convert ihM.mul ihN using 1
    all_goals try with_reducible_and_instances rfl
    ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeTemplateReindex
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wiring prime Fourier templates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [CommSemiring K] {ℓ f F c s : ℕ} {ζ : K}
variable {I O I' O' : Type} {M : Matrix O I K}

private theorem diagonal_free {J : Type} [DecidableEq J] (a : J → K) :
    RealizableAtMost (Matrix.diagonal a) 0 := by
  refine ⟨0, le_rfl, ⟨.nil, fun i => .scaled (a i) (.inl i)⟩, ?_⟩
  ext i j
  by_cases h : i = j <;> simp [Circuit.matrix, Circuit.eval, Readout.eval, h]

private theorem one_free (J : Type) [DecidableEq J] : RealizableAtMost (1 : Matrix J J K) 0 := by
  simpa using diagonal_free (fun _ : J => (1 : K))

/-- Select output rows and set omitted input coordinates to zero using only wiring. -/
theorem PrimeTemplateProgram.submatrix [Fintype O] [Fintype I]
    (p : PrimeTemplateProgram ℓ f F ζ M c s) (g : O' → O) (h : I' ↪ I) :
    PrimeTemplateProgram ℓ f F ζ (M.submatrix g h) c s := by
  classical
  have hl := (one_free (K := K) O).submatrix g (Function.Embedding.refl O)
  have hr := (one_free (K := K) I).submatrix id h
  have hprod := ((PrimeTemplateProgram.localCircuit hl).serial p).serial (.localCircuit hr)
  change PrimeTemplateProgram ℓ f F ζ
    (((1 : Matrix O O K).submatrix g (Equiv.refl O)) * M *
      (1 : Matrix I I K).submatrix (Equiv.refl I) h) _ _ at hprod
  rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one] at hprod
  simpa [Matrix.submatrix_submatrix] using hprod

/-- Relabel the external wires of a template at its original gate and call budgets. -/
theorem PrimeTemplateProgram.reindex [Fintype O] [Fintype I]
    (p : PrimeTemplateProgram ℓ f F ζ M c s) (eo : O ≃ O') (ei : I ≃ I') :
    PrimeTemplateProgram ℓ f F ζ (Matrix.reindex eo ei M) c s :=
  p.submatrix eo.symm ei.symm.toEmbedding

/-- Apply free diagonal scalings to the input and output wires of a complete template. -/
theorem PrimeTemplateProgram.diagonal [Fintype O] [Fintype I]
    (p : PrimeTemplateProgram ℓ f F ζ M c s) (b : O → K) (a : I → K) :
    PrimeTemplateProgram ℓ f F ζ (Matrix.of fun o i => b o * (a i * M o i)) c s := by
  classical
  have q := ((PrimeTemplateProgram.localCircuit (diagonal_free b)).serial p).serial
    (.localCircuit (diagonal_free a))
  have he : Matrix.diagonal b * M * Matrix.diagonal a =
      Matrix.of (fun o i => b o * (a i * M o i)) := by
    ext o i
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc, mul_comm (a i)]
  simpa [he] using q

/-- A single oracle call on a bank indexed by any finite set of the prescribed cardinality. -/
theorem PrimeTemplateProgram.axis_blockDiagonal (T : Type) [Fintype T] [DecidableEq T]
    (hT : Fintype.card T = F) :
    PrimeTemplateProgram ℓ f F ζ (Matrix.blockDiagonal fun _ : T => primeTransform ℓ f ζ) 0 1 := by
  classical
  let e := (Fintype.equivFinOfCardEq hT).symm
  let g := (Equiv.sumEmpty ((Fin f → Fin ℓ) × Fin F) Empty).trans
    (Equiv.prodCongr (Equiv.refl (Fin f → Fin ℓ)) e)
  have p := (PrimeTemplateProgram.axis (ℓ := ℓ) (f := f) (F := F) (ζ := ζ) Empty).reindex g g
  convert p using 1
  all_goals try with_reducible_and_instances rfl
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [g, Matrix.reindex_apply, Matrix.blockDiagonal_apply, Equiv.sumEmpty]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointCost
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Axis calls for partial Fourier transforms

With the other coordinates carried as spectators, a transform of `d` blocks
of `f` digits takes exactly `d` calls in the prime-kernel template.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Kronecker

variable {K : Type*} [CommSemiring K] {ℓ f F : ℕ} {ζ : K}

/-- Transform two sets of coordinates successively, retaining the spectators.
Both stages keep their original one-axis oracle and its fiber count. -/
theorem PrimeTemplateProgram.blockKronecker {X Y T : Type}
    [Fintype X] [Fintype Y] [Fintype T] [DecidableEq X] [DecidableEq Y] [DecidableEq T]
    {A : Matrix X X K} {B : Matrix Y Y K} {c d s t : ℕ}
    (ha : PrimeTemplateProgram ℓ f F ζ (Matrix.blockDiagonal fun _ : Y × T => A) c s)
    (hb : PrimeTemplateProgram ℓ f F ζ (Matrix.blockDiagonal fun _ : X × T => B) d t) :
    PrimeTemplateProgram ℓ f F ζ (Matrix.blockDiagonal fun _ : T => A ⊗ₖ B) (c + d) (s + t) := by
  let ea := (Equiv.prodAssoc X Y T).symm
  let eb := (Equiv.prodAssoc Y X T).symm.trans ((Equiv.prodComm Y X).prodCongr (Equiv.refl T))
  have hA : Matrix.reindex ea ea (Matrix.blockDiagonal fun _ : Y × T => A) =
      Matrix.blockDiagonal fun _ : T => A ⊗ₖ (1 : Matrix Y Y K) := by
    ext ⟨⟨i,j⟩,u⟩ ⟨⟨i',j'⟩,v⟩
    by_cases hj : j = j' <;> by_cases hu : u = v <;>
      simp [ea, Matrix.reindex_apply, Matrix.blockDiagonal_apply, hj, hu]
  have hB : Matrix.reindex eb eb (Matrix.blockDiagonal fun _ : X × T => B) =
      Matrix.blockDiagonal fun _ : T => (1 : Matrix X X K) ⊗ₖ B := by
    ext ⟨⟨i,j⟩,u⟩ ⟨⟨i',j'⟩,v⟩
    by_cases hi : i = i' <;> by_cases hu : u = v <;>
      simp [eb, Matrix.reindex_apply, Matrix.blockDiagonal_apply, hi, hu]
  have pa := ha.reindex ea ea
  have pb := hb.reindex eb eb
  rw [hA] at pa
  rw [hB] at pb
  simpa only [← Matrix.blockDiagonal_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul] using pa.serial pb

/-- A partial Fourier transform on `d` axes of `f` digits, with all other
coordinates indexed by `T`, uses one call per axis. For zero axes the
template consists only of identity wiring and needs no fiber-count hypothesis. -/
theorem primeTemplate_partialTransform (ζ : K) (d : ℕ) (T : Type)
    [Fintype T] [DecidableEq T] (hF : 0 < d → ℓ ^ ((d - 1) * f) * Fintype.card T = F) :
    PrimeTemplateProgram ℓ f F ζ (Matrix.blockDiagonal fun _ : T => primeTransform ℓ (d * f) ζ) 0 d := by
  induction d generalizing T with
  | zero =>
    apply PrimeTemplateProgram.localCircuit
    refine ⟨0, le_rfl, ⟨.nil, fun o => .scaled 1 (.inl o)⟩, ?_⟩
    ext ⟨x,t⟩ ⟨y,u⟩
    have hxy : x = y := by
      funext i
      have : i.val < 0 := by simpa using i.isLt
      omega
    haveI : IsEmpty (Fin (0 * f)) := by rw [Nat.zero_mul]; infer_instance
    by_cases ht : t = u <;>
      simp [Circuit.matrix, Circuit.eval, Readout.eval, Matrix.blockDiagonal_apply,
        ht, hxy, primeTransform]
  | succ d ih =>
    let X := Fin (d * f) → Fin ℓ
    let Y := Fin f → Fin ℓ
    have hFib : ℓ ^ (d * f) * Fintype.card T = F := by simpa using hF (Nat.succ_pos d)
    have ha := ih (Y × T) (fun hd => by
      rw [Fintype.card_prod, ← Nat.mul_assoc]
      change ℓ ^ ((d - 1) * f) * Fintype.card (Fin f → Fin ℓ) * Fintype.card T = F
      simp only [Fintype.card_fun, Fintype.card_fin, ← pow_add]
      rwa [show (d - 1) * f + f = d * f by
        rw [← Nat.succ_mul, show (d - 1).succ = d by omega]])
    have hb := PrimeTemplateProgram.axis_blockDiagonal (ℓ := ℓ) (f := f) (ζ := ζ) (X × T)
      (by simpa [X] using hFib)
    have p := ha.blockKronecker hb
    rw [Nat.succ_mul]
    let e := (digitSplitEquiv ℓ (d * f) f).symm.prodCongr (Equiv.refl T)
    convert p.reindex e e using 1
    all_goals try with_reducible_and_instances rfl
    ext ⟨x,t⟩ ⟨y,u⟩
    simp [e, Matrix.reindex_apply, Matrix.blockDiagonal_apply, primeTransform_add]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeSpectralCost
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Converting a full work row and removing its quadratic chirps

The paired column coordinates pack into the digits of the ordinary positive-sign
transform. Negating the frequencies and multiplying by the inverse volume gives
the inverse conversion. For the product query, free input and output phases and
a swap of the output halves recover the unnormalized transform on every row.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open scoped Classical

variable {ι : Type} [Fintype ι] {ℓ n f A F c s : ℕ} [NeZero ℓ]
variable {K : Type*} [CommRing K] {ζ : K}

private theorem digitRep_val (z : ZMod ℓ) : ((ZMod.finEquiv ℓ).symm z).val = z.val := by
  cases ℓ with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ _ => rfl

omit [Fintype ι] in
private theorem pack_inl (e : (ι ⊕ ι) ≃ Fin n) (x : PrimeSpectrumDigits ι ℓ) (i : ι) :
    (primePackDigits e x (e (.inl i))).val = (x.1 i).val := by
  obtain ⟨x,y⟩ := x
  simpa [primePackDigits, Equiv.arrowCongr] using digitRep_val (x i)

omit [Fintype ι] in
private theorem pack_inr (e : (ι ⊕ ι) ≃ Fin n) (x : PrimeSpectrumDigits ι ℓ) (i : ι) :
    (primePackDigits e x (e (.inr i))).val = (x.2 i).val := by
  obtain ⟨x,y⟩ := x
  simpa [primePackDigits, Equiv.arrowCongr] using digitRep_val (y i)

/-- In the packed coordinates the full spectral pairing is exactly the prime transform. -/
theorem primeTransform_packDigits (hζ : IsPrimitiveRoot ζ ℓ) (e : (ι ⊕ ι) ≃ Fin n)
    (x ω : PrimeSpectrumDigits ι ℓ) :
    primeTransform ℓ n ζ (primePackDigits e x) (primePackDigits e ω) =
      digitPhase hζ (primeSpectrumPair x ω) := by
  rw [primeTransform_apply, ← e.prod_comp, Fintype.prod_sum_type]
  simp only [pack_inl, pack_inr, primeSpectrumPair, Finset.sum_add_distrib,
    AddChar.map_add_eq_mul, digitPhase_sum]
  simp only [digitPhase_apply, ZMod.val_mul, ← pow_eq_pow_mod _ hζ.pow_eq_one]

omit [NeZero ℓ] in
private theorem pair_comm (x y : PrimeSpectrumDigits ι ℓ) :
    primeSpectrumPair x y = primeSpectrumPair y x := by
  unfold primeSpectrumPair
  simp only [mul_comm]

variable [Invertible (ℓ : K)]

/-- Conversion from ordinary to frequency coordinates uses one call for each f-digit axis. -/
theorem primeTemplate_spectral_forward (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hsize : 2 * Fintype.card ι = A * f) :
    PrimeTemplateProgram ℓ f (ℓ ^ ((A-1)*f)) ζ
      (primeSpectrumEquiv (ι := ι) hζ).toLinearMap.toMatrix' 0 A := by
  let e := digitOrdering hsize
  let g (x : PrimeSpectrumDigits ι ℓ) := (primePackDigits e x, ())
  have p := primeTemplate_partialTransform (ℓ := ℓ) (f := f) (F := ℓ ^ ((A-1)*f)) ζ A Unit (fun _ => by simp)
  have h := p.submatrix g ⟨g, fun _ _ h => (primePackDigits e).injective (congrArg Prod.fst h)⟩
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext o i
  change primeSpectrumEquiv hζ (Pi.single i 1) o =
    Matrix.blockDiagonal (fun _ : Unit => primeTransform ℓ (A*f) ζ) (g o) (g i)
  rw [primeSpectrumEquiv_apply]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, if_true, Matrix.blockDiagonal_apply, g]
  rw [pair_comm i o, primeTransform_packDigits]

/-- Negating the output and rescaling by the inverse volume gives the inverse
conversion for the same number of axis calls, including zero-dimensional rows. -/
theorem primeTemplate_spectral_inverse (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hsize : 2 * Fintype.card ι = A * f) :
    PrimeTemplateProgram ℓ f (ℓ ^ ((A-1)*f)) ζ
      (primeSpectrumEquiv (ι := ι) hζ).symm.toLinearMap.toMatrix' 0 A := by
  let p := primeTemplate_spectral_forward hζ hsize
  let e := Equiv.neg (PrimeSpectrumDigits ι ℓ)
  have h := (p.reindex e (Equiv.refl _)).diagonal
    (fun _ => (⅟ (ℓ : K)) ^ (2 * Fintype.card ι)) (fun _ => (1 : K))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext o i
  change (primeSpectrumEquiv hζ).symm (Pi.single i 1) o =
    (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) * (1 * primeSpectrumEquiv hζ (Pi.single i 1) (-o))
  rw [primeSpectrumEquiv_symm_apply, primeSpectrumEquiv_apply, one_mul]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  congr 2
  rw [pair_comm o i]
  unfold primeSpectrumPair
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change -(i.1 j * o.1 j + i.2 j * o.2 j) = i.1 j * -(o.1 j) + i.2 j * -(o.2 j)
  ring

/-- Multiplying the two chirps by their inverse phases, undoing the volume
normalization, and exchanging output halves gives the bare transform entry. -/
theorem primeTupleKernelRing_removeChirps (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (e : (ι ⊕ ι) ≃ Fin n) (o i : PrimeSpectrumDigits ι ℓ) :
    ((ℓ : K) ^ Fintype.card ι * digitPhase hζ (chirpArgument o)) *
      (digitPhase hζ (chirpArgument i) * primeTupleKernelRing hζ i.1 i.2 o.1 o.2) =
    primeTransform ℓ n ζ (primePackDigits e o.swap) (primePackDigits e i) := by
  let ψ := digitPhase hζ
  have hinv (v : PrimeSpectrumDigits ι ℓ) : ψ (chirpArgument v) * ψ (-chirpArgument v) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hnorm : (ℓ : K) ^ Fintype.card ι * (⅟ (ℓ : K)) ^ Fintype.card ι = 1 := by
    rw [← mul_pow, mul_invOf_self, one_pow]
  rw [primeTupleKernelRing_eq_fourierPhase, primeTransform_packDigits, pair_comm o.swap i]
  change (_ * ψ (chirpArgument o)) * (ψ (chirpArgument i) *
    (_ * ψ (-chirpArgument i) * ψ (-chirpArgument o) * ψ (primeSpectrumPair i o.swap))) =
    ψ (primeSpectrumPair i o.swap)
  calc
    _ = ((ℓ : K) ^ Fintype.card ι * (⅟ (ℓ : K)) ^ Fintype.card ι) *
        (ψ (chirpArgument o) * ψ (-chirpArgument o)) *
        (ψ (chirpArgument i) * ψ (-chirpArgument i)) * ψ (primeSpectrumPair i o.swap) := by ring
    _ = _ := by rw [hnorm, hinv, hinv]; simp

/-- A simultaneous quadratic-kernel template gives the exact unnormalized
prime transform on the same batch with unchanged gate and axis-call budgets. -/
theorem primeTemplate_batchedTupleKernel {B : Type} [Fintype B] [DecidableEq B]
    (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (hsize : 2 * Fintype.card ι = n)
    (p : PrimeTemplateProgram ℓ f F ζ (Matrix.blockDiagonal (fun _ : B =>
      Matrix.of (fun o i : PrimeSpectrumDigits ι ℓ => primeTupleKernelRing hζ i.1 i.2 o.1 o.2))) c s) :
    PrimeTemplateProgram ℓ f F ζ (Matrix.blockDiagonal (fun _ : B => primeTransform ℓ n ζ)) c s := by
  let e := digitOrdering hsize
  let ei := (primePackDigits (ℓ := ℓ) e).prodCongr (Equiv.refl B)
  let eo := ((Equiv.prodComm _ _).trans (primePackDigits (ℓ := ℓ) e)).prodCongr (Equiv.refl B)
  let a (x : PrimeSpectrumDigits ι ℓ × B) := digitPhase hζ (chirpArgument x.1)
  let b (x : PrimeSpectrumDigits ι ℓ × B) := (ℓ : K) ^ Fintype.card ι * a x
  have q := (p.diagonal b a).reindex eo ei
  convert q using 1
  all_goals try with_reducible_and_instances rfl
  ext o i
  obtain ⟨⟨x,v⟩,rfl⟩ := eo.surjective o
  obtain ⟨⟨y,w⟩,rfl⟩ := ei.surjective i
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply,
    Matrix.blockDiagonal_apply]
  change (if v = w then primeTransform ℓ n ζ (primePackDigits e x.swap) (primePackDigits e y) else 0) =
    b (x,v) * (a (y,w) * if v = w then primeTupleKernelRing hζ y.1 y.2 x.1 x.2 else 0)
  split_ifs
  · exact (primeTupleKernelRing_removeChirps hζ e x y).symm
  · simp

/-- Free monomial maps also recover a simultaneous bare transform from
a batch of quadratic-kernel binary circuits at their original size. -/
theorem realizableAtMost_batchedTupleKernel {B : Type} [Fintype B] [DecidableEq B]
    (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (hsize : 2 * Fintype.card ι = n)
    (p : RealizableAtMost (Matrix.blockDiagonal (fun _ : B =>
      Matrix.of (fun o i : PrimeSpectrumDigits ι ℓ => primeTupleKernelRing hζ i.1 i.2 o.1 o.2))) c) :
    RealizableAtMost (Matrix.blockDiagonal (fun _ : B => primeTransform ℓ n ζ)) c := by
  simpa using (primeTemplate_batchedTupleKernel (f := 0) (F := 0) hζ hsize (.localCircuit p)).compile

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeHermiteTransform
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier batch obtained from the compiled Hermite repair

The same corrected multiplier acts on every label, and removing its quadratic
input and output phases recovers the ordinary prime transform on every row.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {K : Type*} [CommRing K] {ℓ : ℕ} [NeZero ℓ] [Invertible (ℓ : K)]
variable {C J U L : Type} [Fintype C] [Fintype J] [Fintype U] [Fintype L]

local notation "Digits" => PrimeSpectrumDigits (C × (J ⊕ U)) ℓ

/-- A compiled and correct pencil stage supplies a batch of ordinary prime
Fourier transforms. Its call coefficient includes both directions of the
spectral table and all powers of the shared pencil. -/
theorem realizableAtMost_primeTransform_of_hermiteRepair
    {W s b A f localCoeff stageCalls : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hm : Fintype.card J ≡ 1 [MOD ℓ]) (hsize : 2 * Fintype.card (C × (J ⊕ U)) = A*f)
    (u : K) (P : (Fin W → L × Digits → K) → Fin W → L × Digits → K)
    (H : Matrix (Fin s) (Fin W) K)
    (T : L × Digits → ((Fin s → K) × (Fin s → K)) →ₗ[K] ((Fin s → K) × (Fin s → K)))
    (hP : RealizesRows P (localCoeff * Fintype.card Digits +
      stageCalls * ℓ ^ ((A-1)*f) * complexity (primeTransform ℓ f ζ)))
    (hrepair : let S := primeLabelSpectralEquiv L (primeSpectrumEquiv (ι := C × (J ⊕ U)) hζ)
      ∀ x w, hermiteRepairProgram ℓ u (P^[b]) S H T x w =
        S.symm ((fun p : L × Digits =>
          ∏ j, primeQueryMultiplier (digitPhase hζ) (Function.curry p.2.1) (Function.curry p.2.2) j) *
            S (x w))) :
    RealizableAtMost
      (Matrix.blockDiagonal (fun _ : Fin (Fintype.card L * W) => primeTransform ℓ (A*f) ζ))
      ((((ℓ+2)*b)*localCoeff + hermiteLocalCost W s * Fintype.card L) * ℓ ^ (A*f) +
        (((ℓ+2)*b)*stageCalls + 4*s*Fintype.card L*A) * ℓ ^ ((A-1)*f) * complexity (primeTransform ℓ f ζ)) := by
  let S := primeSpectrumEquiv (ι := C × (J ⊕ U)) hζ
  let z (ω : Digits) := ∏ j, primeQueryMultiplier (digitPhase hζ) (Function.curry ω.1) (Function.curry ω.2) j
  let M := Matrix.of (fun o i : Digits => primeTupleKernelRing hζ i.1 i.2 o.1 o.2)
  have hM : ∀ x, S.symm (z * S x) = M.mulVec x := by
    intro x
    change (primeSpectrumMultiplier hζ z) x = M.mulVec x
    have he : (primeSpectrumMultiplier hζ z).toMatrix' = M := primeSpectrumQueryProduct_matrix hζ hm
    rw [← he, LinearMap.toMatrix'_mulVec]
  have hf : RealizesOp S (A * ℓ ^ ((A-1)*f) * complexity (primeTransform ℓ f ζ)) := RealizesOp.of_toMatrix' S.toLinearMap (by
    have hs := (primeTemplate_spectral_forward hζ hsize).compile
    rw [zero_add] at hs
    convert! hs using 1)
  have hi : RealizesOp S.symm (A * ℓ ^ ((A-1)*f) * complexity (primeTransform ℓ f ζ)) := RealizesOp.of_toMatrix' S.symm.toLinearMap (by
    have hs := (primeTemplate_spectral_inverse hζ hsize).compile
    rw [zero_add] at hs
    convert! hs using 1)
  have hk := realizableAtMost_hermiteLabelBatch u P S H T z M rfl hP hf hi hrepair hM
  have hvol : Fintype.card Digits = ℓ ^ (A*f) := by
    simp only [PrimeSpectrumDigits, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_add]
    rw [← hsize]
    congr 1
    simp [two_mul]
  rw [hvol] at hk
  exact realizableAtMost_batchedTupleKernel hζ hsize hk

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeStrictSaving
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Choosing finite parameters for the prime tensor kernel

The label length is fixed before fixing the alphabet. With alphabet size
`q = 2^b`, take `m = ℓ * q^(L - L/ℓ) + 1`. This guarantees the required
congruence and bounds the charged-rectangle cost per label. Choosing
`L` to be an even multiple of `ℓ` makes the square-root exponent integral.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter
open scoped Topology

private theorem exists_bit_width (L : ℕ) (M : ℝ) :
    ∃ b : ℕ, 1 ≤ b ∧ M ≤ (2 : ℝ)^b ∧ (1 + b)^L ≤ 2^b := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt L (by norm_num : (1 : ℝ) < 2)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨b, hb, hM, hL⟩ := ((eventually_ge_atTop 1).and
    ((hpow.eventually_ge_atTop M).and (hlim.eventually_lt_const
      (by positivity : (0 : ℝ) < 1 / 2^L)))).exists
  refine ⟨b, hb, hM, ?_⟩
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hl' : (b : ℝ)^L * 2^L < 2^b := by
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).mp hL |>.trans_eq (one_mul _)
  have ht : (1+(b:ℝ))^L ≤ (2:ℝ)^b := calc
    (1+(b:ℝ))^L ≤ (b * 2 : ℝ)^L := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by rw [mul_pow]; exact hl'.le
  exact_mod_cast ht

private theorem cost_exponents {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {θ : ℝ} (hθ : 1/2 < θ) :
    ∃ L v : ℕ, ℓ ≤ L ∧ L - L / ℓ = 2*v ∧
      ((v + 3*(ℓ-1) + 14 : ℕ) : ℝ) < ((2*v : ℕ) : ℝ) * θ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (((3*(ℓ-1) + 14 : ℕ) : ℝ) / (2*θ - 1))
  have hpos : 0 < 2*θ - 1 := by linarith
  have hh := (div_lt_iff₀ hpos).mp hn
  have hn' : 0 < n := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hh
    linarith [Nat.cast_nonneg (α := ℝ) (ℓ-1)]
  let v := (ℓ-1)*n
  have hv : n ≤ v := Nat.le_mul_of_pos_left _ (by omega)
  have hreal : (n : ℝ) ≤ v := by exact_mod_cast hv
  refine ⟨(2*n)*ℓ, v, Nat.le_mul_of_pos_left _ (by positivity), ?_, ?_⟩
  · rw [Nat.mul_div_cancel _ (by omega : 0 < ℓ)]
    have he : ℓ = (ℓ-1)+1 := by omega
    conv_lhs => lhs; rhs; rw [he]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    dsimp [v]
    ac_rfl
  · push_cast at hh ⊢
    nlinarith only [hh, mul_le_mul_of_nonneg_right hreal hpos.le]

private theorem stage_bound {ℓ m q v : ℕ} (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (hq : 10 ≤ q) (hℓq : ℓ+2 ≤ q) (hvq : 2*v+2 ≤ q)
    (hmq : m = ℓ*q^(2*v)+1) :
    ((ℓ : ℝ)+2) * countPencilOrder ℓ m ≤ (q : ℝ)^(v+7) := by
  let Q : ℝ := q
  have hQ : 10 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hQ₁ : 1 ≤ Q := by linarith
  have hQ₀ : 0 < Q := by linarith
  have hℓQ : (ℓ : ℝ) + 2 ≤ Q := by dsimp [Q]; exact_mod_cast hℓq
  have hQpow : 1 ≤ Q^(2*v) := one_le_pow₀ hQ₁
  have hmeq : (m : ℝ) = ℓ * Q^(2*v) + 1 := by dsimp [Q]; exact_mod_cast hmq
  have hml : (m : ℝ) ≤ Q^(2*v+1) := by
    rw [pow_succ, hmeq]
    nlinarith only [mul_le_mul_of_nonneg_right hℓQ (zero_le_one.trans hQpow), hQpow]
  have hlog : Real.log (2*(m:ℝ)) ≤ Q^2 := calc
    _ ≤ Real.log (Q^(2*v+2)) := by
      apply Real.log_le_log (by positivity)
      rw [show 2*v+2 = (2*v+1)+1 by omega, pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hml (by norm_num : (0:ℝ) ≤ 2),
        mul_le_mul_of_nonneg_left (show 2 ≤ Q by linarith) (pow_nonneg hQ₀.le (2*v+1))]
    _ = ((2*v+2 : ℕ) : ℝ) * Real.log Q := Real.log_pow Q _
    _ ≤ Q * Q := by
      apply mul_le_mul (by dsimp [Q]; exact_mod_cast hvq) (Real.log_le_self hQ₀.le)
        (Real.log_nonneg hQ₁) hQ₀.le
    _ = _ := (sq Q).symm
  have hs : Real.sqrt ((m : ℝ) * Real.log (2*m)) ≤ Q^(v+2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ Q^(2*v+1) * Q^2 := mul_le_mul_of_nonneg_right hml
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*m))) |>.trans
          (mul_le_mul_of_nonneg_left hlog (by positivity))
      _ = Q^(2*v+3) := (pow_add ..).symm
      _ ≤ Q^((v+2)*2) := pow_le_pow_right₀ hQ₁ (by omega)
      _ = _ := pow_mul ..
  have hstage := countRepair_stages_le hℓ hm
  have hpart : 8*((ℓ:ℝ)-1)*Real.sqrt ((m:ℝ)*Real.log (2*m)) + 2 ≤ Q^3 * Q^(v+2) := by
    have h8 : 8*((ℓ:ℝ)-1) ≤ Q*Q := by nlinarith [sq_nonneg (Q-8)]
    have hmain := mul_le_mul h8 hs (Real.sqrt_nonneg _) (mul_self_nonneg Q)
    have hh := one_le_pow₀ hQ₁ (n := v+2)
    have hgap : 2 ≤ Q^3-Q*Q := by nlinarith [mul_nonneg (sq_nonneg Q) (show 0 ≤ Q-2 by linarith)]
    nlinarith only [hmain, mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ Q^3-Q*Q), hgap]
  calc
    _ ≤ _ := hstage
    _ ≤ (Q * Q) * (Q^3 * Q^(v+2)) := by
      apply mul_le_mul _ hpart _ (mul_self_nonneg Q)
      · exact mul_le_mul hℓQ (by linarith) (Nat.cast_nonneg _) hQ₀.le
      · have hr : (2:ℝ) ≤ ℓ := by exact_mod_cast hℓ
        nlinarith [mul_nonneg (show 0 ≤ 8*((ℓ:ℝ)-1) by linarith) (Real.sqrt_nonneg ((m:ℝ)*Real.log (2*m)))]
    _ = Q^(v+7) := by ring

/-- For any constants depending only on the radix and label length, one finite
choice of query count and alphabet gives the strict recursion saving. The same
choice works for every auxiliary dimension within the Gram feature bound. -/
theorem exists_primeKernel_strict_saving {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {θ : ℝ}
    (hθ : 1/2 < θ) (C : ℕ → ℝ) :
    ∃ L b m : ℕ, ℓ ≤ L ∧ 1 ≤ b ∧ 2 ≤ m ∧ m ≡ 1 [MOD ℓ] ∧
      ∀ D : ℕ, 1 ≤ D → D ≤ 1 + (1 + L*2^b)^(ℓ-1) →
        let q : ℝ := 2^b
        C L * (((ℓ : ℝ)+2) * countPencilOrder ℓ m * D *
          ((1+(b:ℝ))^L + (m:ℝ)/q^(L-L/ℓ)) + ((m:ℝ)+D)/(m:ℝ)^3) <
          ((2*(m+D-1) : ℕ) : ℝ)^θ := by
  obtain ⟨L, v, hL, hv, hgap⟩ := cost_exponents hℓ hθ
  obtain ⟨b, hb, hbig, hinc⟩ := exists_bit_width L
    (max (C L) ((10 + ℓ + 2 + L + 2*v + 2 : ℕ) : ℝ))
  let q : ℕ := 2^b
  have hqbig : 10 + ℓ + 2 + L + 2*v + 2 ≤ q := by
    have h := (le_max_right _ _).trans hbig
    dsimp [q]
    exact_mod_cast h
  have hq : 10 ≤ q := by omega
  let m := ℓ*q^(2*v)+1
  have hqp : 0 < q^(2*v) := pow_pos (by omega) _
  have hm : 2 ≤ m := by dsimp [m] <;> nlinarith
  refine ⟨L, b, m, hL, hb, hm, ?_, ?_⟩
  · simp [m, Nat.ModEq]
  intro D hD hDrank
  let Q : ℝ := q
  have hQeq : Q = (2:ℝ)^b := by simp [Q,q]
  change C L * (_ + _) < _
  have hQ : 10 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hQ₁ : 1 ≤ Q := by linarith
  have hQ₀ : 0 < Q := by linarith
  have hsmall (i : ℕ) : 1 ≤ Q^i := one_le_pow₀ hQ₁
  have hℓQ : (ℓ:ℝ)+2 ≤ Q := by dsimp [Q]; exact_mod_cast (by omega : ℓ+2 ≤ q)
  have hLQ : (L:ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast (by omega : L ≤ q)
  have hcQ : C L ≤ Q := by rw [hQeq]; exact (le_max_left ..).trans hbig
  have hmeq : (m:ℝ) = ℓ * Q^(2*v) + 1 := by simp [m,Q]
  have hmr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hstage := stage_bound hℓ hm hq (by omega : ℓ+2 ≤ q) (by omega : 2*v+2 ≤ q) rfl
  have hinc' : (1+(b:ℝ))^L ≤ Q := by dsimp [Q]; exact_mod_cast hinc
  have hcharged : (m:ℝ) / Q^(L-L/ℓ) ≤ Q := by
    rw [hv, div_le_iff₀ (pow_pos hQ₀ _), hmeq]
    nlinarith only [mul_le_mul_of_nonneg_right hℓQ (pow_nonneg hQ₀.le (2*v)), hsmall (2*v)]
  let a := 3*(ℓ-1)
  have haux : (D:ℝ) ≤ Q^(a+1) := by
    have hr : (D:ℝ) ≤ 1+(1 + L*Q)^(ℓ-1) := by dsimp [Q,q]; exact_mod_cast hDrank
    have hpoly : 1+(L:ℝ)*Q ≤ Q^3 := by
      nlinarith [mul_le_mul_of_nonneg_right hLQ hQ₀.le,
        mul_nonneg (show 0 ≤ Q-2 by linarith) (sq_nonneg Q), sq_nonneg (Q-1)]
    have hs := pow_le_pow_left₀ (show 0 ≤ 1+(L:ℝ)*Q by positivity) hpoly (ℓ-1)
    rw [← pow_mul] at hs
    rw [pow_succ]
    nlinarith only [hr, hs, hsmall a, mul_le_mul_of_nonneg_right
      (show 2 ≤ Q by linarith) (pow_nonneg hQ₀.le a)]
  have hhalf : ((ℓ:ℝ)+2) * countPencilOrder ℓ m * D *
      ((1+(b:ℝ))^L + (m:ℝ)/Q^(L-L/ℓ)) ≤ Q^(v+a+10) := calc
    _ ≤ (Q^(v+7) * Q^(a+1)) * Q^2 := by
      apply mul_le_mul _ (by nlinarith [sq_nonneg (Q-1)]) (by positivity) (by positivity)
      exact mul_le_mul hstage haux (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring
  have hrep : ((m:ℝ)+D)/(m:ℝ)^3 ≤ Q^(a+2) := by
    have hmon : (m:ℝ) ≤ (m:ℝ)^3 := by nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-1 by linarith) (sq_nonneg (m:ℝ))]
    calc
      _ = (m:ℝ)/(m:ℝ)^3 + (D:ℝ)/(m:ℝ)^3 := add_div ..
      _ ≤ 1 + (D:ℝ) := add_le_add ((div_le_one₀ (by positivity)).mpr hmon)
        (div_le_self (by positivity) (by linarith))
      _ ≤ Q^(a+2) := by
        rw [show a+2 = (a+1)+1 by omega, pow_succ]
        nlinarith only [haux, hsmall (a+1), mul_le_mul_of_nonneg_right
          (show 2 ≤ Q by linarith) (pow_nonneg hQ₀.le (a+1))]
  have hupper : C L * (((ℓ:ℝ)+2) * countPencilOrder ℓ m * D *
      ((1+(b:ℝ))^L + (m:ℝ)/Q^(L-L/ℓ)) + ((m:ℝ)+D)/(m:ℝ)^3) ≤
      Q^(v+a+14) := calc
    _ ≤ Q * (Q^(v+a+10) + Q^(v+a+10)) := by
      apply mul_le_mul hcQ _ (by positivity) hQ₀.le
      exact add_le_add hhalf (hrep.trans (pow_le_pow_right₀ hQ₁ (by omega)))
    _ ≤ Q^(v+a+12) := by
      rw [show v+a+12 = (v+a+10)+2 by omega, pow_add Q (v+a+10) 2]
      nlinarith only [mul_le_mul_of_nonneg_right (show 2*Q ≤ Q^2 by nlinarith [sq_nonneg (Q-1)])
        (pow_nonneg hQ₀.le (v+a+10))]
    _ ≤ Q^(v+a+14) := pow_le_pow_right₀ hQ₁ (by omega)
  have harity : Q^(2*v) ≤ ((2*(m+D-1):ℕ):ℝ) := by
    have hbase : q^(2*v) ≤ m := by
      dsimp [m]
      exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ _)
    dsimp [Q]
    exact_mod_cast (by omega : q^(2*v) ≤ 2*(m+D-1))
  rw [← hQeq]
  apply lt_of_le_of_lt hupper
  calc
    Q^(v+a+14) = Q^((v+a+14:ℕ):ℝ) := (Real.rpow_natCast ..).symm
    _ < Q^(((2*v : ℕ):ℝ)*θ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hgap
    _ = (Q^(2*v))^θ := by rw [Real.rpow_mul hQ₀.le, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) harity (by linarith)

/-- The predicted call budget divided by the number of independent inputs
falls strictly below the recursion threshold. Expanding every row in a
scalar-extension basis of positive size `H` preserves this ratio. -/
theorem exists_primeKernelCallBudget_lt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {θ : ℝ} (hθ : 1/2 < θ) :
    ∃ L b m : ℕ, ℓ ≤ L ∧ 1 ≤ b ∧ 2 ≤ m ∧ m ≡ 1 [MOD ℓ] ∧
      ∀ D : ℕ, 1 ≤ D → D ≤ 1 + (1+L*2^b)^(ℓ-1) →
        ∀ R H : ℕ, 0 < R → 0 < H →
          ((H * primeKernelCallBudget ℓ L b m D R : ℕ) : ℝ) /
            ((H * R * (2^b)^L : ℕ) : ℝ) < ((2*(m+D-1) : ℕ) : ℝ)^θ := by
  let C (L : ℕ) := 8 * (ℓ:ℝ) * (2:ℝ)^L
  obtain ⟨L,b,m,hL,hb,hm,hcong,hcost⟩ := exists_primeKernel_strict_saving hℓ hθ C
  refine ⟨L,b,m,hL,hb,hm,hcong,?_⟩
  intro D hD hDr R H hR hH
  let q : ℝ := 2^b
  let U : ℝ := ((ℓ:ℝ)+2)*countPencilOrder ℓ m*D
  let S : ℝ := (R/(2*m^3) : ℕ)
  let I : ℝ := (1+(b:ℝ))^L
  let X : ℝ := (m:ℝ)/q^(L-L/ℓ)
  have hq : 0 < q := by dsimp [q] <;> positivity
  have hU : 0 ≤ U := by dsimp [U] <;> positivity
  have hI : 0 ≤ I := by dsimp [I] <;> positivity
  have hX : 0 ≤ X := by dsimp [X] <;> positivity
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hℓ' : (2:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hqt : q^(L/ℓ) * q^(L-L/ℓ) = q^L := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self ..)]
  have hXeq : X * q^L = m * q^(L/ℓ) := by
    rw [← hqt]
    dsimp [X]
    field_simp
  have hS : S * (2*m^3) ≤ R := by
    dsimp [S]
    exact_mod_cast Nat.div_mul_le_self R (2*m^3)
  have hA : ((2*(m+D-1) : ℕ):ℝ) ≤ 2*((m:ℝ)+D) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le (m+D) 1)
  have hlb : 1 ≤ (2:ℝ)^L := one_le_pow₀ (by norm_num)
  have hCoef₁ : 4*(ℓ:ℝ) ≤ C L := by dsimp [C]; nlinarith only [hℓ', mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg (α:=ℝ) ℓ)]
  have hCoef₂ : 2*(ℓ:ℝ)*2^L ≤ C L := by dsimp [C] <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) ℓ) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) L)]
  have hCoef₃ : 4 ≤ C L := by linarith
  have hpencil : U * (2*(ℓ:ℝ)) * (2*I + 2^L * X) ≤ C L * (U*(I+X)) := by
    nlinarith only [mul_le_mul_of_nonneg_right hCoef₁ (mul_nonneg hU hI),
      mul_le_mul_of_nonneg_right hCoef₂ (mul_nonneg hU hX)]
  have hconv : 4*S*((2*(m+D-1):ℕ):ℝ)/(R:ℝ) ≤ C L * (((m:ℝ)+D)/m^3) := by
    have hSc : 0 ≤ S := Nat.cast_nonneg _
    calc
      _ ≤ 4*S*(2*((m:ℝ)+D))/(R:ℝ) := by gcongr
      _ ≤ 4 * (((m:ℝ)+D)/m^3) := by
        rw [mul_div_assoc', div_le_div_iff₀ hR' (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right hS (show 0 ≤ 4*((m:ℝ)+D) by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoef₃ (by positivity)
  apply lt_of_le_of_lt _ (hcost D hD hDr)
  calc
    _ = U * (2*(ℓ:ℝ)) * (2*I + 2^L*X) + 4*S*((2*(m+D-1):ℕ):ℝ)/R := by
      simp only [primeKernelCallBudget, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]
      change (H:ℝ) * (((ℓ+2)*countPencilOrder ℓ m) * (2*ℓ*D*R) *
        (2*q^L*I + m*(2^L*q^(L/ℓ))) + 4*S*(2*((m+D-1:ℕ):ℝ))*q^L) /
          (H*R*q^L) = _
      rw [show (m:ℝ)*(2^L*q^(L/ℓ)) = 2^L*(X*q^L) by rw [hXeq]; ring]
      dsimp [U]
      field_simp
    _ ≤ _ := by linarith only [hpencil, hconv]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeConcreteBatch
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.vector_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed Fourier batch from its ordinary pencil stage

One routed pencil at a time is compiled in ordinary coordinates. Applying it
to the same arrays through the full Hermite program produces independent Fourier
transforms at every label and clock row, with the prescribed call count.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {K : Type*} [CommRing K] {ℓ L v m : ℕ} [Fact ℓ.Prime]
  [Invertible (ℓ : K)] {ζ : K}

set_option maxHeartbeats 1200000 in
/-- A compiler for the one-stage routed predictor suffices for the entire
strictly-saving batch. Local gates and recursive calls have separate budgets. -/
theorem primeKernelBatch_of_compiledStage (S : PrimeRectangleSystem K ℓ L v)
    (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (p : PrimeRepairPencil ℓ m (countPencilOrder ℓ m) hζ)
    (ρ : Fin (primePredictorRows ℓ m (countPencilOrder ℓ m)) → K)
    (hρ : Pairwise fun i j => IsUnit (ρ i-ρ j)) (hm : 2 ≤ m) (hcong : m ≡ 1 [MOD ℓ])
    (hstage : ∃ C : ℕ, ∀ f : ℕ, 0 < f →
      RealizesRows (primeConcreteStage hζ S p f)
        (C * Fintype.card (primeRowDigits ℓ m S.D f) +
          primePencilCalls ℓ L v m S.D (primePredictorRows ℓ m (countPencilOrder ℓ m)) *
            ℓ^((2*(m+S.D-1)-1)*f) * complexity (primeTransform ℓ f ζ))) :
    ∃ C : ℕ, PrimeKernelBatch ℓ (2*(m+S.D-1)) ((2^v)^L * primePredictorRows ℓ m (countPencilOrder ℓ m))
      (primeKernelCallBudget ℓ L v m S.D (primePredictorRows ℓ m (countPencilOrder ℓ m))) C ζ := by
  let b := countPencilOrder ℓ m
  let W := primePredictorRows ℓ m b
  let s := countRepairChecks ℓ m (b ^ primeClockDigits ℓ m b)
  let labels := (2^v)^L
  let A := 2 * (m+S.D-1)
  obtain ⟨C,hC⟩ := hstage
  refine ⟨((ℓ+2)*b)*C + hermiteLocalCost W s * labels, fun f hf => ?_⟩
  let Y := primeRowDigits ℓ m S.D f
  let spec := primeSpectrumEquiv (ι := Fin f × (Fin m ⊕ Fin (S.D-1))) hζ
  let k : BitLabel L v × Y → Fin m → ZMod ℓ :=
    fun ω => primeQueryExponent (Function.curry ω.2.1) (Function.curry ω.2.2)
  obtain ⟨T,hT⟩ := p.correct (Fact.out : ℓ.Prime).two_le hm (⅟ (ℓ : K)) (invOf_mul_self _)
    ρ hρ (primeLabelSpectralEquiv (BitLabel L v) spec) k (primeBatchQuery hζ L v m S.D f)
    (fun j x ω => primeBatchQuery_spectral hζ j x ω)
  have hsize : 2 * Fintype.card (Fin f × (Fin m ⊕ Fin (S.D-1))) = A*f := by
    have hD := S.dimension_pos
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, A]
    rw [show m+(S.D-1) = m+S.D-1 by omega]
    ring
  have h := realizableAtMost_primeTransform_of_hermiteRepair
    (C := Fin f) (J := Fin m) (U := Fin (S.D-1)) (L := BitLabel L v)
    (A := A) (f := f) (b := b) (W := W) (s := s) (localCoeff := C)
    (stageCalls := primePencilCalls ℓ L v m S.D W) hζ (by simpa only [Fintype.card_fin] using hcong) hsize (⅟ (ℓ : K))
    (primeConcreteStage hζ S p f) (repairCheck ρ s) T (by
      have h := hC f hf
      convert! h using 1
      all_goals try with_reducible_and_instances rfl
      all_goals congr! 5) hT
  have hl : Fintype.card (BitLabel L v) = labels := by simp [labels, BitLabel, BitLetter]
  rw [hl] at h
  have hcalls : ((ℓ+2)*b) * primePencilCalls ℓ L v m S.D W + 4*s*labels*A =
      primeKernelCallBudget ℓ L v m S.D W := by
    dsimp only [primeKernelCallBudget, primePencilCalls, countRepairChecks, W, s, b, labels, A, primePredictorRows]
    ring
  rw [← hcalls]
  exact h

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeBatchDescent
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Descent after the prime Fourier recursion

The finite repair extension depends only on the fixed template. We run the
whole recursion there before restricting scalars. Thus the cost of expanding
an extension gate in a basis is paid once, and the strict saving of recursive
calls per independent row is preserved.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R E : Type*} [CommSemiring R] [CommSemiring E]

theorem primeTransform_map (φ : R →+* E) (ℓ k : ℕ) (ζ : R) :
    (primeTransform ℓ k ζ).map φ = primeTransform ℓ k (φ ζ) := by
  ext i j
  simp [primeTransform]

/-- One constant works for every ground ring and every finite free repair
extension of rank at most `d` that realizes the given batch. -/
theorem uniform_primeTransform_bound_of_extension_batch {ℓ A W σ C d : ℕ} {θ : ℝ}
    (hℓ : 1 < ℓ) (hA : 0 < A) (hW : 0 < W) (hθ : 0 ≤ θ)
    (hs : (σ : ℝ) / W < (A : ℝ)^θ) :
    ∃ B > (0 : ℝ), ∀ (R E : Type*) [CommRing R] [CommRing E] [Algebra R E]
      (D : Type*) [Fintype D] (_ : Module.Basis D R E) (_ : D),
      Fintype.card D ≤ d → ∀ ζ : R, PrimeKernelBatch ℓ A W σ C (algebraMap R E ζ) →
        ∀ k : ℕ, (complexity (primeTransform ℓ k ζ) : ℝ) ≤
          B * (ℓ : ℝ)^k * (1 + (k : ℝ))^θ := by
  obtain ⟨B, hB, bound⟩ := uniform_primeTransform_bound_of_batch (C := C) hℓ hA hW hθ hs
  refine ⟨2 * (d : ℝ)^2 * B + d + 1, by positivity, ?_⟩
  intro R E _ _ _ D _ b d₀ hd ζ hb k
  have hbnd := bound E (algebraMap R E ζ) hb k
  have h := complexity_le_of_extensionBasis b d₀ (primeTransform ℓ k ζ)
  rw [primeTransform_map] at h
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  have h' : (complexity (primeTransform ℓ k ζ) : ℝ) ≤
      2 * (d : ℝ)^2 * complexity (primeTransform ℓ k (algebraMap R E ζ)) + d * (ℓ : ℝ)^k := by
    exact_mod_cast h.trans (Nat.add_le_add (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd 2))) (Nat.mul_le_mul_right _ hd))
  have hone : 1 ≤ (1 + (k : ℝ)) ^ θ :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hθ
  have he := mul_le_mul_of_nonneg_left hbnd (show 0 ≤ 2 * (d : ℝ)^2 by positivity)
  have hp := mul_le_mul_of_nonneg_left hone (show 0 ≤ (d : ℝ) * (ℓ : ℝ)^k by positivity)
  linarith only [h', he, hp,
    mul_nonneg (show 0 ≤ (ℓ : ℝ)^k by positivity) (zero_le_one.trans hone)]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCoefficientRing
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficients for the integral prime Fourier kernel

Adjoining a zero of the prime cyclotomic polynomial to the integers with
the radix inverted gives one coefficient ring for a whole family of
transforms. Its universal property specializes a circuit even to rings
with zero divisors.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

private theorem radixBase_nontrivial (p : ℕ) [Fact p.Prime] : Nontrivial (PrimeRadixBase p) :=
  (radixHom (p := p) (R := ℚ) (isUnit_iff_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).domain_nontrivial

private theorem adjoinRoot_nontrivial_of_monic_Q556_p1 {R : Type*} [CommRing R] [Nontrivial R]
    {f : Polynomial R} (hf : f.Monic) (h : 0 < f.degree) : Nontrivial (AdjoinRoot f) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top, hf.isUnit_iff]
  rintro rfl
  simp at h

instance instNontrivialPrimeCoefficientRingOfFactPrime (p : ℕ) [Fact p.Prime] : Nontrivial (PrimeCoefficientRing p) := by
  let := radixBase_nontrivial p
  apply adjoinRoot_nontrivial_of_monic_Q556_p1 (cyclotomic.monic p _)
  rw [← natDegree_pos_iff_degree_pos, natDegree_cyclotomic]
  exact Nat.totient_pos.mpr (Fact.out : p.Prime).pos

theorem primeCoefficientRing_radix_unit (p : ℕ) : IsUnit (p : PrimeCoefficientRing p) := by
  have h : IsUnit (p : PrimeRadixBase p) := by
    simpa using (IsLocalization.Away.algebraMap_isUnit (S := PrimeRadixBase p) (p : ℤ))
  simpa using h.map (algebraMap (PrimeRadixBase p) (PrimeCoefficientRing p))

theorem primeCoefficientRoot_sum (p : ℕ) [Fact p.Prime] :
    ∑ i ∈ Finset.range p, primeCoefficientRoot p ^ i = 0 := by
  have h := AdjoinRoot.eval₂_root (cyclotomic p (PrimeRadixBase p))
  simpa only [cyclotomic_prime, eval₂_finsetSum, eval₂_pow, eval₂_X] using h

theorem primeCoefficientRoot_pow (p : ℕ) [Fact p.Prime] : primeCoefficientRoot p ^ p = 1 := by
  apply sub_eq_zero.mp
  rw [← geom_sum_mul, primeCoefficientRoot_sum, zero_mul]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCyclotomicRepair
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite coefficient environment of a repaired prime Fourier template

The clock and parity-check nodes are chosen using just the number of queries
and the radix. Their power-basis extension works for every row length.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset

variable {R : Type*} [CommRing R] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]

/-- The construction uses only relations preserved under base change. -/
theorem exists_primeRepairEnvironment_of_sum [Nontrivial R] {ζ : R} (hp : IsUnit (ℓ : R))
    (hpow : ζ ^ ℓ = 1) (hsum : ∑ i ∈ Finset.range ℓ, ζ ^ i = 0) (m : ℕ) :
    Nonempty (PrimeRepairEnvironment ζ ℓ m) := by
  let a := primeRepairExtensionExponent ℓ m
  let b := countPencilOrder ℓ m
  let k := Nat.clog ℓ (max 2 (repairWindowDegree ℓ m))
  let W := primePredictorRows ℓ m b
  let E := PrimeRepairExtension ζ ℓ m
  let : Nontrivial E := primeCyclotomicExtension_nontrivial ζ a
  let : NeZero b := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hk : k ≤ a+1 := (le_max_left _ _).trans (Nat.le_succ a)
  have hW : W ≤ ℓ ^ (a + 1) :=
    (Nat.clog_le_iff_le_pow (Fact.out : ℓ.Prime).one_lt).mp
      ((le_max_right _ _).trans (Nat.le_succ a))
  obtain ⟨hξ, hξu⟩ := primeCyclotomicRoot_power_data a k hk hp hpow hsum
  obtain ⟨hz,hu⟩ := primeCyclotomicRoot_power_data a 1 (Nat.succ_le_succ (Nat.zero_le a)) hp hpow hsum
  have hζ : IsPrimitiveRoot (algebraMap R E ζ) ℓ := by
    simpa only [Nat.add_one_sub_one, primeCyclotomicRoot_pow, pow_one] using hz
  have hunit : ∀ i, 0 < i → i < ℓ → IsUnit ((algebraMap R E ζ) ^ i - 1) := by
    simpa only [Nat.add_one_sub_one, primeCyclotomicRoot_pow, pow_one] using hu
  have hℓ : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have hb := (le_max_right 2 (repairWindowDegree ℓ m)).trans (countPencilOrder_bounds hℓ m).1
  obtain ⟨pencil⟩ := exists_primeRepairPencil (b := b) hζ hξ.pow_eq_one hξu hb
  have hr : IsUnit (ℓ : E) := by simpa using hp.map (algebraMap R E)
  exact ⟨⟨hζ, PrimeSpectrumOrthogonal.of_unit_sub hζ hunit, ↑hr.unit⁻¹,
    by simp, pencil, _, primeCyclotomicNodes_pairwise_of_sum a hp hpow hsum hW⟩⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeKernelSpecialization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing a fixed-prime Fourier circuit along a coefficient homomorphism -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section Coefficients

variable {R S I O : Type*} [Semiring R] [Semiring S]

/-- Applying a coefficient homomorphism to every gate and readout preserves the gate budget. -/
theorem RealizableAtMost.mapCoeff {M : Matrix O I R} {s : ℕ}
    (h : RealizableAtMost M s) (φ : R →+* S) : RealizableAtMost (M.map φ) s := by
  obtain ⟨r, hr, p, rfl⟩ := h
  exact ⟨r, hr, p.mapCoeff φ, p.matrix_mapCoeff φ⟩

/-- The specialized matrix can be realized with the size of an optimal source circuit. -/
theorem complexity_mapCoeff_le [Fintype I] [Fintype O] (φ : R →+* S) (M : Matrix O I R) :
    complexity (M.map φ) ≤ complexity M :=
  (complexity_le_iff ..).2 ((realizableAtMost_complexity M).mapCoeff φ)

end Coefficients

/-- A Fourier kernel bound specializes to any image of its generating root. -/
theorem complexity_primeTransform_map_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (ℓ k : ℕ) (ζ : R) :
    complexity (primeTransform ℓ k (φ ζ)) ≤ complexity (primeTransform ℓ k ζ) := by
  rw [← primeTransform_map]
  exact complexity_mapCoeff_le φ _

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleFreeCounts
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.vector_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Incidence costs of free rectangles

Deleting the rectangles at distances divisible by the prime leaves at most
one incident rectangle per cut pattern at a fixed endpoint. Summing this
per-label bound controls the combined work at all free endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Classical

variable {L b : ℕ}

private theorem card_freeBit_incidence_le (ℓ : ℕ) (P : BitRectangle L b → Prop) :
    Fintype.card {R : FreeBitRectangle ℓ L b // P R.val} ≤
      Fintype.card {R : BitRectangle L b // P R} :=
  Fintype.card_le_of_injective (fun R => (⟨R.val.val, R.property⟩ : {R // P R}))
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun R : {R // P R} => R.val) h))

/-- A fixed source can use at most one free rectangle per cut pattern. -/
theorem card_freeBitSource_incidence_le (ℓ : ℕ) (v : BitLabel L b) :
    Fintype.card {R : FreeBitRectangle ℓ L b // v ∈ bitSources R.val} ≤ (1+b)^L := by
  exact (card_freeBit_incidence_le ℓ (fun R => v ∈ bitSources R)).trans_eq
    (card_bitSource_incidence v)

/-- A fixed target can use at most one free rectangle per cut pattern. -/
theorem card_freeBitTarget_incidence_le (ℓ : ℕ) (v : BitLabel L b) :
    Fintype.card {R : FreeBitRectangle ℓ L b // v ∈ bitTargets R.val} ≤ (1+b)^L := by
  exact (card_freeBit_incidence_le ℓ (fun R => v ∈ bitTargets R)).trans_eq
    (card_bitTarget_incidence v)

private theorem sum_card_bitEndpoints_le {T : Type*} [Fintype T]
    (E : T → Set (BitLabel L b))
    (h : ∀ v, Fintype.card {R // v ∈ E R} ≤ (1+b)^L) :
    (∑ R, Fintype.card {v // v ∈ E R}) ≤ (2^b)^L * (1+b)^L := by
  classical
  calc
    _ = ∑ v : BitLabel L b, Fintype.card {R // v ∈ E R} := by
      simp_rw [Fintype.card_subtype, Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _v : BitLabel L b, (1+b)^L := Finset.sum_le_sum fun v _ => h v
    _ = _ := by simp [BitLabel, BitLetter]

/-- Total source incidences over all free rectangles. -/
theorem sum_card_freeBitSources_le (ℓ L b : ℕ) :
    (∑ R : FreeBitRectangle ℓ L b, Fintype.card {v // v ∈ bitSources R.val}) ≤
      (2^b)^L * (1+b)^L :=
  sum_card_bitEndpoints_le (fun R : FreeBitRectangle ℓ L b => bitSources R.val)
    (card_freeBitSource_incidence_le ℓ)

/-- Total target incidences over all free rectangles. -/
theorem sum_card_freeBitTargets_le (ℓ L b : ℕ) :
    (∑ R : FreeBitRectangle ℓ L b, Fintype.card {v // v ∈ bitTargets R.val}) ≤
      (2^b)^L * (1+b)^L :=
  sum_card_bitEndpoints_le (fun R : FreeBitRectangle ℓ L b => bitTargets R.val)
    (card_freeBitTarget_incidence_le ℓ)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeKernelUniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform recursion and coefficient descent for the prime Fourier kernel

The digit count varies after fixing the label set, the repair pencil, and the
finite free extension. The strict saving counts calls relative to all rows
of this fixed batch. Restricting scalars after the recurrence introduces a
single factor depending on the extension degree.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

universe u

/-- Choose the label parameters, repair coefficients, and basis before `k`.
The only remaining input here is the concrete finite-batch construction.
The coefficient ring need only satisfy the prime cyclotomic relations. -/
theorem primeTransform_bound_of_repairedBatches {ℓ : ℕ} [Fact ℓ.Prime] {θ : ℝ}
    (hθ : 1/2 < θ) (hbuild : PrimeRepairedBatches.{u} ℓ)
    {R : Type u} [CommRing R] [Nontrivial R] {ζ : R} (hp : IsUnit (ℓ : R))
    (hpow : ζ^ℓ = 1) (hsum : ∑ i ∈ Finset.range ℓ, ζ^i = 0) :
    ∃ B > (0 : ℝ), ∀ k : ℕ,
      (complexity (primeTransform ℓ k ζ) : ℝ) ≤ B * (ℓ : ℝ)^k * (1 + (k : ℝ))^θ := by
  have hℓ := (Fact.out : ℓ.Prime).two_le
  obtain ⟨L,b,m,_,_,hm,hcong,hsave⟩ := exists_primeKernelCallBudget_lt hℓ hθ
  let E := PrimeRepairExtension ζ ℓ m
  let a := primeRepairExtensionExponent ℓ m
  let := primeCyclotomicExtension_nontrivial ζ (p := ℓ) a
  have hE : IsUnit (ℓ : E) := by simpa using hp.map (algebraMap R E)
  let := hE.invertible
  let S := PrimeRectangleSystem.specialize E ℓ L b hE
  obtain ⟨env⟩ := exists_primeRepairEnvironment_of_sum hp hpow hsum m
  let := env.orthogonal
  let N := primePredictorRows ℓ m (countPencilOrder ℓ m)
  let W := (2^b)^L * N
  let A := 2*(m+S.D-1)
  let σ := primeKernelCallBudget ℓ L b m S.D N
  obtain ⟨C, hbatch⟩ := hbuild E L b m S _ env.root env.pencil env.nodes env.separated hm hcong
  have hclock : 0 < countPencilOrder ℓ m := by
    exact lt_of_lt_of_le (by decide : 0 < 2)
      ((le_max_left ..).trans (countPencilOrder_bounds hℓ m).1)
  have hN : 0 < N := by dsimp [N,primePredictorRows] <;> positivity
  have hW : 0 < W := by dsimp [W] <;> positivity
  have hA : 0 < A := by dsimp [A]; omega
  have hs : (σ : ℝ) / W < (A : ℝ)^θ := by
    simpa only [Nat.one_mul, Nat.mul_comm N, σ, A, W] using
      hsave S.D S.dimension_pos S.dimension_le N 1 hN Nat.zero_lt_one
  have hd : 0 < ℓ^a := pow_pos (Fact.out : ℓ.Prime).pos _
  let basis := primeCyclotomicBasis ζ (p := ℓ) a
  obtain ⟨B, hB, h⟩ := uniform_primeTransform_bound_of_extension_batch (d := ℓ^a) (C := C)
    (Fact.out : ℓ.Prime).one_lt hA hW (by linarith : 0 ≤ θ) hs
  exact ⟨B, hB, h R E (Fin (ℓ^a)) basis ⟨0, hd⟩ (by simp) ζ hbatch⟩

/-- Solve the recursion once over the integral cyclotomic ring. The same
constant then controls every image of its coefficient circuits, at every
digit length and in arbitrary characteristic. -/
theorem uniformPrimeKernelBound_of_repairedBatches {ℓ : ℕ} [Fact ℓ.Prime] {θ : ℝ}
    (hθ : 1/2 < θ) (hbuild : PrimeRepairedBatches.{0} ℓ) :
    UniformPrimeKernelBound.{u} ℓ θ := by
  obtain ⟨B, hB, h⟩ := primeTransform_bound_of_repairedBatches hθ hbuild
    (primeCoefficientRing_radix_unit ℓ) (primeCoefficientRoot_pow ℓ) (primeCoefficientRoot_sum ℓ)
  refine ⟨B, hB, fun R _ hℓ ζ hsum k => ?_⟩
  have hspec := complexity_primeTransform_map_le (primeCoefficientHom ζ hℓ hsum) ℓ k
    (primeCoefficientRoot ℓ)
  rw [primeCoefficientHom_root] at hspec
  exact (Nat.cast_le.mpr hspec).trans (h k)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleBudget
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.vector_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recursive calls in one routed clock stage -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Classical

/-- Every charged rectangle contributes once per digit and power. The two
endpoint incidence sums are each bounded by the number of labels times the
maximum number of cut patterns at a label. -/
theorem primePencilCalls_bound (ℓ L v m D R : ℕ) [Fact ℓ.Prime] :
    Fintype.card (ZMod ℓ)ˣ * (Fintype.card (ChargedRectangle L v (L / ℓ)) * m * R * (2 * D) +
       R * (∑ r : FreeBitRectangle ℓ L v, (Fintype.card (bitTargets r.val) +
         Fintype.card (bitSources r.val))) * (2 * D)) ≤ primePencilCalls ℓ L v m D R := by
  have hunit : Fintype.card (ZMod ℓ)ˣ ≤ ℓ := by
    simpa using (Fintype.card_le_of_injective Units.val (Units.val_injective (α := ZMod ℓ)))
  have hfree :
      (∑ r : FreeBitRectangle ℓ L v, (Fintype.card (bitTargets r.val) + Fintype.card (bitSources r.val)))
        ≤ (2^v)^L * (1+v)^L + (2^v)^L * (1+v)^L := by
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (sum_card_freeBitTargets_le ℓ L v) (sum_card_freeBitSources_le ℓ L v)
  calc
    _ ≤ ℓ * ((2^L * (2^v)^(L/ℓ)) * m * R * (2*D) +
      R * ((2^v)^L * (1+v)^L + (2^v)^L * (1+v)^L) * (2*D)) := by
      gcongr
      exact card_chargedRectangle_le L v (L/ℓ)
    _ = _ := by unfold primePencilCalls; ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonCostPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing the charged common kernel into ordinary Fourier digits

An invertible scalar on the query changes the two chirp phases and permutes
the output digits. All `2 * D` active axes can use the same positive-sign
Fourier transform.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

private theorem commonDigit_val {ℓ : ℕ} [NeZero ℓ] (x : ZMod ℓ) :
    ((ZMod.finEquiv ℓ).symm x).val = x.val := by
  cases ℓ with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ ℓ => rfl

variable {ℓ f D : ℕ} [NeZero ℓ] {K : Type*} [CommRing K] {ζ : K}

/-- The packed transform is the product of the Fourier phases on both tuples. -/
theorem primeTransform_commonPack (hζ : IsPrimitiveRoot ζ ℓ) (o i : PrimeCommonPair ℓ f D) :
    primeTransform ℓ ((2*D)*f) ζ (primeCommonPack o) (primeCommonPack i) =
      digitPhase hζ (∑ c, ((∑ d, o.1 c d * i.1 c d) + ∑ d, o.2 c d * i.2 c d)) := by
  let e := commonPosition D f
  have hsum : (∑ p : Fin f × (Fin D ⊕ Fin D), commonDigits o p * commonDigits i p) =
      ∑ c, ((∑ d, o.1 c d * i.1 c d) + ∑ d, o.2 c d * i.2 c d) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => Fintype.sum_sum_type _
  rw [← hsum, digitPhase_sum, primeTransform_apply, ← e.prod_comp]
  apply Finset.prod_congr rfl
  intro p _
  change ζ ^ (((ZMod.finEquiv ℓ).symm (commonDigits o (e.symm (e p)))).val *
      ((ZMod.finEquiv ℓ).symm (commonDigits i (e.symm (e p)))).val) = _
  simp only [Equiv.symm_apply_apply, commonDigit_val, digitPhase_apply, ZMod.val_mul,
    hζ.eq_orderOf, pow_mod_orderOf]

/-- A quadratic difference kernel is a scaled, chirped and permuted Fourier matrix. -/
theorem primeCommonChirp_factor (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (o i : PrimeCommonPair ℓ f D) :
    digitPhase hζ (↑(a⁻¹) * ∑ c, ∑ d, (i.1 c d - o.1 c d) * (o.2 c d - i.2 c d)) =
      primeCommonChirp hζ a o * (primeCommonChirp hζ a i *
        primeTransform ℓ ((2*D)*f) ζ (primeCommonPack (primeCommonSwapScale a⁻¹ o))
          (primeCommonPack i)) := by
  rw [primeTransform_commonPack hζ]
  unfold primeCommonChirp
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, primeCommonSwapScale, Equiv.coe_fn_mk]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordinary prime query in common coordinates

Each column carries a pair of vectors in the common space. All coordinates
outside the selected query travel unchanged. Paired changes of basis leave
this kernel invariant, even if the two changes of basis are different.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {K : Type*} [CommRing K] {ℓ : ℕ} [NeZero ℓ] [Invertible (ℓ : K)] {ζ : K}
variable {C V W T : Type*} [Fintype C]
variable [AddCommGroup V] [Module (ZMod ℓ) V] [AddCommGroup W] [Module (ZMod ℓ) W]

/-- An identification by paired bases sends the ordinary kernel to the kernel
of the induced pairing. In particular the same common matrix can be used for
every label, with different coordinate permutations. -/
theorem primeCommonKernel_chart (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ) (D : ℕ)
    (A : V →ₗ[ZMod ℓ] V →ₗ[ZMod ℓ] ZMod ℓ) (B : W →ₗ[ZMod ℓ] W →ₗ[ZMod ℓ] ZMod ℓ)
    (p q : V ≃ₗ[ZMod ℓ] W) (hpq : ∀ x y, B (p x) (q y) = A x y) :
    (primeCommonKernel (C := C) (T := T) hζ B a D).submatrix (primeCommonChart p q)
      (primeCommonChart p q) = primeCommonKernel hζ A a D := by
  classical
  ext o i
  change (if i.2 = o.2 then _ * digitPhase hζ (_ * ∑ c,
    B (p (i.1.1 c) - p (o.1.1 c)) (q (o.1.2 c) - q (i.1.2 c))) else _) = _
  simp only [← map_sub, hpq, primeCommonKernel]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeTemplatePass
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preserved registers for a complete prime Fourier template -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [CommSemiring K] {ℓ f F c s : ℕ} {ζ : K}
variable {I O : Type} {M : Matrix O I K}

/-- Keep an auxiliary register bank intact throughout a complete template. The auxiliary
wires are available at every oracle call, at the same gate and call budgets. -/
theorem PrimeTemplateProgram.fromBlocks_one [finI : Fintype I] (p : PrimeTemplateProgram ℓ f F ζ M c s)
    (T : Type) [Fintype T] [DecidableEq T] :
    PrimeTemplateProgram ℓ f F ζ (Matrix.fromBlocks M 0 0 (1 : Matrix T T K)) c s := by
  classical
  revert finI
  induction p with
  | localCircuit hp =>
    intro _
    have hpass : RealizableAtMost (1 : Matrix T T K) 0 := by
      refine ⟨0, le_rfl, ⟨.nil, fun i => .scaled 1 (.inl i)⟩, ?_⟩
      ext i j
      simp [Circuit.matrix, Circuit.eval, Readout.eval, Matrix.one_apply, Pi.single_apply]
    exact .localCircuit (by simpa using hp.fromBlocks hpass)
  | axis S =>
    intro _
    let e := (Equiv.sumAssoc ((Fin f → Fin ℓ) × Fin F) S T).symm
    have h := (PrimeTemplateProgram.axis (ℓ := ℓ) (f := f) (F := F) (ζ := ζ) (S ⊕ T)).reindex e e
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    ext o i
    rcases o with (a | b) | c <;> rcases i with (j | k) | l <;>
      simp [e, Matrix.reindex_apply, Matrix.fromBlocks, Matrix.one_apply]
  | serial hM hN ihM ihN =>
    intro _
    simpa [Matrix.fromBlocks_multiply] using (ihM.serial ihN)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonCost
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cost of the charged common kernel

In coordinates for the pairing, the quadratic kernel is a transform on the
two sets of `D` common axes, with input and output chirps. It acts independently
on the fibers indexed by the spectator coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {ℓ f F D : ℕ} [NeZero ℓ] {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}
variable {T : Type} [Fintype T]

/-- In dual coordinates the charged common kernel needs two calls per common
dimension. The normalization and chirps are diagonal matrix factors. -/
theorem primeTemplate_commonKernel_dot (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (hF : 0 < 2 * D → ℓ ^ ((2 * D - 1) * f) * Fintype.card T = F) :
    PrimeTemplateProgram ℓ f F ζ
      (primeCommonKernel (C := Fin f) (T := T) (V := Fin D → ZMod ℓ) hζ
        (dotProductBilin (ZMod ℓ) (ZMod ℓ)) a D) 0 (2 * D) := by
  classical
  let pi := (primeCommonPack (ℓ := ℓ) (f := f) (D := D)).prodCongr (Equiv.refl T)
  let po := ((primeCommonSwapScale (f := f) (D := D) a⁻¹).trans primeCommonPack).prodCongr
    (Equiv.refl T)
  let norm := (⅟(ℓ : K)) ^ (f * D)
  let w (x : PrimeCommonPair ℓ f D × T) := primeCommonChirp hζ a x.1
  have hp := ((primeTemplate_partialTransform ζ (2*D) T hF).reindex po.symm pi.symm).diagonal
    (fun x => norm * w x) w
  convert hp using 1
  all_goals try with_reducible_and_instances rfl
  ext ⟨o,u⟩ ⟨i,v⟩
  change (if v = u then _ * digitPhase hζ _ else 0) = (norm * w (o,u)) *
    (w (i,v) * (if u = v then primeTransform ℓ ((2*D)*f) ζ
      (primeCommonPack (primeCommonSwapScale a⁻¹ o)) (primeCommonPack i) else 0))
  by_cases huv : u = v
  · simp only [huv, ite_true, if_true, Fintype.card_fin]
    change norm * digitPhase hζ (↑(a⁻¹) * ∑ c, ∑ d,
      (i.1 c d - o.1 c d) * (o.2 c d - i.2 c d)) = _
    rw [primeCommonChirp_factor hζ a o i]
    simp only [w, mul_assoc]
  · simp [huv, Ne.symm huv]

/-- Arbitrary paired coordinate charts identifying the source pairing with a
dot product give the same template on the original register type. -/
theorem primeTemplate_commonKernel {V : Type} [AddCommGroup V] [Module (ZMod ℓ) V]
    (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (B : V →ₗ[ZMod ℓ] V →ₗ[ZMod ℓ] ZMod ℓ)
    (p q : V ≃ₗ[ZMod ℓ] (Fin D → ZMod ℓ)) (hpq : ∀ x y, p x ⬝ᵥ q y = B x y)
    (hF : 0 < 2 * D → ℓ ^ ((2 * D - 1) * f) * Fintype.card T = F) :
    PrimeTemplateProgram ℓ f F ζ
      (primeCommonKernel (C := Fin f) (T := T) hζ B a D) 0 (2 * D) := by
  classical
  let e := primeCommonChart (C := Fin f) (T := T) p q
  have h := (primeTemplate_commonKernel_dot hζ a hF).reindex e.symm e.symm
  exact primeCommonKernel_chart (C := Fin f) (T := T) hζ a D B (dotProductBilin (ZMod ℓ) (ZMod ℓ)) p q hpq ▸ h

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonCostRouting
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Free coordinate permutations around a shared query

Every endpoint may use its own chart into the same common coordinates.
The two independent charts place the appropriate entries of a single common
matrix in the block for an ordered source and target pair.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {K : Type*} [CommSemiring K] {X Y : Type}

open scoped Classical in
private theorem primeCommonReadout {I O : Type} (g : O → I) :
    RealizableAtMost (Matrix.of fun o i => if g o = i then (1 : K) else 0) 0 := by
  classical
  refine ⟨0, le_rfl, ⟨.nil, fun o => .scaled 1 (.inl (g o))⟩, ?_⟩
  ext o i
  simp [Circuit.matrix, Circuit.eval, Readout.eval, Pi.single_apply]

/-- The gather is a zero-gate input permutation. -/
theorem primeCommonGather_free (e : X ≃ Y) : RealizableAtMost (primeCommonGather (K := K) e) 0 := by
  classical
  convert primeCommonReadout (K := K) e.symm using 1
  all_goals try with_reducible_and_instances rfl
  ext o i
  simp [primeCommonGather, Matrix.one_apply, e.symm_apply_eq]

/-- The scatter is a zero-gate output permutation. -/
theorem primeCommonScatter_free (e : X ≃ Y) : RealizableAtMost (primeCommonScatter (K := K) e) 0 := by
  classical
  convert primeCommonReadout (K := K) e using 1
  all_goals try with_reducible_and_instances rfl
  ext o i
  simp [primeCommonScatter, Matrix.one_apply]

/-- The block for two endpoints is the common matrix in the target and source charts. -/
theorem primeCommonChart_routed_factor [Fintype Y] (M : Matrix Y Y K) (outChart inChart : X ≃ Y) :
    (primeCommonScatter (K := K) outChart * M : Matrix X Y K) * primeCommonGather (K := K) inChart =
      M.submatrix outChart inChart := by
  classical
  rw [primeCommonGather, primeCommonScatter, Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
  rfl

/-- Identifying the common register set with the physical register set by any
fixed bijection gives square gathers and scatters. -/
theorem primeCommonChart_square_factor [Fintype X] (M : Matrix Y Y K) (refChart outChart inChart : X ≃ Y) :
    (primeCommonScatter (K := K) (outChart.trans refChart.symm) * M.submatrix refChart refChart :
      Matrix X X K) *
      primeCommonGather (K := K) (inChart.trans refChart.symm) = M.submatrix outChart inChart := by
  rw [primeCommonChart_routed_factor]
  ext o i
  simp [Matrix.submatrix_apply]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonSplit
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier inversion of an individual query power

The distinguished slot selected by the query and all its auxiliary slots
carry a quadratic phase. In the remaining slots, character orthogonality
gives the identity kernel.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

variable {C J U : Type*}

open scoped Classical

variable {ℓ : ℕ} [NeZero ℓ] {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}

/-- Two unconstrained frequency digits produce the identity on their positions. -/
private theorem spectator_kernel (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (x y s t : ZMod ℓ) :
    (⅟ (ℓ : K)) ^ 2 * (∑ X : ZMod ℓ, ∑ Z : ZMod ℓ,
      digitPhase hζ ((x - s) * X + (y - t) * Z)) =
      if x = s ∧ y = t then 1 else 0 := by
  simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [mul_comm (x - s), mul_comm (y - t), digitPhase_orthogonality]
  by_cases hx : x = s <;> by_cases hy : y = t <;> simp [hx, hy, sub_eq_zero]
  rw [sq, mul_assoc, invOf_mul_cancel_left, invOf_mul_self]

private theorem active_kernel (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (a : (ZMod ℓ)ˣ)
    (x y s t : ZMod ℓ) :
    (⅟ (ℓ : K)) ^ 2 * (∑ X : ZMod ℓ, ∑ Z : ZMod ℓ,
      digitPhase hζ ((x - s) * X + (y - t) * Z + (a : ZMod ℓ) * X * Z)) =
        ⅟ (ℓ : K) * digitPhase hζ ((x - s) * ((a⁻¹ : (ZMod ℓ)ˣ) * (t - y))) := by
  rw [sum_quadratic_query_phase, mul_comm (digitPhase hζ _), sq, mul_assoc, invOf_mul_cancel_left]

/-- Fourier inversion of a phase diagonal in the pairs of coordinates
factors into the product of the individual normalized two-digit sums. -/
private theorem diagonal_kernel_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hζ : IsPrimitiveRoot ζ ℓ) (x y s t b : ι → ZMod ℓ) :
    (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
      (∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ,
        digitPhase hζ (∑ i, ((x i - s i) * X i + (y i - t i) * Z i)) *
        digitPhase hζ (∑ i, b i * X i * Z i)) =
      ∏ i, ((⅟ (ℓ : K)) ^ 2 * ∑ X : ZMod ℓ, ∑ Z : ZMod ℓ,
        digitPhase hζ ((x i - s i) * X + (y i - t i) * Z + b i * X * Z)) := by
  let f (i : ι) (X Z : ZMod ℓ) :=
    digitPhase hζ ((x i - s i) * X + (y i - t i) * Z + b i * X * Z)
  simp_rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib, digitPhase_sum]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, pow_mul]
  congr 1
  change (∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ, ∏ i, f i (X i) (Z i)) =
    ∏ i, ∑ X : ZMod ℓ, ∑ Z : ZMod ℓ, f i X Z
  rw [Fintype.prod_sum (fun i X => ∑ Z : ZMod ℓ, f i X Z)]
  exact Finset.sum_congr rfl fun X _ => (Fintype.prod_sum (fun i Z => f i (X i) Z)).symm

variable [Fintype C] [Fintype J] [Fintype U]

/-- The inverse Fourier kernel of a nonzero query power is a chirp on the
active slots times the identity kernel on the spectator slots. -/
theorem primeCommonSplit_kernel (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (j : J) (a : (ZMod ℓ)ˣ)
    (x y s t : C × (J ⊕ U) → ZMod ℓ) :
    (⅟ (ℓ : K)) ^ (2 * Fintype.card (C × (J ⊕ U))) *
      (∑ X : C × (J ⊕ U) → ZMod ℓ, ∑ Z : C × (J ⊕ U) → ZMod ℓ,
        digitPhase hζ (∑ i, ((x i - s i) * X i + (y i - t i) * Z i)) *
        digitPhase hζ ((a : ZMod ℓ) * primeQueryExponent (Function.curry X) (Function.curry Z) j)) =
      (⅟ (ℓ : K)) ^ Fintype.card (C × (Unit ⊕ U)) *
        digitPhase hζ (∑ i : C × (Unit ⊕ U),
          (x (primeQueryActiveSlot j i) - s (primeQueryActiveSlot j i)) * (↑a⁻¹ : ZMod ℓ) *
            (t (primeQueryActiveSlot j i) - y (primeQueryActiveSlot j i))) *
        (if x ∘ primeQuerySpectatorSlot j = s ∘ primeQuerySpectatorSlot j ∧
          y ∘ primeQuerySpectatorSlot j = t ∘ primeQuerySpectatorSlot j then 1 else 0) := by
  let b : C × (J ⊕ U) → ZMod ℓ :=
    fun i => Sum.elim (fun k => if k = j then (a : ZMod ℓ) else 0) (fun _ => a) i.2
  have hq (X Z : C × (J ⊕ U) → ZMod ℓ) :
      (a : ZMod ℓ) * primeQueryExponent (Function.curry X) (Function.curry Z) j =
        ∑ i, b i * X i * Z i := by
    simp [b, primeQueryExponent, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Finset.mul_sum, mul_add, ite_mul, mul_assoc]
  let g (i : C × (J ⊕ U)) := (⅟ (ℓ : K)) ^ 2 *
    ∑ X : ZMod ℓ, ∑ Z : ZMod ℓ,
      digitPhase hζ ((x i - s i) * X + (y i - t i) * Z + b i * X * Z)
  simp_rw [hq]
  rw [diagonal_kernel_product hζ x y s t b]
  change (∏ i, g i) = _
  rw [← (primeQuerySlotEquiv j).prod_comp g, Fintype.prod_sum_type]
  have hactive (i : C × (Unit ⊕ U)) :
      b (primeQueryActiveSlot j i) = a := by
    rcases i with ⟨c, u | u⟩ <;> simp [primeQueryActiveSlot, b]
  have hother (i : C × {k : J // k ≠ j}) :
      b (primeQuerySpectatorSlot (U := U) j i) = 0 := by
    simp [primeQuerySpectatorSlot, b, i.2.property]
  change (∏ i, g (primeQueryActiveSlot j i)) * (∏ i, g (primeQuerySpectatorSlot j i)) = _
  simp only [g, hactive, hother, zero_mul, add_zero, active_kernel, spectator_kernel]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← digitPhase_sum, Fintype.prod_boole]
  simp only [Function.comp_def, funext_iff, forall_and, mul_assoc]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonCoordinates
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Label charts and query coordinates

The same pair of charts is used for a label at every distinguished slot.
The active and spectator slots are separated by permutations; no arithmetic
over the coefficient ring is required.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {ℓ : ℕ} {C J U E : Type*} [AddCommGroup E] [Module (ZMod ℓ) E]

/-- Paired auxiliary bases and the norm-one distinguished direction preserve
the digit dot product under the two label identifications. -/
theorem primeCommonLabelMap_pair [Fintype U]
    (B : E →ₗ[ZMod ℓ] E →ₗ[ZMod ℓ] ZMod ℓ)
    (p q : E ≃ₗ[ZMod ℓ] ZMod ℓ × (U → ZMod ℓ))
    (hpq : ∀ x y, B x y = (p x).1 * (q y).1 + ∑ u, (p x).2 u * (q y).2 u)
    (x y : Unit ⊕ U → ZMod ℓ) :
    B (primeCommonLabelMap p x) (primeCommonLabelMap q y) = dotProduct x y := by
  rw [hpq]
  simp only [primeCommonLabelMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change x (.inl ()) * y (.inl ()) + ∑ u, x (.inr u) * y (.inr u) = ∑ i, x i * y i
  simp [Fintype.sum_sum_type]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeAuxiliarySlice
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates for a subspace in the auxiliary slice of an axis chart

If a subspace lies in the zero axis slice, projection onto the auxiliary
factor embeds it there. A complement in that factor gives coordinates that
keep both the axis value and the original subspace representatives.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {K E A : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup A] [Module K A]

namespace AuxiliarySlice

variable {e : E ≃ₗ[K] K × A} {H : Submodule K E} (S : AuxiliarySlice e H)

theorem chart_apply (u : H) (k : K) (c : S.C) :
    S.chart (u, (k, c)) = e.symm (k, S.split (u, c)) := rfl

@[simp] theorem chart_zero (u : H) : S.chart (u, 0) = u := by
  rw [show (0 : K × S.C) = (0, 0) from rfl, S.chart_apply, S.split_zero]
  apply e.symm_apply_eq.mpr
  exact Prod.ext (S.axis_zero u).symm rfl

end AuxiliarySlice
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointDual
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.instNontrivialPrimeCoefficientRingOfFactPrime
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Paired coordinates adapted to a subspace

Split the primal space along a complement to the chosen subspace. In the dual
coordinates the annihilator is the second coordinate block, and the perfect
pairing becomes the sum of the two coordinate dot products.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module

/-- Coordinate charts for both endpoints of a nondegenerate symmetric pairing. -/
theorem exists_primeEndpointDualCharts {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (B : LinearMap.BilinForm K E)
    (hB : B.Nondegenerate) (hSym : B.IsSymm) (H : Submodule K E) :
    ∃ (c : ℕ) (e e' : E ≃ₗ[K] (Fin (finrank K H) → K) × (Fin c → K)),
      finrank K H + c = finrank K E ∧
      (∀ x, x ∈ H ↔ (e x).2 = 0) ∧
      (∀ s, (∀ x ∈ H, B x s = 0) ↔ (e' s).1 = 0) ∧
      ∀ x s, B x s = (∑ i, (e x).1 i * (e' s).1 i) +
        ∑ j, (e x).2 j * (e' s).2 j := by
  classical
  obtain ⟨C, hc⟩ := H.exists_isCompl
  let v := H.prodEquivOfIsCompl C hc
  let bH := Module.finBasis K H
  let bC := Module.finBasis K C
  let b := (bH.prod bC).map v
  let e := v.symm.trans (bH.equivFun.prodCongr bC.equivFun)
  let e' := ((B.toDual hB).trans b.dualBasis.equivFun).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K)
  have hm (x : E) : x ∈ H ↔ (e x).2 = 0 := by
    change x ∈ H ↔ bC.equivFun (v.symm x).2 = 0
    rw [map_eq_zero_iff _ bC.equivFun.injective]
    exact (H.prodEquivOfIsCompl_symm_apply_snd_eq_zero C hc).symm
  have hp (x s : E) : B x s = (∑ i, (e x).1 i * (e' s).1 i) +
      ∑ j, (e x).2 j * (e' s).2 j := by
    have hv := congrArg (B s) (b.sum_repr x)
    rw [map_sum, Fintype.sum_sum_type] at hv
    simp only [map_smul, smul_eq_mul] at hv
    rw [hSym.eq]
    convert hv.symm using 1
    all_goals try with_reducible_and_instances rfl
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
    · change b.repr x (Sum.inl i) * b.dualBasis.equivFun (B.toDual hB s) (Sum.inl i) = _
      rw [b.dualBasis_equivFun]
      rfl
    · change b.repr x (Sum.inr i) * b.dualBasis.equivFun (B.toDual hB s) (Sum.inr i) = _
      rw [b.dualBasis_equivFun]
      rfl
  refine ⟨finrank K C, e, e', Submodule.finrank_add_eq_of_isCompl hc, hm, ?_, hp⟩
  intro s
  constructor
  · intro hs
    funext i
    let x := e.symm (Pi.single i 1, 0)
    have hx : e x = (Pi.single i 1, 0) := e.apply_symm_apply _
    have h := hs x ((hm x).mpr (by rw [hx]))
    rw [hp, hx] at h
    simpa [Pi.single_apply, ite_mul] using h
  · intro hs x hx
    rw [hp, hs, (hm x).mp hx]
    simp

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleTransfer
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-coordinate transfers between ordinary query arrays -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
namespace BitRoutingGeometry

variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)

theorem dim_pos : 0 < G.D := by
  by_contra! h
  have : IsEmpty (Fin G.D) := isEmpty_iff.mpr fun i => by have := i.isLt; omega
  let v : BitLabel L b := fun _ _ => false
  have hv := G.vector_self v
  have he : G.vector v = 0 := Subsingleton.elim _ _
  simp [he] at hv

end BitRoutingGeometry

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeTemplateProgram_PrimeRoutedProgram
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Free routing and parallel composition of prime-kernel programs -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace PrimeTemplateProgram

variable {K : Type*} [CommSemiring K] {ℓ f F : ℕ} {ζ : K}
variable {I O J P : Type} {c d s t : ℕ}

private theorem wireCircuit (g : O → I) [DecidableEq I] :
    RealizableAtMost ((1 : Matrix I I K).submatrix g id) 0 := by
  refine ⟨0, le_rfl, ⟨.nil, fun o => .scaled 1 (.inl (g o))⟩, ?_⟩
  ext o i
  simp [Circuit.matrix, Circuit.eval, Readout.eval, Matrix.one_apply, Pi.single_apply]

/-- Choose a source register for every output, with free fan-out. -/
theorem route (g : O → I) [DecidableEq I] :
    PrimeTemplateProgram ℓ f F ζ ((1 : Matrix I I K).submatrix g id) 0 0 :=
  .localCircuit (wireCircuit g)

/-- Independent programs run on disjoint banks with additive local work and axis calls. -/
theorem fromBlocks [Fintype I] [Fintype J] [Fintype O] [Fintype P]
    {A : Matrix O I K} {B : Matrix P J K}
    (p : PrimeTemplateProgram ℓ f F ζ A c s) (q : PrimeTemplateProgram ℓ f F ζ B d t) :
    PrimeTemplateProgram ℓ f F ζ (Matrix.fromBlocks A 0 0 B) (c + d) (s + t) := by
  classical
  have h₁ := p.fromBlocks_one P
  have h₂ := (q.fromBlocks_one I).reindex (Equiv.sumComm P I) (Equiv.sumComm J I)
  simpa [Matrix.reindex_apply, Matrix.fromBlocks_multiply] using h₁.serial h₂

private theorem mergeCircuit (O : Type) [Fintype O] [DecidableEq O] :
    RealizableAtMost (Matrix.fromCols (1 : Matrix O O K) (1 : Matrix O O K)) (Fintype.card O) := by
  let read (g : O → O ⊕ O) : Circuit K (O ⊕ O) O 0 := ⟨.nil, fun i => .scaled 1 (.inl (g i))⟩
  obtain ⟨u, hu, q, hq⟩ := circuit_sumPair (O ⊕ O) O (1 : K) 1 (read .inl) (read .inr)
  refine ⟨u, by simpa using hu, q, ?_⟩
  ext o (i | i) <;> unfold Circuit.matrix <;> rw [hq] <;> simp [read, Circuit.eval, Readout.eval,
    Matrix.one_apply, Pi.single_apply]

/-- Run two programs on shared inputs and add their output vectors. -/
theorem add [Fintype I] [Fintype O] {A B : Matrix O I K}
    (p : PrimeTemplateProgram ℓ f F ζ A c s) (q : PrimeTemplateProgram ℓ f F ζ B d t) :
    PrimeTemplateProgram ℓ f F ζ (A + B) (c + d + Fintype.card O) (s + t) := by
  classical
  have dup : PrimeTemplateProgram ℓ f F ζ (Matrix.fromRows (1 : Matrix I I K) (1 : Matrix I I K)) 0 0 := by
    convert route (ℓ := ℓ) (f := f) (F := F) (ζ := ζ) (Sum.elim id id : I ⊕ I → I) using 1
    all_goals try with_reducible_and_instances rfl
    ext (a | a) b <;> rfl
  have h := (localCircuit (ℓ := ℓ) (f := f) (F := F) (ζ := ζ) (mergeCircuit O)).serial
    ((p.fromBlocks q).serial dup)
  simpa [Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows, Nat.add_comm] using h

end PrimeTemplateProgram

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeTemplateProgram_PrimeRoutedBlocks
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Independent prime-kernel programs on a finite family of rectangular blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace PrimeTemplateProgram

variable {K : Type*} [CommSemiring K] {ℓ f F : ℕ} {ζ : K}

/-- Realize all the blocks independently. Rectangular blocks may have
different programs, and both budgets add exactly across the block family. -/
theorem blockDiagonal {L I O : Type} [Fintype L] [DecidableEq L] [Fintype I] [Fintype O]
    {A : L → Matrix O I K} {c s : L → ℕ}
    (p : ∀ l, PrimeTemplateProgram ℓ f F ζ (A l) (c l) (s l)) :
    PrimeTemplateProgram ℓ f F ζ (Matrix.blockDiagonal A) (∑ l, c l) (∑ l, s l) := by
  classical
  let P (B : Type) [Fintype B] := ∀ [DecidableEq B] (A : B → Matrix O I K) (c s : B → ℕ),
    (∀ b, PrimeTemplateProgram ℓ f F ζ (A b) (c b) (s b)) →
      PrimeTemplateProgram ℓ f F ζ (Matrix.blockDiagonal A) (∑ b, c b) (∑ b, s b)
  have h : P L := by
    apply Fintype.induction_empty_option (P := P)
    · intro B D inst e ih
      let _ : Fintype B := Fintype.ofEquiv D e.symm
      intro _ A c s p
      have h₁ := ih (A ∘ e) (c ∘ e) (s ∘ e) (fun b => p (e b))
      have h₂ := h₁.reindex (Equiv.prodCongr (Equiv.refl O) e) (Equiv.prodCongr (Equiv.refl I) e)
      convert h₂ using 1
      · ext ⟨o,d₁⟩ ⟨i,d₂⟩
        simp [Matrix.reindex_apply, Matrix.blockDiagonal_apply]
      · exact (e.sum_comp c).symm
      · exact (e.sum_comp s).symm
    · intro _ A c s _
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact localCircuit ⟨0, le_rfl, ⟨.nil, fun _ => .zero⟩, by ext ⟨_, b⟩; exact b.elim⟩
    · intro B inst ih _ A c s p
      have h₁ := ih (A ∘ some) (c ∘ some) (s ∘ some) (fun b => p (some b))
      have h₂ := ((p none).fromBlocks h₁).reindex (splitLast B O).symm (splitLast B I).symm
      convert h₂ using 1
      · ext ⟨o, _ | b₁⟩ ⟨i, _ | b₂⟩ <;>
          simp [Matrix.reindex_apply, Matrix.blockDiagonal_apply, splitLast]
      · exact Fintype.sum_option c
      · exact Fintype.sum_option s
  exact h A c s p

end PrimeTemplateProgram

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedCharged
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gathering and scattering one charged rectangle

Source rows are first pulled to a common coordinate system, combined there, and
transformed once per work row. Target rows read the common outputs through
their own local coordinate changes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable {K : Type*} [CommSemiring K]

private theorem charged_local_rows {D X Y : Type} [Fintype D] [Fintype X] [DecidableEq D]
    {A : D → Matrix Y X K} {c : ℕ} (h : ∀ d, RealizableAtMost (A d) c) :
    RealizableAtMost (Matrix.of fun (o : D × Y) (i : D × X) => if o.1 = i.1 then A o.1 o.2 i.2 else 0)
      (Fintype.card D * c) := by
  have hb := (RealizableAtMost.blockDiagonal_family h).reindex (Equiv.prodComm Y D) (Equiv.prodComm X D)
  convert hb using 1
  · ext ⟨d, x⟩ ⟨e, y⟩
    by_cases hd : d = e <;> simp [Matrix.reindex_apply, Matrix.blockDiagonal_apply, hd]
  · simp

/-- The circuit around the middle transform uses dense row mixing only on
the fixed row indices. The coordinate dimension enters linearly. -/
theorem chargedRectangle_template_of_packed {ℓ f F : ℕ} {ζ : K} {S T W X Y : Type}
    [Fintype S] [Fintype T] [Fintype W] [Fintype X] [Fintype Y] [DecidableEq W]
    {M : Matrix Y Y K} {c s cPre cPost : ℕ}
    (B : Matrix W W K) (post : T → Matrix X Y K) (pre : S → Matrix Y X K)
    (hpost : ∀ t, RealizableAtMost (post t) cPost)
    (hpre : ∀ l, RealizableAtMost (pre l) cPre)
    (hM : PrimeTemplateProgram ℓ f F ζ (Matrix.blockDiagonal fun _ : W => M) c s) :
    PrimeTemplateProgram ℓ f F ζ (chargedRectangleMatrix B post M pre)
      (Fintype.card W * (Fintype.card S * cPre + Fintype.card T * cPost) +
        Fintype.card Y * (Fintype.card W * (Fintype.card S * Fintype.card W)) + c) s := by
  classical
  let P := Matrix.of fun (o : (S × W) × Y) (i : (S × W) × X) =>
    if o.1 = i.1 then pre o.1.1 o.2 i.2 else 0
  let Q := Matrix.of fun (o : (T × W) × X) (i : (T × W) × Y) =>
    if o.1 = i.1 then post o.1.1 o.2 i.2 else 0
  have hp : RealizableAtMost P (Fintype.card (S × W) * cPre) :=
    charged_local_rows (fun u : S × W => hpre u.1)
  have hq : RealizableAtMost Q (Fintype.card (T × W) * cPost) :=
    charged_local_rows (fun u : T × W => hpost u.1)
  let mix := Matrix.of fun (w : W) (i : S × W) => B w i.2
  let G := Matrix.of fun (o : Y × W) (i : (S × W) × Y) =>
    if o.1 = i.2 then B o.2 i.1.2 else 0
  have hg : RealizableAtMost G (Fintype.card Y * (Fintype.card W * Fintype.card (S × W))) := by
    convert ((realizableAtMost_card_mul_card mix).blockDiagonal Y).reindex
      (Equiv.prodComm W Y) (Equiv.refl _) using 1
    all_goals try with_reducible_and_instances rfl
    ext ⟨x, w⟩ ⟨⟨l, v⟩, y⟩
    simp [G, mix, Matrix.reindex_apply, Matrix.blockDiagonal_apply]
  let D := Matrix.of fun (o : (T × W) × Y) (i : Y × W) =>
    if (o.2, o.1.2) = i then (1 : K) else 0
  have hd : RealizableAtMost D 0 := by
    refine ⟨0, le_rfl, ⟨.nil, fun o => .scaled 1 (.inl (o.2, o.1.2))⟩, ?_⟩
    ext o i
    simp [D, Circuit.matrix, Circuit.eval, Readout.eval, Pi.single_apply]
  have hIn (y : Y) (u : W) (i : S × W) (x : X) :
      (G * P) (y, u) (i, x) = B u i.2 * pre i.1 y x := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, P, G, mul_ite, ite_mul, Finset.sum_ite_irrel]
  have hOut (o : T × W) (y : X) (x : Y) (u : W) :
      (Q * D) (o, y) (x, u) = if o.2 = u then post o.1 y x else 0 := by
    obtain ⟨t,w⟩ := o
    by_cases hw : w = u <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Q, D, Prod.mk.injEq, mul_ite, ite_and, hw]
  have hMid (o : T × W) (y : X) (x : Y) (u : W) :
      (Q * D * Matrix.blockDiagonal (fun _ : W => M)) (o, y) (x, u) =
        if o.2 = u then (post o.1 * M) y x else 0 := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, hOut, Matrix.blockDiagonal_apply, mul_ite,
      ite_mul, Finset.sum_ite_irrel]
  have hFull : Q * D * Matrix.blockDiagonal (fun _ : W => M) * (G * P) =
      chargedRectangleMatrix B post M pre := by
    ext ⟨o, y⟩ ⟨i, x⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hMid, hIn, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, if_true,
      chargedRectangleMatrix, Matrix.of_apply]
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [← hFull]
  convert ((PrimeTemplateProgram.localCircuit (hq.mul hd)).serial hM).serial
      (.localCircuit (hg.mul hp)) using 1 <;> first | (with_reducible_and_instances rfl) | (simp [Fintype.card_prod])
  ring

/-- Each of the work rows uses the same kernel program. Its number of
calls is independent of the numbers of source and target labels. -/
theorem chargedRectangle_template {ℓ f F : ℕ} {ζ : K} {S T W X Y : Type}
    [Fintype S] [Fintype T] [Fintype W] [Fintype X] [Fintype Y]
    {M : Matrix Y Y K} {c s cPre cPost : ℕ}
    (B : Matrix W W K) (post : T → Matrix X Y K) (pre : S → Matrix Y X K)
    (hpost : ∀ t, RealizableAtMost (post t) cPost)
    (hpre : ∀ l, RealizableAtMost (pre l) cPre)
    (hM : PrimeTemplateProgram ℓ f F ζ M c s) :
    PrimeTemplateProgram ℓ f F ζ (chargedRectangleMatrix B post M pre)
      (Fintype.card W * (Fintype.card S * cPre + Fintype.card T * cPost) +
        Fintype.card Y * (Fintype.card W * (Fintype.card S * Fintype.card W)) +
        Fintype.card W * c) (Fintype.card W * s) := by
  classical
  apply chargedRectangle_template_of_packed B post pre hpost hpre
  simpa using PrimeTemplateProgram.blockDiagonal (fun _ : W => hM)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedFree
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sharing endpoint transforms in a free routing rectangle

All source rows are converted once, followed by the local middle operators,
then all target rows are converted once. The local circuit bound is uniform
in the number of coordinates per row.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Matrix
open scoped Classical
noncomputable section

variable {K : Type*} [CommSemiring K]

private theorem singleRowBlock_cost {I O X : Type} [Fintype X] (o : O) (i : I) {M : Matrix X X K}
    {c : ℕ} (h : RealizableAtMost M c) : RealizableAtMost (singleRowBlock o i M) c := by
  obtain ⟨n, hn, p, rfl⟩ := h
  let q := p.rewire (fun x => (1, (i,x))) (fun x => (1,x))
  let r : Circuit K (I × X) (O × X) n :=
    ⟨q.program, fun u => if u.1 = o then q.output u.2 else .zero⟩
  refine ⟨n, hn, r, ?_⟩
  ext ⟨t,x⟩ ⟨s,y⟩
  rw [Circuit.matrix_apply]
  by_cases ht : t = o
  · subst t
    change (if o = o then q.output x else Readout.zero).eval _ = _
    rw [ite_eq_left rfl]
    change q.eval (Pi.single (s,y) 1) x = _
    rw [Circuit.eval_rewire]
    by_cases hs : s = i
    · subst s
      simp [Pi.single_apply, singleRowBlock, Circuit.matrix]
      congr 1
      ext a
      simp [Pi.single_apply]
    · simp [singleRowBlock, hs, Ne.symm hs, Circuit.eval_eq_mulVec, Matrix.mulVec, dotProduct]
  · simp [singleRowBlock, Circuit.matrix, Circuit.eval, r, ht, Readout.eval]

private theorem sum_matrix_cost {I O U : Type} [Fintype O] (M : U → Matrix O I K)
    (t : Finset U) {c : ℕ} (h : ∀ u, RealizableAtMost (M u) c) :
    RealizableAtMost (∑ u ∈ t, M u) (t.card * (c + Fintype.card O)) := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨0, Nat.zero_le _, ⟨.nil, fun _ => .zero⟩, by ext; simp [Circuit.matrix, Circuit.eval, Readout.eval]⟩
  | @insert u t hu ih =>
    obtain ⟨n, hn, p, hp⟩ := h u
    obtain ⟨m, hm, q, hq⟩ := ih
    obtain ⟨l, hl, r, hr⟩ := circuit_sumPair I O (1 : K) 1 p q
    refine ⟨l, ?_, r, ?_⟩
    · rw [card_insert_of_notMem hu, Nat.succ_mul]
      omega
    · rw [sum_insert hu, ← hp, ← hq]
      ext o i
      simpa [Circuit.matrix] using hr (Pi.single i 1) o

/-- All `J` middle terms are local linear circuits between a pair of rows.
Inserting and summing their independent circuits costs linearly in the row size. -/
theorem routedMiddle_cost {I O J X : Type} [Fintype I] [Fintype O] [Fintype J] [Fintype X]
    (M : O → I → J → Matrix X X K) (D : ℕ)
    (h : ∀ o i j, RealizableAtMost (M o i j) (D * Fintype.card X)) :
    RealizableAtMost (of fun (u : O × X) (v : I × X) => ∑ j, M u.1 v.1 j u.2 v.2)
      ((Fintype.card O * Fintype.card I * Fintype.card J * (D + Fintype.card O)) * Fintype.card X) := by
  let U := O × I × J
  let N (k : U) := singleRowBlock k.1 k.2.1 (M k.1 k.2.1 k.2.2)
  have hn := sum_matrix_cost N univ (fun (k : U) => singleRowBlock_cost k.1 k.2.1 (h _ _ _))
  have heq : (∑ k, N k) = of fun (u : O × X) (v : I × X) => ∑ j, M u.1 v.1 j u.2 v.2 := by
    ext ⟨o,x⟩ ⟨i,y⟩
    simp [U, Fintype.sum_prod_type, N, singleRowBlock, Matrix.sum_apply, ite_and]
  rw [heq] at hn
  convert hn using 1
  all_goals try with_reducible_and_instances rfl
  simp [U, Fintype.card_prod]
  ring

private theorem rowBlocks_mul_independentRows {I O X : Type} [Fintype I] [Fintype X]
    (A : O → I → Matrix X X K) (B : I → Matrix X X K) :
    rowBlocks A * independentRows B = rowBlocks (fun o i => A o i * B i) := by
  ext ⟨o,x⟩ ⟨i,y⟩
  simp [rowBlocks, independentRows, Matrix.mul_apply, Fintype.sum_prod_type,
    mul_ite]

private theorem independentRows_mul_rowBlocks {I O X : Type} [Fintype O] [Fintype X]
    (A : O → Matrix X X K) (B : O → I → Matrix X X K) :
    independentRows A * rowBlocks B = rowBlocks (fun o i => A o * B o i) := by
  ext ⟨o,x⟩ ⟨i,y⟩
  simp [rowBlocks, independentRows, Matrix.mul_apply, Fintype.sum_prod_type,
    ite_mul]

private theorem freeRectangleMatrix_factor {S T W J X : Type}
    [Fintype S] [Fintype T] [Fintype W] [Fintype J] [Fintype X]
    (B : J → Matrix W W K) (Eout : T → Matrix X X K) (Mid : J → T → S → Matrix X X K)
    (Ein : S → Matrix X X K) :
    freeRectangleMatrix B Eout Mid Ein =
      independentRows (fun o : T × W => Eout o.1) *
      rowBlocks (fun (o : T × W) (i : S × W) => ∑ j, B j o.2 i.2 • Mid j o.1 i.1) *
      independentRows (fun i : S × W => Ein i.1) := by
  rw [independentRows_mul_rowBlocks, rowBlocks_mul_independentRows]
  ext ⟨⟨t,u⟩,x⟩ ⟨⟨s,v⟩,y⟩
  simp [freeRectangleMatrix, rowBlocks, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]


private theorem independentRows_program {ℓ f F : ℕ} {ζ : K} {A W X : Type}
    [Fintype A] [Fintype W] [Fintype X] (E : A → Matrix X X K) {c s : A → ℕ}
    (p : ∀ a, PrimeTemplateProgram ℓ f F ζ (E a) (c a) (s a)) :
    PrimeTemplateProgram ℓ f F ζ (independentRows (fun i : A × W => E i.1))
      (Fintype.card W * ∑ a, c a) (Fintype.card W * ∑ a, s a) := by
  classical
  have h := ((PrimeTemplateProgram.blockDiagonal (fun i : A × W => p i.1))).reindex
    (Equiv.prodComm X (A × W)) (Equiv.prodComm X (A × W))
  convert h using 1
  · ext ⟨i,x⟩ ⟨j,y⟩
    by_cases hi : i = j <;> simp [independentRows, Matrix.reindex_apply, Matrix.blockDiagonal_apply, hi]
  · simp [Fintype.sum_prod_type, Finset.mul_sum]
  · simp [Fintype.sum_prod_type, Finset.mul_sum]

/-- Compiling a free rectangle charges each endpoint once for each clock row.
The remaining cost is linear in the coordinate count, uniformly over all
coordinate sets and all input, output, and middle matrices. -/
theorem freeRectangleMatrix_program {ℓ f F : ℕ} {ζ : K} {S T W J X : Type}
    [Fintype S] [Fintype T] [Fintype W] [Fintype J] [Fintype X]
    (B : J → Matrix W W K) (Eout : T → Matrix X X K) (Mid : J → T → S → Matrix X X K)
    (Ein : S → Matrix X X K) {co so : T → ℕ} {ci si : S → ℕ} (D : ℕ)
    (po : ∀ t, PrimeTemplateProgram ℓ f F ζ (Eout t) (co t) (so t))
    (pm : ∀ j t s, RealizableAtMost (Mid j t s) (D * Fintype.card X))
    (pi : ∀ s, PrimeTemplateProgram ℓ f F ζ (Ein s) (ci s) (si s)) :
    PrimeTemplateProgram ℓ f F ζ (freeRectangleMatrix B Eout Mid Ein)
      (Fintype.card W * ((∑ t, co t) + ∑ s, ci s) +
        (Fintype.card (T × W) * Fintype.card (S × W) * Fintype.card J *
          (D + Fintype.card (T × W))) * Fintype.card X)
      (Fintype.card W * ((∑ t, so t) + ∑ s, si s)) := by
  have hm := routedMiddle_cost (fun (o : T × W) (i : S × W) j => B j o.2 i.2 • Mid j o.1 i.1)
    D (fun o i j => (pm j o.1 i.1).smul _)
  have h := ((independentRows_program (W := W) Eout po).serial
    (.localCircuit hm)).serial (independentRows_program (W := W) Ein pi)
  rw [freeRectangleMatrix_factor]
  convert h using 1
  · congr 2
    ext ⟨o,x⟩ ⟨i,y⟩
    simp [rowBlocks, Matrix.sum_apply]
  · ring
  · ring

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedPadding
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a rectangle circuit to the complete row bank

Restricting the input wires to a rectangle uses a free readout. A second
readout scales its outputs by the rectangle weight and fills all other
destinations with zero. Both preserve the local and Fourier call counts.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical

variable {K : Type*} [CommSemiring K] {ℓ f F : ℕ} {ζ : K}

private theorem rectangleRegisterVal_injective {L W X : Type} {S : Set L} :
    Function.Injective (@rectangleRegisterVal L W X S) := by
  rintro ⟨⟨⟨v, hv⟩, u⟩, x⟩ ⟨⟨⟨w, hw⟩, t⟩, y⟩ e
  simpa [rectangleRegisterVal] using e

/-- A program for the restricted transfer extends to the full bank with the same costs. -/
theorem PrimeTemplateProgram.rectangle {L W X : Type} [Fintype L] [Fintype W] [Fintype X]
    (S T : Set L) (z : K) (B : Matrix ((L × W) × X) ((L × W) × X) K) {c s : ℕ}
    (p : PrimeTemplateProgram ℓ f F ζ
      (B.submatrix (@rectangleRegisterVal L W X T) (@rectangleRegisterVal L W X S)) c s) :
    PrimeTemplateProgram ℓ f F ζ (routedRectangleMatrix S T z B) c s := by
  classical
  let pick : Matrix (RectangleRegister S W X) ((L × W) × X) K :=
    fun o i => if i = rectangleRegisterVal o then 1 else 0
  let write : Matrix ((L × W) × X) (RectangleRegister T W X) K :=
    fun o i => if rectangleRegisterVal i = o then z else 0
  have hPick : RealizableAtMost pick 0 := by
    refine ⟨0, le_rfl, ⟨.nil, fun k => .scaled 1 (.inl (rectangleRegisterVal k))⟩, ?_⟩
    ext o i
    simp [pick, Circuit.matrix, Circuit.eval, Readout.eval, Pi.single_apply, eq_comm]
  have hWrite : RealizableAtMost write 0 := by
    refine ⟨0, le_rfl, ⟨.nil, fun k => if h : k.1.1 ∈ T then
      .scaled z (.inl ((⟨k.1.1, h⟩, k.1.2), k.2)) else .zero⟩, ?_⟩
    ext ⟨⟨w,u⟩,y⟩ ⟨⟨⟨v,hv⟩,t⟩,x⟩
    by_cases hw : w ∈ T
    · simp [write, Circuit.matrix, Circuit.eval, Readout.eval, Pi.single_apply, hw,
        rectangleRegisterVal, mul_ite, eq_comm]
    · have hn : v ≠ w := fun h => hw (h ▸ hv)
      simp [write, Circuit.matrix, Circuit.eval, Readout.eval, hw, rectangleRegisterVal, hn]
  have hp := (PrimeTemplateProgram.localCircuit hWrite).serial (p.serial (.localCircuit hPick))
  convert hp using 1
  · ext ⟨⟨w,u⟩,y⟩ ⟨⟨v,t⟩,x⟩
    rw [Matrix.mul_apply]
    simp only [pick, write, ite_mul, zero_mul, routedRectangleMatrix]
    by_cases hw : w ∈ T
    · let o : RectangleRegister T W X := ((⟨w, hw⟩, u), y)
      have ho (k : RectangleRegister T W X) :
          rectangleRegisterVal k = ((w,u),y) ↔ k = o :=
        (@rectangleRegisterVal_injective L W X T).eq_iff (a := k) (b := o)
      simp only [ho, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true, hw, and_true]
      change _ = z * ∑ k : RectangleRegister S W X, B (rectangleRegisterVal o) (rectangleRegisterVal k) * (if ((v,t),x) = rectangleRegisterVal k then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero]
      by_cases hv : v ∈ S
      · let i : RectangleRegister S W X := ((⟨v,hv⟩,t),x)
        have hi (k : RectangleRegister S W X) :
            ((v,t),x) = rectangleRegisterVal k ↔ i = k :=
          (@rectangleRegisterVal_injective L W X S).eq_iff (a := i) (b := k)
        simp only [hv, hi, ite_true, if_true, Finset.sum_ite_eq, Finset.mem_univ]
        rfl
      · have hi (k : RectangleRegister S W X) : ((v,t),x) ≠ rectangleRegisterVal k :=
          fun he => hv ((show k.1.1.val = v from (congrArg (fun z : (L × W) × X => z.1.1) he).symm) ▸ k.1.1.property)
        simp [hv, hi]
    · have ho (k : RectangleRegister T W X) : rectangleRegisterVal k ≠ ((w,u),y) :=
        fun he => hw ((show k.1.1.val = w from congrArg (fun z : (L × W) × X => z.1.1) he) ▸ k.1.1.property)
      simp [hw, ho]
  · simp
  · simp

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedPieces
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rectangle programs on the full routing-label bank

The coefficient matrix acts on the clock rows. Each pair of labels supplies
a coordinate transfer. A rectangle factorization needs to agree with these
transfers only on its own source and target labels.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix Finset
open scoped Classical

variable {K : Type*} [CommSemiring K] {ℓ f F : ℕ} {ζ : K}
variable {L W J X : Type} [Fintype L] [Fintype W] [Fintype X]

/-- A common middle transform is charged only once per clock row for the
whole rectangle, including all scalar row mixing and extension by zero. -/
theorem routedChargedRectangle_program (S T : Set L) (z : K) (B : Matrix W W K)
    (H : L → L → Matrix X X K) (post : T → Matrix X X K) (M : Matrix X X K)
    (pre : S → Matrix X X K)
    (hfac : ∀ (t : T) (s : S), H t s = post t * M * pre s)
    (cPre cPost cMid : ℕ) {c s : ℕ}
    (hpost : ∀ t, RealizableAtMost (post t) (cPost * Fintype.card X))
    (hpre : ∀ i, RealizableAtMost (pre i) (cPre * Fintype.card X))
    (hm : PrimeTemplateProgram ℓ f F ζ M c s) (hc : c ≤ cMid * Fintype.card X) :
    ∃ n ≤ chargedRectangleOverhead (Fintype.card S) (Fintype.card T) (Fintype.card W)
        cPre cPost cMid * Fintype.card X,
      PrimeTemplateProgram ℓ f F ζ (routedRectangleMatrix S T z (routedPencilTerm B H)) n
        (Fintype.card W * s) := by
  have p := chargedRectangle_template B post pre hpost hpre hm
  have he : (routedPencilTerm B H).submatrix rectangleRegisterVal rectangleRegisterVal =
      chargedRectangleMatrix B post M pre := by
    ext ⟨⟨t,u⟩,x⟩ ⟨⟨s,v⟩,y⟩
    simp [routedPencilTerm, rectangleRegisterVal, chargedRectangleMatrix, hfac]
  rw [← he] at p
  refine ⟨_, ?_, PrimeTemplateProgram.rectangle S T z _ p⟩
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left (Fintype.card W) hc) _).trans ?_
  apply le_of_eq
  unfold chargedRectangleOverhead
  ring

/-- Sharing both endpoint families implements all terms together, with a
local cost coefficient independent of the coordinate set and coefficient matrices. -/
theorem routedFreeRectangle_program [Fintype J] (S T : Set L) (z : K) (B : J → Matrix W W K)
    (H : J → L → L → Matrix X X K) (post : T → Matrix X X K)
    (Mid : J → T → S → Matrix X X K) (pre : S → Matrix X X K)
    (hfac : ∀ j (t : T) (s : S), H j t s = post t * Mid j t s * pre s)
    (cPre cPost cMid : ℕ) {co so : T → ℕ} {ci si : S → ℕ}
    (hpost : ∀ t, PrimeTemplateProgram ℓ f F ζ (post t) (co t) (so t))
    (hco : ∀ t, co t ≤ cPost * Fintype.card X)
    (hm : ∀ j t s, RealizableAtMost (Mid j t s) (cMid * Fintype.card X))
    (hpre : ∀ s, PrimeTemplateProgram ℓ f F ζ (pre s) (ci s) (si s))
    (hci : ∀ s, ci s ≤ cPre * Fintype.card X) :
    ∃ n ≤ freeRectangleOverhead (Fintype.card S) (Fintype.card T) (Fintype.card W)
        (Fintype.card J) cPre cPost cMid * Fintype.card X,
      PrimeTemplateProgram ℓ f F ζ
        (routedRectangleMatrix S T z (∑ j, routedPencilTerm (B j) (H j))) n
        (Fintype.card W * ((∑ t, so t) + ∑ s, si s)) := by
  have p := freeRectangleMatrix_program B post Mid pre cMid hpost hm hpre
  have ho : ∑ t, co t ≤ Fintype.card T * (cPost * Fintype.card X) := by
    simpa using sum_le_sum (s := univ) (fun t _ => hco t)
  have hi : ∑ s, ci s ≤ Fintype.card S * (cPre * Fintype.card X) := by
    simpa using sum_le_sum (s := univ) (fun s _ => hci s)
  have he : (∑ j, routedPencilTerm (B j) (H j)).submatrix rectangleRegisterVal rectangleRegisterVal =
      freeRectangleMatrix B post Mid pre := by
    ext ⟨⟨t,u⟩,x⟩ ⟨⟨s,v⟩,y⟩
    simp [routedPencilTerm, rectangleRegisterVal, freeRectangleMatrix, Matrix.sum_apply, hfac]
  rw [← he] at p
  refine ⟨_, ?_, PrimeTemplateProgram.rectangle S T z _ p⟩
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left (Fintype.card W) (Nat.add_le_add ho hi)) _).trans ?_
  apply le_of_eq
  simp only [freeRectangleOverhead, Fintype.card_prod]
  ring

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedUniform
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform linear local work across varying digit lengths -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [CommSemiring K]

namespace LinearRowTemplate

variable {ℓ : ℕ} {F : ℕ → ℕ} {ζ : K} {X : ℕ → Type} [∀ f, Fintype (X f)]
variable {D E H : Type} {M N : (f : ℕ) → Matrix (E × X f) (D × X f) K} {s t : ℕ}

theorem congr (h : LinearRowTemplate ℓ F ζ X M s) (hMN : ∀ f, M f = N f) :
    LinearRowTemplate ℓ F ζ X N s := funext hMN ▸ h

/-- Addition uses at most one extra gate per output coordinate. -/
theorem add [Fintype D] [Fintype E]
    (hM : LinearRowTemplate ℓ F ζ X M s) (hN : LinearRowTemplate ℓ F ζ X N t) :
    LinearRowTemplate ℓ F ζ X (fun f => M f + N f) (s + t) := by
  obtain ⟨C, hM⟩ := hM
  obtain ⟨B, hN⟩ := hN
  refine ⟨C + B + Fintype.card E, fun f hf => ?_⟩
  obtain ⟨a, ha, u, hu, p⟩ := hM f hf
  obtain ⟨b, hb, v, hv, q⟩ := hN f hf
  refine ⟨a + b + Fintype.card (E × X f), ?_, u + v, Nat.add_le_add hu hv, p.add q⟩
  rw [Nat.add_mul, Nat.add_mul, Fintype.card_prod]
  exact Nat.add_le_add_right (Nat.add_le_add ha hb) _

/-- A finite collection of uniform programs can be summed with a new uniform constant. -/
theorem sum_finset {L : Type*} [Fintype D] [Fintype E] (u : Finset L)
    {A : L → (f : ℕ) → Matrix (E × X f) (D × X f) K} {s : L → ℕ}
    (h : ∀ l ∈ u, LinearRowTemplate ℓ F ζ X (A l) (s l)) :
    LinearRowTemplate ℓ F ζ X (fun f => ∑ l ∈ u, A l f) (∑ l ∈ u, s l) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨0, fun f _ => ⟨0, Nat.zero_le _, 0, le_rfl, .localCircuit ?_⟩⟩
    exact ⟨0, le_rfl, ⟨.nil, fun _ => .zero⟩, by ext; rfl⟩
  | @insert l u hl ih =>
    simpa [Finset.sum_insert hl] using
      (h l (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end LinearRowTemplate

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleChargedCompiler
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged rectangles of the ordinary prime pencil

All incident labels express the transfer in coordinates of a single paired
space. The source and destination charts are free wire permutations around
one common transform per clock row.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
namespace BitRoutingGeometry
open scoped Classical

variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)
variable {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}

/-- Compute the physical common transform on the spectator fibers of a query. -/
theorem queryCommon_template (hζ : IsPrimitiveRoot ζ ℓ) {m : ℕ} (f : ℕ)
    (a : (ZMod ℓ)ˣ) (j : Fin m) :
    PrimeTemplateProgram ℓ f (G.axisFibers m f) ζ
      (primeCommonKernel (C := Fin f) (T := PrimeCommonSpectators (Fin f) j ℓ) hζ G.form a G.D)
      0 (2 * G.D) := by
  classical
  let e := Pi.basisFun (ZMod ℓ) (Fin G.D)
  let d := G.form.dualBasis G.nondegenerate e
  apply primeTemplate_commonKernel hζ a G.form d.equivFun e.equivFun
  · intro x y
    change (∑ i, d.equivFun x i * e.equivFun y i) = _
    conv_rhs => rw [← e.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.equivFun_apply, d,
      LinearMap.BilinForm.dualBasis_repr_apply, mul_comm (e.repr y _)]
  · intro _
    have hdim := G.dim_pos
    have hsub : Fintype.card {k : Fin m // k ≠ j} = m - 1 := by
      simp
    simp only [PrimeCommonSpectators, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, hsub, ← pow_add, axisFibers]
    congr 1
    have h := j.isLt
    have he : 2 * G.D - 1 + (m-1) + (m-1) = 2 * (m + G.D - 1) - 1 := by omega
    rw [← he]
    ring

/-- Explicit linear gate coefficient for the masked term, independent of both
the ring of coefficients and the length of a digit column. -/
theorem chargedRectangle_program (hζ : IsPrimitiveRoot ζ ℓ) {m : ℕ} {W : Type}
    [Fintype W] (R : ChargedRectangle L b (L / ℓ)) (z : K) (B : Matrix W W K)
    (a : (ZMod ℓ)ˣ) (j : Fin m) (f : ℕ) :
    ∃ n ≤ chargedRectangleOverhead (Fintype.card (chargedEndpoint R)) (Fintype.card (chargedEndpoint R))
      (Fintype.card W) 0 0 0 * Fintype.card (G.RowAddress m f),
      PrimeTemplateProgram ℓ f (G.axisFibers m f) ζ
        (routedRectangleMatrix (chargedEndpoint R) (chargedEndpoint R) z
          (routedPencilTerm B (G.transfer hζ f a j))) n (Fintype.card W * (2 * G.D)) := by
  classical
  let S := chargedEndpoint R
  let X := G.RowAddress m f
  let e := G.queryChart f j (fun _ _ => false)
  let g (v : BitLabel L b) : X ≃ X := (G.queryChart f j v).trans e.symm
  let M := primeCommonKernel (C := Fin f) (T := PrimeCommonSpectators (Fin f) j ℓ) hζ G.form a G.D
  let N := M.submatrix e e
  let post (w : S) := primeCommonScatter (K := K) (g w.val)
  let pre (v : S) := primeCommonGather (K := K) (g v.val)
  have hfac (w v : S) : G.transfer hζ f a j w v = post w * N * pre v :=
    (primeCommonChart_square_factor M e (G.queryChart f j w) (G.queryChart f j v)).symm
  have hN : PrimeTemplateProgram ℓ f (G.axisFibers m f) ζ N 0 (2 * G.D) :=
    (G.queryCommon_template hζ f a j).submatrix e e.toEmbedding
  exact routedChargedRectangle_program S S z B (G.transfer hζ f a j) post N pre hfac
    0 0 0 (fun v => by simpa [post] using (primeCommonScatter_free (K := K) (g v.val)))
    (fun v => by simpa [pre] using (primeCommonGather_free (K := K) (g v.val))) hN (Nat.zero_le _)

/-- A query term on one charged rectangle costs two calls per common dimension
per clock row, uniformly over all digit lengths. -/
theorem chargedRectangle_linearRowTemplate (hζ : IsPrimitiveRoot ζ ℓ) {m : ℕ} {W : Type}
    [Fintype W] (R : ChargedRectangle L b (L / ℓ)) (z : K) (B : Matrix W W K)
    (a : (ZMod ℓ)ˣ) (j : Fin m) :
    LinearRowTemplate ℓ (G.axisFibers m) ζ (G.RowAddress m)
      (fun f => routedRectangleMatrix (chargedEndpoint R) (chargedEndpoint R) z
        (routedPencilTerm B (G.transfer hζ f a j))) (Fintype.card W * (2 * G.D)) := by
  refine ⟨chargedRectangleOverhead (Fintype.card (chargedEndpoint R)) (Fintype.card (chargedEndpoint R))
    (Fintype.card W) 0 0 0, fun f _ => ?_⟩
  obtain ⟨n,hn,hp⟩ := G.chargedRectangle_program hζ R z B a j f
  exact ⟨n,hn,_,le_rfl,hp⟩

end BitRoutingGeometry
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeCommonQuery
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Every ordinary query power is the common kernel in label coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {ℓ : ℕ} [NeZero ℓ] {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}
variable {C J U E : Type*} [Fintype C] [Fintype J] [Fintype U]
variable [AddCommGroup E] [Module (ZMod ℓ) E]

private theorem toMatrixEntry_instances {I : Type*} (d d' : DecidableEq I) (f f' : Fintype I)
    (L : (I → K) →ₗ[K] (I → K)) (o i : I) :
    (@LinearMap.toMatrix' K _ I I d f L) o i = (@LinearMap.toMatrix' K _ I I d' f' L) o i := by
  cases Subsingleton.elim d d'
  cases Subsingleton.elim f f'
  rfl

/-- The common-coordinate transfer on a diagonal label block is exactly the
matrix of the specified power of the ordinary query. This identity holds
simultaneously for all choices of distinguished slot and paired label charts. -/
theorem primeCommonKernel_eq_queryPower (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (B : E →ₗ[ZMod ℓ] E →ₗ[ZMod ℓ] ZMod ℓ)
    (p q : (Unit ⊕ U → ZMod ℓ) ≃ₗ[ZMod ℓ] E)
    (hpq : ∀ x y, B (p x) (q y) = dotProduct x y)
    (j : J) (a : (ZMod ℓ)ˣ) :
    (primeCommonKernel (C := C) (T := PrimeCommonSpectators C j ℓ) hζ B a (Fintype.card (Unit ⊕ U))).submatrix
      (primeCommonQueryChart j p q) (primeCommonQueryChart j p q) =
      ((primeSpectrumQuery hζ (fun ω => primeCommonQueryExponents ω j)) ^ (a : ZMod ℓ).val).toMatrix' := by
  let A := (dotProductBilin (ZMod ℓ) (ZMod ℓ) :
    (Unit ⊕ U → ZMod ℓ) →ₗ[ZMod ℓ] (Unit ⊕ U → ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ)
  have hc := primeCommonKernel_chart (C := C) (T := PrimeCommonSpectators C j ℓ)
    hζ a (Fintype.card (Unit ⊕ U)) A B p q hpq
  change ((primeCommonKernel (C := C) (T := PrimeCommonSpectators C j ℓ) hζ B a
    (Fintype.card (Unit ⊕ U))).submatrix (primeCommonChart p q) (primeCommonChart p q)).submatrix (primeCommonQueryPack j)
    (primeCommonQueryPack j) = _
  rw [hc]
  ext o i
  have hp := primeSpectrumQuery_pow_matrix (ι := C × (J ⊕ U)) hζ
    (fun ω => primeCommonQueryExponents ω j) (a : ZMod ℓ) o i
  refine Eq.trans ?_ (hp.symm.trans (toMatrixEntry_instances _ _ _ _ _ o i))
  have hk := primeCommonSplit_kernel hζ j a i.1 i.2 o.1 o.2
  refine Eq.trans ?_ hk.symm |>.trans ?_
  · have hs : (primeCommonQueryPack j i).2 = (primeCommonQueryPack j o).2 ↔
        i.1 ∘ primeQuerySpectatorSlot j = o.1 ∘ primeQuerySpectatorSlot j ∧
        i.2 ∘ primeQuerySpectatorSlot j = o.2 ∘ primeQuerySpectatorSlot j :=
      Prod.mk.injEq .. |>.to_iff
    simp only [Matrix.submatrix_apply, primeCommonKernel]
    by_cases h : (primeCommonQueryPack j i).2 = (primeCommonQueryPack j o).2
    · rw [ite_eq_left h, ite_eq_left (hs.mp h), mul_one, Fintype.card_prod]
      congr 2
      change (↑a⁻¹ : ZMod ℓ) * ∑ c, ∑ u, (i.1 (primeQueryActiveSlot j (c,u)) -
        o.1 (primeQueryActiveSlot j (c,u))) * (o.2 (primeQueryActiveSlot j (c,u)) -
          i.2 (primeQueryActiveSlot j (c,u))) = _
      simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, mul_left_comm (↑a⁻¹ : ZMod ℓ)]
    · rw [ite_eq_right h, ite_eq_right (hs.not.mp h), mul_zero]
  · congr 1
    exact Finset.sum_congr (by ext; simp) fun X _ => Finset.sum_congr (by ext; simp) fun Z _ => rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleDiagonal
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordinary query on the diagonal label blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
namespace BitRoutingGeometry
variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)

/-- Matrix entries are independent of the chosen finite enumeration and decision procedure. -/
theorem toMatrixEntry_congr {K I : Type*} [CommRing K]
    (d d' : DecidableEq I) (f f' : Fintype I) (M : Module.End K (I → K)) (x y : I) :
    (@LinearMap.toMatrix' K _ I I d f M) x y = (@LinearMap.toMatrix' K _ I I d' f' M) x y := by
  cases Subsingleton.elim d d'
  cases Subsingleton.elim f f'
  rfl

/-- On its own label the transfer is the ordinary query power. -/
theorem transfer_self {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}
    (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] {m : ℕ} (f : ℕ) (a : (ZMod ℓ)ˣ) (j : Fin m) (v : BitLabel L b) :
    G.transfer hζ f a j v v =
      ((primeSpectrumQuery hζ (fun ω : G.RowAddress m f => primeCommonQueryExponents ω j)) ^
        (a : ZMod ℓ).val).toMatrix' := by
  have hd := G.dim_pos
  have hdim : Fintype.card (Unit ⊕ Fin (G.D-1)) = G.D := by simp; omega
  have h := primeCommonKernel_eq_queryPower (C := Fin f) hζ G.form _ _
      (primeCommonLabelMap_pair _ _ _ (G.labelCharts v).pair) j a
  simp only [hdim] at h
  ext x y
  rw [transfer, queryChart, h]
  exact toMatrixEntry_congr _ _ _ _ _ _ _

end BitRoutingGeometry
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointSplit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two partial transforms on a free rectangle

The source sums over its first coordinate and the transposed destination sums
over its first coordinate. The complementary coordinates on each side encode
the other side's frequency and the common spectator. Thus the intervening map
is a scaled permutation, including when the two sets of representatives differ.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical
variable {K H P S T U : Type*} [CommSemiring K]

/-- A bridge requires only scaled readouts in the binary linear circuit model. -/
theorem endpointBridge_realizable (s : S ≃ P × U) (t : T ≃ H × U) (w : P × T → K) :
    RealizableAtMost (endpointBridge s t w) 0 := by
  refine ⟨0, le_rfl, ⟨.nil, fun o => .scaled (w o) (.inl (endpointBridgeEquiv s t o))⟩, ?_⟩
  ext o i
  simp [Circuit.matrix, Circuit.eval, Readout.eval, endpointBridge, Pi.single_apply, mul_ite]

/-- The transfer of the two partial transforms and the bridge between them.
The middle map may depend on the query, whereas neither partial transform does. -/
theorem endpointPartial_bridge_partial_apply [Fintype H] [Fintype P] [Fintype S] [Fintype T]
    (F : Matrix H H K) (G : Matrix P P K) (s : S ≃ P × U) (t : T ≃ H × U) (w : P × T → K)
    (o : P × T) (i : H × S) :
    (endpointPartial G T * (endpointBridge s t w * endpointPartial F S)) o i =
      if (s i.2).2 = (t o.2).2 then
        G o.1 (s i.2).1 * (w ((s i.2).1, o.2) * F (t o.2).1 i.1) else 0 := by
  classical
  have inner (v : P × T) :
      (endpointBridge s t w * endpointPartial F S) v i =
        w v * endpointPartial F S (endpointBridgeEquiv s t v) i := by
    simp [Matrix.mul_apply, endpointBridge, ite_mul]
  rw [Matrix.mul_apply]
  simp only [inner, Fintype.sum_prod_type, endpointPartial, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  have he (p : P) :
      i.2 = s.symm (p, (t o.2).2) ↔ (s i.2).1 = p ∧ (s i.2).2 = (t o.2).2 := by
    rw [s.eq_symm_apply, Prod.ext_iff]
  simp only [endpointBridgeEquiv, Equiv.coe_fn_mk, he, mul_ite, mul_zero]
  by_cases h : (s i.2).2 = (t o.2).2 <;> simp [h]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointFactor
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separation of the free-rectangle query kernel

In charts adapted to the input and output summation spaces, the cross phase
splits into two Fourier phases and a phase of the coset representatives.
The input and output chirps on the distinguished digit depend only on those
representatives. They can therefore be included in the intervening monomial.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {ℓ : ℕ} {V C : Type*} [Fintype C] [AddCommGroup V] [Module (ZMod ℓ) V]

theorem endpointPair_quadratic (B : LinearMap.BilinForm (ZMod ℓ) V)
    (x z : (C → V) × (C → V)) :
    (∑ c, B (x.1 c - z.1 c) (z.2 c - x.2 c)) =
      endpointCrossPair B x z - endpointSelfPair B x - endpointSelfPair B z := by
  unfold endpointSelfPair endpointCrossPair
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp only [map_sub, LinearMap.sub_apply]
  ring

variable {K H P S T U : Type*} [CommRing K] [NeZero ℓ] [Invertible (ℓ : K)]
variable [Fintype H] [Fintype P] [Fintype S] [Fintype T]
variable {ζ : K}

private theorem endpoint_weighted_chain {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (A : Matrix O O K) (M : Matrix O I K) (E : Matrix I I K) (u : I → K) (v : O → K)
    (o : O) (i : I) :
    ((Matrix.diagonal v * A) * (M * (E * Matrix.diagonal u))) o i =
      v o * ((A * (M * E)) o i * u i) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc M E, ← Matrix.mul_assoc A (M * E),
    Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Given the two residual-coordinate permutations, apply the Fourier kernels
of the two summation spaces only at the endpoints. The bridge is a zero-gate
scaled permutation. All assumptions on the phases are identities in the digit
field, so scalar specialization of the resulting formula is exact. -/
theorem primeCommonKernel_free_factor (hζ : IsPrimitiveRoot ζ ℓ)
    (B : LinearMap.BilinForm (ZMod ℓ) V) (a : (ZMod ℓ)ˣ) (D : ℕ)
    (x : H × S → PrimeCommonAddress C V U) (z : P × T → PrimeCommonAddress C V U)
    (s : S ≃ P × U) (t : T ≃ H × U)
    (f : H → H → ZMod ℓ) (g : P → P → ZMod ℓ) (r : S → T → ZMod ℓ)
    (auxX : H × S → ZMod ℓ) (auxZ : P × T → ZMod ℓ) (dX : S → ZMod ℓ) (dZ : T → ZMod ℓ)
    (hs : ∀ i, (x i).2 = (s i.2).2) (ht : ∀ o, (z o).2 = (t o.2).2)
    (hx : ∀ i, endpointSelfPair B (x i).1 = auxX i + dX i.2)
    (hz : ∀ o, endpointSelfPair B (z o).1 = auxZ o + dZ o.2)
    (hc : ∀ i o, endpointCrossPair B (x i).1 (z o).1 =
      f (t o.2).1 i.1 + g o.1 (s i.2).1 + r i.2 o.2) :
    let e := (↑(a⁻¹) : ZMod ℓ)
    let F : Matrix H H K := fun freq h => digitPhase hζ (e * f freq h)
    let G : Matrix P P K := fun p μ => digitPhase hζ (e * g p μ)
    let w := fun (o : P × T) =>
      let u := s.symm (o.1, (t o.2).2)
      (⅟(ℓ : K)) ^ (Fintype.card C * D) * digitPhase hζ (e * (r u o.2 - dX u - dZ o.2))
    let source := endpointPartial F S * Matrix.diagonal (fun i => digitPhase hζ (-e * auxX i))
    let dest := Matrix.diagonal (fun o => digitPhase hζ (-e * auxZ o)) * endpointPartial G T
    (primeCommonKernel hζ B a D).submatrix z x = dest * (endpointBridge s t w * source) := by
  classical
  intro e F G w source dest
  ext o i
  change (primeCommonKernel hζ B a D).submatrix z x o i =
    ((Matrix.diagonal (fun o => digitPhase hζ (-e * auxZ o)) * endpointPartial G T) *
      (endpointBridge s t w * (endpointPartial F S *
        Matrix.diagonal (fun i => digitPhase hζ (-e * auxX i))))) o i
  refine Eq.trans ?_ (endpoint_weighted_chain (endpointPartial G T) (endpointBridge s t w) (endpointPartial F S)
    (fun i => digitPhase hζ (-e * auxX i)) (fun o => digitPhase hζ (-e * auxZ o)) o i).symm
  rw [endpointPartial_bridge_partial_apply]
  simp only [Matrix.submatrix_apply, primeCommonKernel, hs, ht]
  by_cases h : (s i.2).2 = (t o.2).2
  · have hsi : s.symm ((s i.2).1, (t o.2).2) = i.2 := by rw [← h]; simp
    simp only [ite_eq_left h, w, hsi, endpointPair_quadratic, hx, hz, hc]
    -- Combine the five phases while keeping the common normalization outside the character.
    let ψ := digitPhase hζ
    let b := (↑(a⁻¹) : ZMod ℓ)
    let n := (⅟(ℓ : K)) ^ (Fintype.card C * D)
    let u := f (t o.2).1 i.1
    let v := g o.1 (s i.2).1
    let k := r i.2 o.2
    change n * ψ (b * (u + v + k - (auxX i + dX i.2) - (auxZ o + dZ o.2))) =
      ψ (-b * auxZ o) * ((ψ (b * v) * (n * ψ (b * (k - dX i.2 - dZ o.2)) * ψ (b * u))) *
        ψ (-b * auxX i))
    rw [show b * (u + v + k - (auxX i + dX i.2) - (auxZ o + dZ o.2)) =
      (-b * auxZ o) + b * v + b * (k - dX i.2 - dZ o.2) + b * u + (-b * auxX i) by ring]
    simp only [AddChar.map_add_eq_mul]
    ring
  · simp [h]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointLabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The full local endpoint of a routing label

The chart used before the partial transform is fixed at the label. Separating
the distinguished digit in its residual changes only the middle permutation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

variable {C J U L H R R₁ R₂ E : Type*}

section Label

variable {ℓ : ℕ} [Fact ℓ.Prime] [AddCommGroup E] [Module (ZMod ℓ) E]
variable {p q : E ≃ₗ[ZMod ℓ] (ZMod ℓ) × (U → ZMod ℓ)} {H : Submodule (ZMod ℓ) E}
variable (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H)

variable [Fintype C] [Fintype U]

/-- The self-pairing in common coordinates splits into a j-independent local
chirp and a distinguished chirp which can be placed in the bridge. -/
theorem endpointLabelFiberChart_self (j : J) (B : LinearMap.BilinForm (ZMod ℓ) E)
    (hpq : ∀ x y, B x y = (p x).1 * (q y).1 + ∑ i, (p x).2 i * (q y).2 i)
    (i : ((C → H) × (C → H)) ×
      (EndpointDigitPairs C J (ZMod ℓ) × ((C → P.C) × (C → Q.C)))) :
    let z := primeCommonQueryChart j (primeCommonLabelMap p) (primeCommonLabelMap q)
      (endpointLabelFiberChart P Q i)
    (∑ c, B (z.1.1 c) (z.1.2 c)) =
      endpointLabelAuxExponent P Q i + endpointLabelDistExponent j i.2.1 := by
  rcases i with ⟨h,s⟩
  change (∑ c, B (p.symm (s.1.1 c j, P.split (h.1 c, s.2.1 c)))
    (q.symm (s.1.2 c j, Q.split (h.2 c, s.2.2 c)))) = _
  simp only [hpq, LinearEquiv.apply_symm_apply, Finset.sum_add_distrib]
  exact add_comm _ _

end Label
end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointLabelCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Digit-basis coordinates for the whole label endpoint -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

variable {ℓ : ℕ} [Fact ℓ.Prime] {C J I U E : Type*} [AddCommGroup E] [Module (ZMod ℓ) E]
variable {p q : E ≃ₗ[ZMod ℓ] (ZMod ℓ) × (U → ZMod ℓ)} {H : Submodule (ZMod ℓ) E}
variable (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H) (b : H ≃ₗ[ZMod ℓ] (I → ZMod ℓ))

variable [Fintype C] [Fintype U]

/-- Self-pairing of the physical vectors separated into the shared auxiliary
phase and the query-dependent residual phase. -/
theorem endpointLabelCoordinateChart_self (j : J) (B : LinearMap.BilinForm (ZMod ℓ) E)
    (hpq : ∀ x y, B x y = (p x).1 * (q y).1 + ∑ i, (p x).2 i * (q y).2 i)
    (i : EndpointDigitPairs C I (ZMod ℓ) ×
      (EndpointDigitPairs C J (ZMod ℓ) × ((C → P.C) × (C → Q.C)))) :
    let z := primeCommonQueryChart j (primeCommonLabelMap p) (primeCommonLabelMap q)
      (endpointLabelCoordinateChart P Q b i)
    (∑ c, B (z.1.1 c) (z.1.2 c)) =
      endpointLabelCoordinateAux P Q b i + endpointLabelDistExponent j i.2.1 :=
  endpointLabelFiberChart_self P Q j B hpq (endpointLabelBasisRows b i.1,i.2)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointBridgeCoordinates
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates for the monomial map between the two rectangle endpoints

The change from label-adapted charts to the common paired charts is block
triangular. Its diagonal blocks act invertibly on the summation subspace and
on its quotient. Pulling frequencies back by the dual of the first block
gives the two frequency coordinates needed by the endpoint bridge.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [Field K]

private theorem exists_endpoint_chart_blocks {H S P : Type*}
    [AddCommGroup H] [Module K H] [AddCommGroup S] [Module K S] [AddCommGroup P] [Module K P]
    (u : (H × S) ≃ₗ[K] H × P) (hu : ∀ x, (u x).2 = 0 ↔ x.2 = 0) :
    ∃ (a : H ≃ₗ[K] H) (c : S ≃ₗ[K] P),
      (∀ h, u (h, 0) = (a h, 0)) ∧ (∀ s, (u (0, s)).2 = c s) := by
  let f := LinearMap.fst K H P ∘ₗ u.toLinearMap ∘ₗ LinearMap.inl K H S
  let g := LinearMap.snd K H P ∘ₗ u.toLinearMap ∘ₗ LinearMap.inr K H S
  have hfirst (h : H) : u (h, 0) = (f h, 0) :=
    Prod.ext rfl ((hu (h,0)).2 rfl)
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      have h : u (x,0) = u (y,0) := by rw [hfirst, hfirst, he]
      exact congrArg Prod.fst (u.injective h)
    · intro h
      obtain ⟨⟨z,s⟩,hpre⟩ := u.surjective (h,0)
      have : s = 0 := (hu (z,s)).1 (by rw [hpre])
      subst s
      exact ⟨z, congrArg Prod.fst hpre⟩
  have hg : Function.Bijective g := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro s hs
      exact (hu (0,s)).1 hs
    · intro p
      obtain ⟨⟨h,s⟩,hpre⟩ := u.surjective (0,p)
      refine ⟨s, ?_⟩
      change (u (0,s)).2 = p
      have he : u (h,0) + u (0,s) = (0,p) := by simpa [← map_add] using hpre
      simpa [hfirst] using congrArg Prod.snd he
  exact ⟨LinearEquiv.ofBijective f hf, LinearEquiv.ofBijective g hg, hfirst, fun _ => rfl⟩

private theorem exists_endpoint_dot_pullback {I : Type*} [Fintype I] [DecidableEq I]
    (a : (I → K) ≃ₗ[K] (I → K)) :
    ∃ a' : (I → K) ≃ₗ[K] (I → K), ∀ f x, a' f ⬝ᵥ x = f ⬝ᵥ a x := by
  let d := dotProductEquiv K I
  refine ⟨(d.trans a.dualMap).trans d.symm, fun f x => ?_⟩
  change d (d.symm (a.dualMap (d f))) x = _
  rw [d.apply_symm_apply]
  rfl

/-- In label charts aligned with a common subspace and its annihilator, the
pairing splits into two partial Fourier dot products and a residual pairing
depending only on the two chosen representatives. The label summation bases
on the two sides may be chosen independently. -/
theorem exists_endpointBridgeCoordinates {I J E S T : Type*} [Fintype I] [Fintype J]
    [AddCommGroup E] [Module K E] [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]
    (B : LinearMap.BilinForm K E)
    (e e' : E ≃ₗ[K] (I → K) × (J → K))
    (A : E ≃ₗ[K] (I → K) × S) (Z : E ≃ₗ[K] (J → K) × T)
    (ha : ∀ x, (A x).2 = 0 ↔ (e x).2 = 0)
    (hz : ∀ y, (Z y).2 = 0 ↔ (e' y).1 = 0)
    (hb : ∀ x y, B x y = (e x).1 ⬝ᵥ (e' y).1 + (e x).2 ⬝ᵥ (e' y).2) :
    ∃ (bS : S ≃ₗ[K] (J → K)) (bT : T ≃ₗ[K] (I → K)), ∀ h s p t,
      B (A.symm (h,s)) (Z.symm (p,t)) = h ⬝ᵥ bT t + bS s ⬝ᵥ p +
        B (A.symm (0,s)) (Z.symm (0,t)) := by
  classical
  let u := A.symm.trans e
  let v := (Z.symm.trans e').trans (LinearEquiv.prodComm K _ _)
  have hu (x) : (u x).2 = 0 ↔ x.2 = 0 := by simpa [u] using (ha (A.symm x)).symm
  have hv (y) : (v y).2 = 0 ↔ y.2 = 0 := by simpa [v] using (hz (Z.symm y)).symm
  obtain ⟨a,c,ha₀,hc⟩ := exists_endpoint_chart_blocks u hu
  obtain ⟨z,d,hz₀,hd⟩ := exists_endpoint_chart_blocks v hv
  obtain ⟨a',ha'⟩ := exists_endpoint_dot_pullback a
  obtain ⟨z',hz'⟩ := exists_endpoint_dot_pullback z
  refine ⟨c.trans z', d.trans a', fun h s p t => ?_⟩
  have hA (h) : e (A.symm (h,0)) = (a h, 0) := ha₀ h
  have hZ (p) : e' (Z.symm (p,0)) = (0, z p) := by
    exact Prod.ext (congrArg Prod.snd (hz₀ p)) (congrArg Prod.fst (hz₀ p))
  calc
    _ = B (A.symm (h,0)) (Z.symm (p,0)) + B (A.symm (h,0)) (Z.symm (0,t)) +
        B (A.symm (0,s)) (Z.symm (p,0)) + B (A.symm (0,s)) (Z.symm (0,t)) := by
          have hhs : (h,s) = (h,0) + (0,s) := by simp
          have hpt : (p,t) = (p,0) + (0,t) := by simp
          rw [hhs, hpt, map_add, map_add, map_add, LinearMap.add_apply]
          simp only [map_add, add_assoc]
    _ = _ := by
      rw [hb (A.symm (h,0)) (Z.symm (p,0)), hb (A.symm (h,0)) (Z.symm (0,t)),
        hb (A.symm (0,s)) (Z.symm (p,0)), hA, hZ]
      have hs : (e (A.symm (0,s))).2 = c s := hc s
      have ht : (e' (Z.symm (0,t))).1 = d t := hd t
      simp only [zero_dotProduct, dotProduct_zero, zero_add, add_zero, LinearEquiv.trans_apply,
        hs, ht, hz']
      rw [dotProduct_comm h, ha', dotProduct_comm (d t)]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleCrossCoordinates
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.instNontrivialPrimeCoefficientRingOfFactPrime
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The cross pairing at two local rectangle endpoints

The coordinates summed by the two endpoints use a fixed basis of the target
span and a fixed basis of its annihilator. Each residual indexes a frequency
of the opposite summation space. The remaining pairing involves only the two
coset representatives.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Module Matrix

variable {K E A A' : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup A] [Module K A] [AddCommGroup A'] [Module K A']
  {e : E ≃ₗ[K] K × A} {e' : E ≃ₗ[K] K × A'}

theorem AuxiliarySlice.finChart_residual_zero {H : Submodule K E} (X : AuxiliarySlice e H) (x : E) :
    (X.finChart x).2 = 0 ↔ x ∈ H := by
  change (X.chart.symm x).2 = 0 ↔ x ∈ H
  constructor
  · intro hz
    have hh : X.chart ((X.chart.symm x).1,0) = x := by
      rw [← hz]; exact X.chart.apply_symm_apply x
    rw [← hh, X.chart_zero]
    exact Subtype.coe_prop _
  · intro hx
    have he := X.chart_zero (⟨x,hx⟩ : H)
    exact congrArg Prod.snd (X.chart.symm_apply_eq.mpr he.symm)

private theorem AuxiliarySlice.finChart_symm_basis {H : Submodule K E} (X : AuxiliarySlice e H)
    (h : H) (s : K × X.C) :
    X.finChart.symm ((finBasis K H).equivFun h,s) = X.chart (h,s) := by
  simp [AuxiliarySlice.finChart]

/-- Exact cross decomposition for arbitrary local slices, including a
degenerate target span. Both frequency permutations are linear. -/
theorem exists_endpointSliceCrossCoordinates (B : LinearMap.BilinForm K E)
    (hB : B.Nondegenerate) (hs : B.IsSymm) (H : Submodule K E)
    (X : AuxiliarySlice e H) (Z : AuxiliarySlice e' (H.orthogonalBilin B)) :
    ∃ (bS : (K × X.C) ≃ₗ[K] (Fin (finrank K (H.orthogonalBilin B)) → K))
      (bT : (K × Z.C) ≃ₗ[K] (Fin (finrank K H) → K)), ∀ h s p t,
      B (X.chart (h,s)) (Z.chart (p,t)) =
        (finBasis K H).equivFun h ⬝ᵥ bT t + bS s ⬝ᵥ (finBasis K (H.orthogonalBilin B)).equivFun p +
          B (X.chart (0,s)) (Z.chart (0,t)) := by
  obtain ⟨c,u,v,_,hu,hv,hpair⟩ := exists_primeEndpointDualCharts B hB hs H
  have hcv (y : E) : y ∈ H.orthogonalBilin B ↔
      ((v.trans (LinearEquiv.prodComm K _ _)) y).2 = 0 := hv y
  have hc : finrank K (H.orthogonalBilin B) = c := by
    simpa using (endpointAxisEquiv _ (H.orthogonalBilin B) hcv).finrank_eq
  subst c
  obtain ⟨bS,bT,hcross⟩ := exists_endpointBridgeCoordinates B u v X.finChart Z.finChart
    (fun x => (X.finChart_residual_zero x).trans (hu x))
    (fun x => (Z.finChart_residual_zero x).trans (hv x)) hpair
  refine ⟨bS,bT,fun h s p t => ?_⟩
  have eq := hcross ((finBasis K H).equivFun h) s ((finBasis K (H.orthogonalBilin B)).equivFun p) t
  have hx := X.finChart_symm_basis 0 s
  have hz := Z.finChart_symm_basis 0 t
  simp only [map_zero] at hx hz
  simpa only [AuxiliarySlice.finChart_symm_basis, hx, hz] using eq

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointColumnPairs
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.instNontrivialPrimeCoefficientRingOfFactPrime
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cross frequencies in both halves and all columns of a work row

The first input half pairs with the second output half, and the second input
half with the first output half. Each quotient therefore parametrizes the
opposite half's frequency. The unused distinguished slots pass through both
permutations in the same order.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Module Matrix

variable {ℓ f : ℕ} [Fact ℓ.Prime] {E U J : Type*} [AddCommGroup E] [Module (ZMod ℓ) E]
  [FiniteDimensional (ZMod ℓ) E]
  {v₁ v₂ w₁ w₂ : E ≃ₗ[ZMod ℓ] (ZMod ℓ) × (U → ZMod ℓ)}

/-- The source and destination residual addresses bijectively encode opposite
endpoint frequencies and a common spectator. The complete cross pairing is
the sum of the two endpoint Fourier phases and a phase on representatives. -/
theorem exists_endpointLabelCross
    (B : LinearMap.BilinForm (ZMod ℓ) E) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (H : Submodule (ZMod ℓ) E) (X₁ : AuxiliarySlice v₁ H) (X₂ : AuxiliarySlice v₂ H)
    (Z₁ : AuxiliarySlice w₁ (H.orthogonalBilin B)) (Z₂ : AuxiliarySlice w₂ (H.orthogonalBilin B))
    (j : J) :
    ∃ (s : EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) X₁.C X₂.C ≃
        PrimeCommonPair ℓ f (finrank (ZMod ℓ) (H.orthogonalBilin B)) × PrimeCommonSpectators (Fin f) j ℓ)
      (t : EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) Z₁.C Z₂.C ≃
        PrimeCommonPair ℓ f (finrank (ZMod ℓ) H) × PrimeCommonSpectators (Fin f) j ℓ)
      (r : EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) X₁.C X₂.C →
        EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) Z₁.C Z₂.C → ZMod ℓ),
      (∀ v, (s v).2 = (endpointLabelResidual j v).2) ∧
      (∀ v, (t v).2 = (endpointLabelResidual j v).2) ∧ ∀ i o,
      endpointCrossPair B
        (primeCommonQueryChart j (primeCommonLabelMap v₁) (primeCommonLabelMap v₂)
          (endpointLabelFinChart X₁ X₂ i)).1
        (primeCommonQueryChart j (primeCommonLabelMap w₁) (primeCommonLabelMap w₂)
          (endpointLabelFinChart Z₁ Z₂ o)).1 =
        (∑ c, ∑ k, (i.1.1 c k * (t o.2).1.1 c k + i.1.2 c k * (t o.2).1.2 c k)) +
        (∑ c, ∑ k, ((s i.2).1.1 c k * o.1.1 c k + (s i.2).1.2 c k * o.1.2 c k)) +
        r i.2 o.2 := by
  obtain ⟨bS₁,bT₂,h₁₂⟩ := exists_endpointSliceCrossCoordinates B hB hs H X₁ Z₂
  obtain ⟨bS₂,bT₁,h₂₁⟩ := exists_endpointSliceCrossCoordinates B hB hs H X₂ Z₁
  let residual (s : EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) X₁.C X₂.C)
      (t : EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) Z₁.C Z₂.C) :=
    ∑ c : Fin f,
      (B (X₁.chart (0,(endpointLabelResidual j s).1.1 c)) (Z₂.chart (0,(endpointLabelResidual j t).1.2 c)) +
       B (X₂.chart (0,(endpointLabelResidual j s).1.2 c)) (Z₁.chart (0,(endpointLabelResidual j t).1.1 c)))
  refine ⟨endpointCrossResidual j bS₁.toEquiv bS₂.toEquiv,
    endpointCrossResidual j bT₁.toEquiv bT₂.toEquiv, residual, fun _ => rfl, fun _ => rfl, ?_⟩
  rintro ⟨h,s⟩ ⟨p,t⟩
  let u := (endpointLabelResidual j s).1
  let v := (endpointLabelResidual j t).1
  let bH := (finBasis (ZMod ℓ) H).equivFun
  let bP := (finBasis (ZMod ℓ) (H.orthogonalBilin B)).equivFun
  change (∑ c, (B (X₁.chart (bH.symm (h.1 c), u.1 c)) (Z₂.chart (bP.symm (p.2 c), v.2 c)) +
      B (Z₁.chart (bP.symm (p.1 c), v.1 c)) (X₂.chart (bH.symm (h.2 c), u.2 c)))) =
    (∑ c, ∑ k, (h.1 c k * bT₂ (v.2 c) k + h.2 c k * bT₁ (v.1 c) k)) +
    (∑ c, ∑ k, (bS₂ (u.2 c) k * p.1 c k + bS₁ (u.1 c) k * p.2 c k)) +
    (∑ c, (B (X₁.chart (0,u.1 c)) (Z₂.chart (0,v.2 c)) + B (X₂.chart (0,u.2 c)) (Z₁.chart (0,v.1 c))))
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [hs.eq (Z₁.chart _) (X₂.chart _), h₁₂, h₂₁]
  simp only [bH, bP, LinearEquiv.apply_symm_apply, Finset.sum_add_distrib, dotProduct]
  abel

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointPairCost
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The cost of the two-half Fourier endpoint

Pairing both halves with their dual coordinates is a Fourier transform on twice
as many axes. Multiplication by the inverse query power relabels the frequencies.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical

variable {ℓ f h F : ℕ} [NeZero ℓ] {K : Type*} [CommRing K] {ζ : K}

/-- In each of the `h` active coordinates of both halves, perform one transform
over all `f` columns. The spectators may use any indexing set of the requisite
size. The query power only permutes frequency labels. -/
theorem primeTemplate_endpointPairFourier (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (S : Type) [Fintype S] (hF : 0 < 2 * h → ℓ ^ ((2 * h - 1) * f) * Fintype.card S = F) :
    PrimeTemplateProgram ℓ f F ζ (endpointPartial (endpointPairFourier (f := f) (h := h) hζ a) S)
      0 (2 * h) := by
  let e := (primeCommonPack (ℓ := ℓ) (f := f) (D := h)).prodCongr (Equiv.refl S)
  let b := (primeCommonSwapScale (f := f) (D := h) a⁻¹).trans (Equiv.prodComm _ _)
  let u := (b.prodCongr (Equiv.refl S)).trans e
  have prog := (primeTemplate_partialTransform ζ (2 * h) S hF).reindex u.symm e.symm
  convert prog using 1
  all_goals try with_reducible_and_instances rfl
  ext ⟨q,n⟩ ⟨x,m⟩
  change (if m = n then endpointPairFourier hζ a q x else 0) =
    Matrix.blockDiagonal (fun _ : S => primeTransform ℓ ((2*h)*f) ζ)
      (primeCommonPack (b q), n) (primeCommonPack x, m)
  by_cases hm : m = n
  · subst n
    rw [ite_eq_left rfl, Matrix.blockDiagonal_apply_eq, primeTransform_commonPack hζ]
    unfold endpointPairFourier
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b, primeCommonSwapScale,
      Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
  · simp [hm, Ne.symm hm, Matrix.blockDiagonal_apply]

/-- Recover the number of fibers of one axis from the total row volume. -/
theorem prime_axisFiberCount_of_volume {A d ℓ f n : ℕ} (hℓ : 0 < ℓ)
    (hA : 0 < A) (hd : 0 < d) (hvol : ℓ ^ (d*f) * n = ℓ ^ (A*f)) :
    ℓ ^ ((d-1)*f) * n = ℓ ^ ((A-1)*f) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < ℓ ^ f from pow_pos hℓ _)
  rw [← Nat.mul_assoc, ← pow_add, ← pow_add]
  have hexp (k : ℕ) (hk : 0 < k) : f + (k-1)*f = k*f := by
    calc
      f + (k-1)*f = (1+(k-1))*f := by ring
      _ = k*f := by rw [show 1 + (k-1) = k by omega]
  simpa only [hexp d hd, hexp A hA] using hvol

/-- The endpoint has the required fiber count whenever its input chart is a
bijection to a full row of the declared volume. -/
theorem primeTemplate_endpointPairFourier_of_chart {A : ℕ} (hA : 0 < A)
    (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ) (S V : Type) [Fintype S] [Fintype V]
    (e : V ≃ PrimeCommonPair ℓ f h × S) (hvol : Fintype.card V = ℓ ^ (A*f)) :
    PrimeTemplateProgram ℓ f (ℓ ^ ((A-1)*f)) ζ
      (endpointPartial (endpointPairFourier (f := f) (h := h) hζ a) S) 0 (2 * h) := by
  apply primeTemplate_endpointPairFourier hζ a
  intro hd
  apply prime_axisFiberCount_of_volume (Nat.pos_of_ne_zero (NeZero.ne ℓ)) hA hd
  have hc : Fintype.card (PrimeCommonPair ℓ f h) = ℓ ^ ((2*h)*f) := by
    simpa using Fintype.card_congr (primeCommonPack (ℓ := ℓ) (f := f) (D := h))
  simpa only [Fintype.card_prod, hc] using (Fintype.card_congr e).symm.trans hvol

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointPrograms
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shared endpoint programs on the physical row

Both endpoint transforms use the auxiliary spaces fixed at their label. The
auxiliary chirp is attached to the ordinary side of each transform, so each
program is independent of the selected distinguished digit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open scoped Classical
set_option synthInstance.maxSize 512

variable {ℓ f : ℕ} [Fact ℓ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod ℓ) E]
  [FiniteDimensional (ZMod ℓ) E] {J U : Type} [Fintype J] [Fintype U]
  {p q : E ≃ₗ[ZMod ℓ] ZMod ℓ × (U → ZMod ℓ)} {H : Submodule (ZMod ℓ) E}
  {K : Type*} [CommRing K] {ζ : K}

private theorem endpoint_program (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H) [Fintype P.C] [Fintype Q.C]
    (hA : 0 < 2 * (Fintype.card J + Fintype.card U)) :
    PrimeTemplateProgram ℓ f (ℓ ^ ((2*(Fintype.card J + Fintype.card U)-1)*f)) ζ
      (endpointPartial (endpointPairFourier (f := f) (h := Module.finrank (ZMod ℓ) H) hζ a)
        (Residual J f P Q)) 0 (2*Module.finrank (ZMod ℓ) H) := by
  let e := endpointLabelFinChart (C := Fin f) (J := J) P Q
  apply primeTemplate_endpointPairFourier_of_chart hA hζ a _ _ e.symm
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, ZMod.card]
  rw [← pow_add]
  congr 1
  ring

/-- The shared source program uses one oracle call on each active axis of each half. -/
theorem primeSourceEndpoint_program (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H) [Fintype P.C] [Fintype Q.C]
    (hA : 0 < 2 * (Fintype.card J + Fintype.card U)) :
    PrimeTemplateProgram ℓ f (ℓ ^ ((2*(Fintype.card J + Fintype.card U)-1)*f)) ζ
      (primeSourceEndpoint (J := J) (f := f) hζ a P Q) 0 (2*Module.finrank (ZMod ℓ) H) := by
  let e := endpointLabelFinChart (C := Fin f) (J := J) P Q
  have pr := endpoint_program (f := f) hζ a P Q hA
  apply PrimeTemplateProgram.reindex (eo := e) (ei := e)
  convert pr.diagonal (fun _ => 1) (auxPhase (f := f) (J := J) hζ a P Q) using 1
  all_goals try with_reducible_and_instances rfl
  ext o i
  simp [Matrix.mul_diagonal, mul_comm]

/-- The shared target program uses the same budget, with its free diagonal following the transform. -/
theorem primeTargetEndpoint_program (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H) [Fintype P.C] [Fintype Q.C]
    (hA : 0 < 2 * (Fintype.card J + Fintype.card U)) :
    PrimeTemplateProgram ℓ f (ℓ ^ ((2*(Fintype.card J + Fintype.card U)-1)*f)) ζ
      (primeTargetEndpoint (J := J) (f := f) hζ a P Q) 0 (2*Module.finrank (ZMod ℓ) H) := by
  let e := endpointLabelFinChart (C := Fin f) (J := J) P Q
  have pr := endpoint_program (f := f) hζ a P Q hA
  apply PrimeTemplateProgram.reindex (eo := e) (ei := e)
  convert pr.diagonal (auxPhase (f := f) (J := J) hζ a P Q) (fun _ => 1) using 1
  all_goals try with_reducible_and_instances rfl
  ext o i
  simp [Matrix.diagonal_mul]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeEndpointTransport
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Endpoint factorization in the original work-row coordinates

The source and destination charts are chosen independently. Conjugating
each endpoint by its own chart keeps it independent of the opposite label.
Only the middle map involves both changes of coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [CommSemiring K] {I O X : Type} [Fintype I] [Fintype O] [Fintype X]
variable {M : Matrix X X K} {source : Matrix I I K} {dest : Matrix O O K} {mid : Matrix O I K}

/-- Transport a three-factor endpoint identity to the original index type. -/
theorem endpointFactor_reindex (x : I ≃ X) (z : O ≃ X)
    (h : M.submatrix z x = dest * (mid * source)) :
    M = Matrix.reindex z z dest * Matrix.reindex z x mid * Matrix.reindex x x source := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_assoc, ← h]
  ext o i
  simp

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleEndpointFactor
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.instNontrivialPrimeCoefficientRingOfFactPrime
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Free-rectangle factorization in the physical row coordinates

Fix a free rectangle and a nonzero query power. Each label uses a pair of
auxiliary slices, independent of the selected query. Every transfer across
the rectangle factors between these fixed endpoint transforms through a
scaled permutation of the single physical row.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
set_option synthInstance.maxSize 2048
section
open Module
open scoped Classical

variable {ℓ f : ℕ} [Fact ℓ.Prime] {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}
variable {E : Type} [AddCommGroup E] [Module (ZMod ℓ) E] [FiniteDimensional (ZMod ℓ) E]
variable {U J : Type} [Fintype J] [Fintype U]

set_option maxHeartbeats 1000000 in
/-- The two pairs of slice charts need only agree on their physical summation
spaces. The representatives and bases on the two sides may differ. -/
theorem primeEndpoint_factor (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ) (D : ℕ)
    (B : LinearMap.BilinForm (ZMod ℓ) E) (hB : B.Nondegenerate) (hSym : B.IsSymm)
    (H : Submodule (ZMod ℓ) E)
    {v₁ v₂ w₁ w₂ : E ≃ₗ[ZMod ℓ] (ZMod ℓ) × (U → ZMod ℓ)}
    (X₁ : AuxiliarySlice v₁ H) (X₂ : AuxiliarySlice v₂ H)
    (Z₁ : AuxiliarySlice w₁ (H.orthogonalBilin B)) (Z₂ : AuxiliarySlice w₂ (H.orthogonalBilin B))
    [Fintype X₁.C] [Fintype X₂.C] [Fintype Z₁.C] [Fintype Z₂.C]
    (hv : ∀ x y, B x y = (v₁ x).1 * (v₂ y).1 + ∑ u, (v₁ x).2 u * (v₂ y).2 u)
    (hw : ∀ x y, B x y = (w₁ x).1 * (w₂ y).1 + ∑ u, (w₁ x).2 u * (w₂ y).2 u)
    (j : J) :
    ∃ mid, RealizableAtMost mid 0 ∧
      (primeCommonKernel (C := Fin f) hζ B a D).submatrix
        (primeCommonQueryChart j (primeCommonLabelMap w₁) (primeCommonLabelMap w₂))
        (primeCommonQueryChart j (primeCommonLabelMap v₁) (primeCommonLabelMap v₂)) =
      primeTargetEndpoint (f := f) (J := J) hζ a Z₁ Z₂ * mid *
        primeSourceEndpoint (f := f) (J := J) hζ a X₁ X₂ := by
  classical
  let P := H.orthogonalBilin B
  let xv := endpointLabelFinChart (C := Fin f) (J := J) X₁ X₂
  let zw := endpointLabelFinChart (C := Fin f) (J := J) Z₁ Z₂
  let cv := primeCommonQueryChart (C := Fin f) j (primeCommonLabelMap v₁) (primeCommonLabelMap v₂)
  let cw := primeCommonQueryChart (C := Fin f) j (primeCommonLabelMap w₁) (primeCommonLabelMap w₂)
  let X := cv ∘ xv
  let Z := cw ∘ zw
  let bH := (finBasis (ZMod ℓ) H).equivFun
  let bP := (finBasis (ZMod ℓ) P).equivFun
  obtain ⟨s,t,r,hs,ht,hc⟩ := exists_endpointLabelCross (f := f) B hB hSym H X₁ X₂ Z₁ Z₂ j
  have hf := primeCommonKernel_free_factor hζ B a D X Z s t
    (fun q h => endpointPairDot h q) (fun p μ => endpointPairDot μ p) r
    (endpointLabelCoordinateAux X₁ X₂ bH) (endpointLabelCoordinateAux Z₁ Z₂ bP)
    (fun v => endpointLabelDistExponent j v.1) (fun v => endpointLabelDistExponent j v.1)
    (fun i => (hs i.2).symm) (fun o => (ht o.2).symm)
    (endpointLabelCoordinateChart_self X₁ X₂ bH j B hv)
    (endpointLabelCoordinateChart_self Z₁ Z₂ bP j B hw) hc
  let e := (↑(a⁻¹) : ZMod ℓ)
  let weight := fun (o : PrimeCommonPair ℓ f (finrank (ZMod ℓ) P) ×
      EndpointLabelResidualIndex (Fin f) J (ZMod ℓ) Z₁.C Z₂.C) =>
    let u := s.symm (o.1, (t o.2).2)
    (⅟(ℓ : K)) ^ (Fintype.card (Fin f) * D) * digitPhase hζ
      (e * (r u o.2 - endpointLabelDistExponent j u.1 - endpointLabelDistExponent j o.2.1))
  let mid := endpointBridge s t weight
  refine ⟨Matrix.reindex zw xv mid, (endpointBridge_realizable s t weight).reindex zw xv, ?_⟩
  apply endpointFactor_reindex xv zw
  extract_lets e₁ F₁ G₁ w₁ A₁ C₁ at hf
  convert! hf using 1
  all_goals try with_reducible_and_instances rfl
  congr! 3
  ext i j
  by_cases he : i = j
  · subst i
    simp only [Matrix.diagonal_apply_eq]
    rfl
  · simp [he]

namespace BitRoutingGeometry

variable {L b m : ℕ} (G : BitRoutingGeometry ℓ L b)
/-- Across every pair of incident labels of a free rectangle, the j-th query
can reuse the same physical source and destination transforms. -/
theorem free_endpoint_factor (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ)
    (R : BitRectangle L b) (hd : ¬ℓ ∣ bitCutDistance R.1)
    {v w : BitLabel L b} (hv : v ∈ bitSources R) (hw : w ∈ bitTargets R) (j : Fin m) :
    ∃ mid, RealizableAtMost mid 0 ∧ G.transfer hζ f a j w v =
      primeTargetEndpoint (f := f) (J := Fin m) hζ a (G.targetSlice R hw false) (G.targetSlice R hw true) *
        mid * primeSourceEndpoint (f := f) (J := Fin m) hζ a
          (G.sourceSlice R hd hv false) (G.sourceSlice R hd hv true) := by
  have aux := primeEndpoint_factor (U := Fin (G.D-1)) (f := f) (J := Fin m)
    (v₁ := G.halfChart v false) (v₂ := G.halfChart v true)
    (w₁ := G.halfChart w false) (w₂ := G.halfChart w true)
    hζ a G.D G.form G.nondegenerate G.symm (G.targetSpan R)
    (G.sourceSlice R hd hv false) (G.sourceSlice R hd hv true) (G.targetSlice R hw false)
    (G.targetSlice R hw true) (G.labelCharts v).pair (G.labelCharts w).pair j
  obtain ⟨mid, hc, he⟩ := aux
  refine ⟨mid, hc, ?_⟩
  rw [transfer, queryChart, queryChart]
  simp only [halfChart, Bool.false_eq_true, ite_false, if_false, ite_true, if_true] at he
  rw [he]
  ext o i
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr ?_ ?_
  · ext k
    simp
  · intro k _
    apply congrArg (· * _)
    apply Finset.sum_congr ?_ ?_
    · ext l
      simp
    · intro l _
      rfl

end BitRoutingGeometry
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectangleFreeCompiler
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.instNontrivialPrimeCoefficientRingOfFactPrime
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the free part of an ordinary routed pencil

A free rectangle uses one transform at each incident label and clock row.
The same transforms serve all distinguished slots of the query.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open scoped Classical

private theorem freeRectangle_uniform {K : Type*} [CommSemiring K] {ℓ : ℕ} {ζ : K}
    {L W J : Type} [Fintype L] [Fintype W] [Fintype J]
    (X : ℕ → Type) [∀ f, Fintype (X f)] (F : ℕ → ℕ)
    (S T : Set L) (z : K) (B : J → Matrix W W K)
    (H : (f : ℕ) → J → L → L → Matrix (X f) (X f) K)
    (post : (f : ℕ) → T → Matrix (X f) (X f) K)
    (pre : (f : ℕ) → S → Matrix (X f) (X f) K)
    (co ci D : ℕ) (ho : co ≤ D) (hi : ci ≤ D)
    (hpost : ∀ f t, PrimeTemplateProgram ℓ f (F f) ζ (post f t) 0 co)
    (hpre : ∀ f s, PrimeTemplateProgram ℓ f (F f) ζ (pre f s) 0 ci)
    (hfac : ∀ f j (t : T) (s : S), ∃ M : Matrix (X f) (X f) K,
      RealizableAtMost M 0 ∧ H f j t s = post f t * M * pre f s) :
    LinearRowTemplate ℓ F ζ X
      (fun f => routedRectangleMatrix S T z (∑ j, routedPencilTerm (B j) (H f j)))
      (Fintype.card W * (Fintype.card T + Fintype.card S) * D) := by
  refine ⟨freeRectangleOverhead (Fintype.card S) (Fintype.card T) (Fintype.card W)
    (Fintype.card J) 0 0 0, fun f _ => ?_⟩
  choose M hm hM using hfac f
  have p := routedFreeRectangle_program S T z B (H f) (post f) M (pre f) hM 0 0 0
    (hpost f) (fun _ => Nat.zero_le _) (fun j t s => by simpa using hm j t s)
    (hpre f) (fun _ => Nat.zero_le _)
  obtain ⟨n, hn, prog⟩ := p
  refine ⟨n, hn, _, ?_, prog⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.mul_assoc, Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ ho) (Nat.mul_le_mul_left _ hi))

namespace BitRoutingGeometry

variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)
variable {K : Type*} {W : Type} [CommRing K] [Invertible (ℓ : K)] {ζ : K}

private theorem freeRectangle_empty (hζ : IsPrimitiveRoot ζ ℓ) (R : FreeBitRectangle ℓ L b)
    (z : K) (B : Fin 0 → Matrix W W K) (a : (ZMod ℓ)ˣ) (n : ℕ) :
    LinearRowTemplate ℓ (G.axisFibers 0) ζ (G.RowAddress 0)
      (fun f => routedRectangleMatrix (bitSources R.val) (bitTargets R.val) z
        (∑ j, routedPencilTerm (B j) (G.transfer hζ f a j))) n := by
  refine ⟨0, fun f _ => ⟨0, Nat.zero_le _, 0, Nat.zero_le _, .localCircuit ?_⟩⟩
  exact ⟨0, le_rfl, ⟨.nil, fun _ => .zero⟩, by
    ext o i
    simp [Circuit.matrix, Circuit.eval, Readout.eval, routedRectangleMatrix]⟩

/-- Share the two physical endpoint programs across all distinguished slots of a free rectangle. -/
theorem freeRectangle_template [Fintype W] {m : ℕ} (hζ : IsPrimitiveRoot ζ ℓ)
    (R : FreeBitRectangle ℓ L b) (z : K) (B : Fin m → Matrix W W K) (a : (ZMod ℓ)ˣ) :
    LinearRowTemplate ℓ (G.axisFibers m) ζ (G.RowAddress m)
      (fun f => routedRectangleMatrix (bitSources R.val) (bitTargets R.val) z
        (∑ j, routedPencilTerm (B j) (G.transfer hζ f a j)))
      (Fintype.card W * (Fintype.card (bitTargets R.val) + Fintype.card (bitSources R.val)) *
        (2 * G.D)) := by
  by_cases hm : m = 0
  · subst m
    exact G.freeRectangle_empty hζ R z B a _
  let post (f : ℕ) (t : bitTargets R.val) := primeTargetEndpoint (J := Fin m) (f := f) hζ a
    (G.targetSlice R.val t.property false) (G.targetSlice R.val t.property true)
  let pre (f : ℕ) (s : bitSources R.val) := primeSourceEndpoint (J := Fin m) (f := f) hζ a
    (G.sourceSlice R.val R.property s.property false) (G.sourceSlice R.val R.property s.property true)
  have hd := G.dim_pos
  have hA : 0 < 2 * (Fintype.card (Fin m) + Fintype.card (Fin (G.D - 1))) := by simp; omega
  have hdim : m + (G.D - 1) = m + G.D - 1 := by omega
  have hr (H : Submodule (ZMod ℓ) G.Space) : Module.finrank (ZMod ℓ) H ≤ G.D := by
    simpa using H.finrank_le
  apply freeRectangle_uniform (G.RowAddress m) (G.axisFibers m) _ _ z B
    (fun f j => G.transfer hζ f a j) post pre
    (2 * Module.finrank (ZMod ℓ) ((G.targetSpan R.val).orthogonalBilin G.form))
    (2 * Module.finrank (ZMod ℓ) (G.targetSpan R.val)) (2 * G.D)
    (Nat.mul_le_mul_left 2 (hr _)) (Nat.mul_le_mul_left 2 (hr _))
  · intro f t
    simpa only [axisFibers, Fintype.card_fin, hdim] using primeTargetEndpoint_program
      (J := Fin m) (f := f) hζ a
      (G.targetSlice R.val t.property false) (G.targetSlice R.val t.property true) hA
  · intro f s
    simpa only [axisFibers, Fintype.card_fin, hdim] using primeSourceEndpoint_program
      (J := Fin m) (f := f) hζ a
      (G.sourceSlice R.val R.property s.property false) (G.sourceSlice R.val R.property s.property true) hA
  · intro f j t s
    exact G.free_endpoint_factor (f := f) hζ a R.val R.property s.property t.property j

end BitRoutingGeometry
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedConstant
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The routed pencil in Hermite row coordinates

The constant term mixes only clock rows. Adding the weighted query terms
gives the ordinary pencil stage on the work space whose coordinate is a
label together with a digit array.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical
open Matrix

variable {K : Type*} [CommSemiring K]
variable {L W X A J : Type}

/-- The constant coefficient of a pencil requires no Fourier calls. -/
theorem routedConstant_template [Fintype L] [Fintype W] [Fintype X] {ℓ f F : ℕ} {ζ : K}
    (B : Matrix W W K) :
    PrimeTemplateProgram ℓ f F ζ (routedConstantMatrix (L := L) (X := X) B)
      (Fintype.card L * Fintype.card W ^ 2 * Fintype.card X) 0 := by
  let e := (Equiv.prodAssoc W L X).symm.trans
    ((Equiv.prodComm W L).prodCongr (Equiv.refl X))
  apply PrimeTemplateProgram.localCircuit
  convert ((realizableAtMost_card_mul_card B).blockDiagonal (L × X)).reindex e e using 1
  · ext ⟨⟨l,w⟩,x⟩ ⟨⟨l',w'⟩,x'⟩
    simp [routedConstantMatrix, e, Matrix.reindex_apply, Matrix.blockDiagonal_apply, ite_and]
  · rw [Fintype.card_prod]
    ring

variable [Fintype L] [Fintype W] [Fintype X] [Fintype A] [Fintype J]

/-- The matrix of a completed pencil first mixes the rows for each
coefficient and then applies its query on the array at the given label. -/
theorem routedPencilMatrix_mulVec (B₀ : Matrix W W K) (B : A → J → Matrix W W K)
    (Q : A → J → Matrix X X K) (v : W × (L × X) → K) (w : W) (l : L) (x : X) :
    (Matrix.reindex (routedRowEquiv L W X) (routedRowEquiv L W X)
      (routedPencilMatrix B₀ B Q)).mulVec v (w,l,x) =
    (B₀ *ᵥ fun i => v (i,l,x)) w +
      ∑ a, ∑ j, (Q a j *ᵥ (fun y => (B a j *ᵥ fun i => v (i,l,y)) w)) x := by
  have hEntry (w' : W) (l' : L) (y : X) :
      Matrix.reindex (routedRowEquiv L W X) (routedRowEquiv L W X)
        (routedPencilMatrix B₀ B Q) (w,l,x) (w',l',y) =
      if l = l' then (if x = y then B₀ w w' else 0) +
        ∑ a, ∑ j, B a j w w' * Q a j x y else 0 := rfl
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hEntry, ite_mul, Finset.sum_ite_irrel,
    add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Reindexing the completed transfer gives a realization on Hermite work
rows with exactly the same gate budget. -/
theorem realizesRows_routedPencilMatrix (B₀ : Matrix W W K) (B : A → J → Matrix W W K)
    (Q : A → J → Matrix X X K) {n : ℕ}
    (hc : RealizableAtMost (routedPencilMatrix (L := L) B₀ B Q) n) :
    RealizesRows (fun (v : W → L × X → K) w p =>
      (B₀ *ᵥ fun i => v i p) w +
        ∑ a, ∑ j, (Q a j *ᵥ fun y => (B a j *ᵥ fun i => v i (p.1,y)) w) p.2) n := by
  refine ⟨_, hc.reindex (routedRowEquiv L W X) (routedRowEquiv L W X), fun v => ?_⟩
  funext ⟨w,l,x⟩
  exact routedPencilMatrix_mulVec B₀ B Q v w l x

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectanglePencilAction
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Action of the routed pencil on independent clock rows

Embed each shift's coefficient matrix into the clock-row bank. After
rectangle cancellation every label carries a separate copy of each query
power. Their weighted sum is precisely the ordinary pencil stage.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix
open scoped Classical

variable {ℓ m b h : ℕ} {K : Type*} [CommRing K]

theorem routedClockMatrix_mulVec [NeZero ℓ]
    (A : (Fin m → ZMod ℓ) → Matrix (Fin h → Fin b) (Fin h → Fin b) K)
    (x : Fin (ℓ^m * b^h) → K) (u : Fin (ℓ^m * b^h)) :
    (routedClockMatrix A *ᵥ x) u =
      let e := clockShiftRowEquivFin ℓ m b h
      let r := e.symm u
      ∑ v, A r.1 r.2 v * x (e (r.1, v)) := by
  let e := clockShiftRowEquivFin ℓ m b h
  change (∑ i, routedClockMatrix A u i * x i) = _
  rw [← e.sum_comp]
  simp [e, Fintype.sum_prod_type, routedClockMatrix, ite_mul]

private theorem sum_units_eq_sum_erase_zero [Fact ℓ.Prime] {V : Type*} [AddCommMonoid V]
    (f : ZMod ℓ → V) :
    (∑ a : (ZMod ℓ)ˣ, f a) = ∑ a ∈ (Finset.univ : Finset (ZMod ℓ)).erase 0, f a := by
  let e : (ZMod ℓ)ˣ ≃ ↥((Finset.univ : Finset (ZMod ℓ)).erase 0) :=
    unitsEquivNeZero.trans (Equiv.subtypeEquivRight fun _ => by simp)
  exact (e.sum_comp (fun a => f a.val)).trans (Finset.sum_coe_sort _ f)

private theorem primeLabelMap_apply_pow {L X : Type} (Q : Module.End K (X → K))
    (n : ℕ) (v : L × X → K) (l : L) (x : X) :
    ((primeLabelMap (fun _ : L => Q))^n) v (l,x) = (Q^n) (fun y => v (l,y)) x := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    rfl

variable {L X : Type} [Fintype X] [Fact ℓ.Prime]
variable (Q : Fin m → Module.End K (X → K))
variable (A₀ : (Fin m → ZMod ℓ) → Matrix (Fin h → Fin b) (Fin h → Fin b) K)
variable (A : (Fin m → ZMod ℓ) → Fin m → ZMod ℓ → Matrix (Fin h → Fin b) (Fin h → Fin b) K)

/-- The action of the cancelled label blocks is the actual clock pencil on the
whole label bank. The matrices `H` can be obtained in any paired coordinate charts. -/
theorem routedQueryPencilStage_action
    (H : (ZMod ℓ)ˣ → Fin m → Matrix X X K)
    (hH : ∀ (a : (ZMod ℓ)ˣ) j, H a j = ((Q j) ^ (a : ZMod ℓ).val).toMatrix')
    (x : Fin (ℓ^m * b^h) → L × X → K) (i : Fin (ℓ^m * b^h)) (p : L × X) :
    (routedClockMatrix A₀ *ᵥ (fun k => x k p)) i +
      (∑ a : (ZMod ℓ)ˣ, ∑ j, (H a j *ᵥ fun y =>
        (routedClockMatrix (fun β => A β j a) *ᵥ fun k => x k (p.1,y)) i) p.2) =
    queryPencilStage (fun j => primeLabelMap (fun _ : L => Q j)) A₀ A x i p := by
  rcases p with ⟨l,y⟩
  simp only [queryPencilStage, Pi.add_apply, Finset.sum_apply, primeLabelMap_apply_pow,
    Pi.smul_apply, smul_eq_mul, routedClockMatrix_mulVec, hH, LinearMap.toMatrix'_mulVec]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← sum_units_eq_sum_erase_zero]

/-- A circuit for the routed matrix supplies the pencil stage needed by the
Hermite repair with the same gate count, on arbitrary independent labeled rows. -/
theorem realizesRows_routedQueryPencilStage [Fintype L]
    (H : (ZMod ℓ)ˣ → Fin m → Matrix X X K)
    (hH : ∀ (a : (ZMod ℓ)ˣ) j, H a j = ((Q j) ^ (a : ZMod ℓ).val).toMatrix') {n : ℕ}
    (hc : RealizableAtMost (routedPencilMatrix (L := L) (routedClockMatrix A₀)
      (fun (a : (ZMod ℓ)ˣ) j => routedClockMatrix (fun β => A β j a)) H) n) :
    RealizesRows (queryPencilStage (fun j => primeLabelMap (fun _ : L => Q j)) A₀ A) n := by
  simpa only [routedQueryPencilStage_action Q A₀ A H hH] using
    realizesRows_routedPencilMatrix (routedClockMatrix A₀)
      (fun (a : (ZMod ℓ)ˣ) j => routedClockMatrix (fun β => A β j a)) H hc

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedCancellation
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cancellation of off-label transfers in the routed pencil

For fixed source and destination, all incident rectangles carry the same
cross-label operator. Their weights therefore multiply that operator by
the corresponding entry of the identity. Summation over the queries can
take place inside a free rectangle.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical

variable {K : Type*} [CommSemiring K] {L W X C U J : Type}

/-- A weighted resolution of the identity cancels off-label transfers, even
when the block for each ordered pair of labels is different. The uncharged
rectangles sum over the complete pencil at once. -/
theorem routedPencil_cancellation [Fintype C] [Fintype U] [Fintype J]
    (cs ct : C → Set L) (fs ft : U → Set L) (cw : C → K) (fw : U → K)
    (hid : ∀ v w : L,
      (∑ r, if v ∈ cs r ∧ w ∈ ct r then cw r else 0) +
      (∑ r, if v ∈ fs r ∧ w ∈ ft r then fw r else 0) = if v = w then 1 else 0)
    (M : J → Matrix (RoutedRegister L W X) (RoutedRegister L W X) K) :
    (∑ r : C, ∑ j : J, routedRectangleMatrix (cs r) (ct r) (cw r) (M j)) +
      (∑ r : U, routedRectangleMatrix (fs r) (ft r) (fw r) (∑ j, M j)) =
    routedLabelDiagonal (∑ j, M j) := by
  ext o i
  let g := ∑ j, M j o i
  have charged (r : C) :
      (∑ j, routedRectangleMatrix (cs r) (ct r) (cw r) (M j) o i) =
        (if i.1.1 ∈ cs r ∧ o.1.1 ∈ ct r then cw r else 0) * g := by
    by_cases h : i.1.1 ∈ cs r ∧ o.1.1 ∈ ct r <;>
      simp [routedRectangleMatrix, h, g, Finset.mul_sum]
  have free (r : U) :
      routedRectangleMatrix (fs r) (ft r) (fw r) (∑ j, M j) o i =
        (if i.1.1 ∈ fs r ∧ o.1.1 ∈ ft r then fw r else 0) * g := by
    by_cases h : i.1.1 ∈ fs r ∧ o.1.1 ∈ ft r <;>
      simp [routedRectangleMatrix, h, g, Matrix.sum_apply]
  simp only [Matrix.add_apply, Matrix.sum_apply, charged, free, ← Finset.sum_mul, ← add_mul, hid]
  by_cases h : i.1.1 = o.1.1 <;> simp [routedLabelDiagonal, h, g, Matrix.sum_apply]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedAssembly
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Combining the constant, charged, and free parts of a pencil -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {K : Type*} [CommSemiring K]
variable {L W X A J C U : Type} [Fintype A] [Fintype J] [Fintype C] [Fintype U]

/-- Every copy receives its own query pencil on its own inputs. -/
theorem routedPencil_assembly
    (cs ct : C → Set L) (fs ft : U → Set L) (cw : C → K) (fw : U → K)
    (hid : ∀ v w : L,
      (∑ r, if v ∈ cs r ∧ w ∈ ct r then cw r else 0) +
      (∑ r, if v ∈ fs r ∧ w ∈ ft r then fw r else 0) = if v = w then 1 else 0)
    (B₀ : Matrix W W K) (B : A → J → Matrix W W K)
    (H : A → J → L → L → Matrix X X K) (Q : A → J → Matrix X X K)
    (hdiag : ∀ a j v, H a j v v = Q a j) :
    routedConstantMatrix B₀ + (∑ a, (
      (∑ r : C, ∑ j, routedRectangleMatrix (cs r) (ct r) (cw r) (routedPencilTerm (B a j) (H a j))) +
      (∑ r : U, routedRectangleMatrix (fs r) (ft r) (fw r) (∑ j, routedPencilTerm (B a j) (H a j))))) =
      routedPencilMatrix B₀ B Q := by
  simp_rw [routedPencil_cancellation cs ct fs ft cw fw hid]
  ext ⟨⟨w,t⟩,y⟩ ⟨⟨v,u⟩,x⟩
  by_cases h : v = w
  · subst w
    simp [routedConstantMatrix, routedLabelDiagonal, routedPencilMatrix, Matrix.sum_apply,
      routedPencilTerm, hdiag]
  · simp [routedConstantMatrix, routedLabelDiagonal, routedPencilMatrix, Matrix.sum_apply, h, Ne.symm h]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRoutedUniformPencil
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A uniform prime-template program for the entire routed pencil -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open scoped Classical

variable {K : Type*} [CommSemiring K] {ℓ : ℕ} {F : ℕ → ℕ} {ζ : K}
variable {X : ℕ → Type} [∀ f, Fintype (X f)]
variable {L W A C U J : Type} [Fintype L] [Fintype W] [Fintype A]
  [Fintype C] [Fintype U] [Fintype J]

/-- Summing the rectangle programs incurs linear local work, with a uniform
constant across digit lengths. Calls inside free rectangles are shared across
queries, while charged rectangles spend one batch of calls per query. -/
theorem routedPencil_uniform
    (cs ct : C → Set L) (fs ft : U → Set L) (cw : C → K) (fw : U → K)
    (hid : ∀ v w : L,
      (∑ r, if v ∈ cs r ∧ w ∈ ct r then cw r else 0) +
      (∑ r, if v ∈ fs r ∧ w ∈ ft r then fw r else 0) = if v = w then 1 else 0)
    (B₀ : Matrix W W K) (B : A → J → Matrix W W K)
    (H : (f : ℕ) → A → J → L → L → Matrix (X f) (X f) K)
    (Q : (f : ℕ) → A → J → Matrix (X f) (X f) K)
    (hdiag : ∀ f a j v, H f a j v v = Q f a j) (k : ℕ)
    (charged : ∀ a r j, LinearRowTemplate ℓ F ζ X (fun f =>
      routedRectangleMatrix (cs r) (ct r) (cw r) (routedPencilTerm (B a j) (H f a j)))
      (Fintype.card W * k))
    (free : ∀ a r, LinearRowTemplate ℓ F ζ X (fun f =>
      routedRectangleMatrix (fs r) (ft r) (fw r) (∑ j, routedPencilTerm (B a j) (H f a j)))
      (Fintype.card W * (Fintype.card (ft r) + Fintype.card (fs r)) * k)) :
    LinearRowTemplate ℓ F ζ X (fun f => routedPencilMatrix (L := L) B₀ B (Q f))
      (Fintype.card A * (Fintype.card C * Fintype.card J * Fintype.card W * k +
        Fintype.card W * (∑ r, (Fintype.card (ft r) + Fintype.card (fs r))) * k)) := by
  have cst : LinearRowTemplate ℓ F ζ X
      (fun f => routedConstantMatrix (L := L) (X := X f) B₀) 0 := by
    exact ⟨_, fun f _ => ⟨_, le_rfl, 0, le_rfl, routedConstant_template B₀⟩⟩
  have cp (a : A) := LinearRowTemplate.sum_finset Finset.univ (fun r _ =>
    LinearRowTemplate.sum_finset Finset.univ (fun j _ => charged a r j))
  have fp (a : A) := LinearRowTemplate.sum_finset Finset.univ (fun r _ => free a r)
  have total := cst.add (LinearRowTemplate.sum_finset Finset.univ (fun a _ => (cp a).add (fp a)))
  have p := total.congr fun f => routedPencil_assembly cs ct fs ft cw fw hid B₀ B (H f) (Q f) (hdiag f)
  simpa [← Finset.sum_mul, ← Finset.mul_sum, Nat.mul_assoc] using p

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeRectanglePencil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recursive cost of the labeled ordinary query pencil

A weighted identity on labels cancels the off-diagonal transfers. Compiling the
common transform once per charged rectangle and the two endpoint transforms
once per free incidence gives the per-stage call bound.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
namespace PrimeRectangleSystem
open scoped Classical

variable {K : Type*} [CommRing K] {ℓ L v m b : ℕ} [Fact ℓ.Prime] [Invertible (ℓ : K)] {ζ : K}

/-- The entire clock pencil acts on independent labeled arrays. Its local work
is uniformly linear in one row volume and its recursive calls have the stated budget. -/
theorem realizesPencil (S : PrimeRectangleSystem K ℓ L v)
    (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (p : PrimeRepairPencil ℓ m b hζ) :
    ∃ C : ℕ, ∀ f : ℕ, 0 < f → RealizesRows (primeConcreteStage hζ S p f)
      (C * Fintype.card (primeRowDigits ℓ m S.D f) +
        primePencilCalls ℓ L v m S.D (primePredictorRows ℓ m b) *
        ℓ ^ ((2 * (m + S.D - 1) - 1) * f) * complexity (primeTransform ℓ f ζ)) := by
  let G := S.geometry
  let Q (f : ℕ) (j : Fin m) := primeSpectrumQuery hζ
    (fun ω : G.RowAddress m f => primeCommonQueryExponents ω j)
  let T (f : ℕ) (a : (ZMod ℓ)ˣ) (j : Fin m) := ((Q f j) ^ (a : ZMod ℓ).val).toMatrix'
  let B (a : (ZMod ℓ)ˣ) (j : Fin m) := routedClockMatrix (fun β => p.A β j a)
  have h := routedPencil_uniform chargedEndpoint chargedEndpoint
    (fun r : FreeBitRectangle ℓ L v => bitSources r.val) (fun r => bitTargets r.val)
    S.chargedWeight S.freeWeight
    (fun v w => by
      by_cases e : v = w <;> simpa only [e, ite_true, if_true, ite_false, if_false] using S.identity v w)
    (routedClockMatrix p.A₀) B
    (fun f => G.transfer hζ f) T (fun f a j w => G.transfer_self hζ f a j w) (2 * S.D)
    (fun a r j => G.chargedRectangle_linearRowTemplate hζ r (S.chargedWeight r) (B a j) a j)
    (fun a r => G.freeRectangle_template hζ r (S.freeWeight r) (B a) a)
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun f hf => ?_⟩
  obtain ⟨c, hc, t, ht, program⟩ := hC f hf
  have hcalls : t ≤ primePencilCalls ℓ L v m S.D (primePredictorRows ℓ m b) := by
    apply ht.trans
    simpa only [Fintype.card_fin, primePredictorRows] using
      primePencilCalls_bound ℓ L v m S.D (primePredictorRows ℓ m b)
  apply realizesRows_routedQueryPencilStage (Q f) p.A₀ p.A (T f) (fun a j => by
    ext x y
    exact BitRoutingGeometry.toMatrixEntry_congr _ _ _ _ _ _ _)
  obtain ⟨n, hn, circ, hmat⟩ := program.compile
  exact ⟨n, hn.trans (Nat.add_le_add hc
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcalls))), circ, hmat⟩

end PrimeRectangleSystem
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier circuits on tensor powers of a fixed prime radix -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

universe u

/-- The rectangle system implements each ordinary prediction stage and Hermite
repair turns the routed stages into a full batch of independent transforms. -/
theorem primeRepairedBatches (ℓ : ℕ) [Fact ℓ.Prime] : PrimeRepairedBatches.{u} ℓ := by
  intro K _ _ _ L v m S ζ hζ _ p ρ hρ hm hcong
  exact primeKernelBatch_of_compiledStage S hζ p ρ hρ hm hcong (S.realizesPencil hζ p)

/-- Prime Fourier tensor powers have linear volume times `(1+k)^θ` circuit
size for every `θ > 1/2`, uniformly over all specializations of their integral
cyclotomic coefficients and all numbers of digits. -/
theorem uniformPrimeKernelBound (ℓ : ℕ) [Fact ℓ.Prime] {θ : ℝ} (hθ : 1/2 < θ) :
    UniformPrimeKernelBound.{u} ℓ θ :=
  uniformPrimeKernelBound_of_repairedBatches hθ (primeRepairedBatches ℓ)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedTernaryTensors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Heterogeneous tensors from the ternary kernel protecting two -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

/-- The ternary tensor compiler works for all integral factors of width
between four and the prescribed bound. The output constant is independent
of the entries and the number of factors. -/
theorem integerImageGridTensorEstimate_protected_ninth {d : ℕ} {β C : ℝ}
    (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hc : ∀ k : ℕ, (complexity (primeTransform 3 k
      ((AdjoinRoot.root (cyclotomic 9 (protectedRationals {2})))^3)) : ℝ) ≤
      C * (3 : ℝ)^k * (1+(k : ℝ))^β) :
    IntegerImageGridTensorEstimate (ProtectedCyclotomic {2} 9) 4 d β
      (((28 * (4 * d^2) + 1 : ℕ) : ℝ) * C) := by
  let E := ProtectedCyclotomic {2} 9
  let a : E := AdjoinRoot.root (cyclotomic 9 (protectedRationals {2}))
  let := protectedCyclotomic_isDomain {2} 9 (by decide)
  have ha : IsPrimitiveRoot a 9 := protectedCyclotomic_primitive {2} 9 (by decide)
  have h3 : IsUnit (3 : E) := by
    simpa using protectedCyclotomic_isUnit (L := {2}) 9 (d := 3) (by decide)
      (by simpa using (by decide : Nat.Coprime 2 3))
  have h9 : IsUnit (9 : E) := by convert h3.pow 2 using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
  have hu : IsUnit (a^3 - 1) := by
    simpa only [neg_sub] using (newtonFactor_isUnit ha (by simpa using h9)
      (by decide : 0 < 3) (by decide : 3 < 9)).neg
  have hζ : (a^3)^2 + a^3 + 1 = 0 := by
    apply hu.mul_left_cancel
    linear_combination ha.pow_eq_one
  apply integerImageGridTensorEstimate_of_unit_words (P := {2}) (t := 28) (p := 3)
    (ζ := a^3) (by simp [Nat.prime_two]) exists_unit_split_protected_ninth_at_two _ hβ hC
    (by simpa using hc)
  intro m hm _ T hc
  obtain ⟨c, h⟩ := hc
  have hw := (ringTernaryWord_unitShear (a^3) a hζ h3 ha.pow_eq_one hu c).kernelWord
  change KernelWord 3 (a^3) 28 (Matrix.transvection T.i T.j T.c)
  rw [← h]
  exact hw.transvection_of_card_le (by decide) T.hij (by simpa using (show 3 ≤ m by omega))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralTensorTheorem
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.instNontrivialPrimeCoefficientRingOfFactPrime
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded-width integral tensor products from protected Fourier kernels

The two Fourier estimates suffice for all square local factors. Their ranks,
entries, and dimensions may vary, and the integer circuit works on every
abelian group, with each integer scaling or addition charged separately.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

/-- The circuit-size estimate preceding expansion into charged group operations. -/
theorem boundedGridTensorEstimate_of_protectedKernels {β B T : ℝ} (hβ : 0 ≤ β)
    (hB : 0 ≤ B) (hT : 0 ≤ T)
    (ternary : ∀ j : ℕ, (complexity (primeTransform 3 j
      ((AdjoinRoot.root (cyclotomic 9 (protectedRationals {2})))^3)) : ℝ) ≤
        T * (3 : ℝ)^j * (1+j : ℝ)^β)
    (binary : ∀ L : Finset ℕ, (∀ l ∈ L, Nat.Prime l) → (∀ l ∈ L, Odd l) →
      ∀ j : ℕ, (complexity (primeTransform 2 j (-1 : ProtectedCyclotomic L 8)) : ℝ) ≤
        B * (2 : ℝ)^j * (1+j : ℝ)^β) (d : ℕ) (hd : 2 ≤ d) :
    ∃ C > (0 : ℝ), BoundedGridTensorEstimate ℤ 2 d β C := by
  have ht := integerImageGridTensorEstimate_protected_ninth (d := d^2) hβ hT ternary
  have hb (L : Finset ℕ) (hL : ∀ l ∈ L, Nat.Prime l) (ho : ∀ l ∈ L, Odd l) :=
    protectedBinary_integerImageGridTensorEstimate (hi := d^2) hL ho (by decide : 2 ≤ 4)
      hβ hB (binary L hL ho)
  have H := integralTensorEstimate_of_protectedPairs hd hβ (by positivity) (by positivity) ht hb
  exact ⟨_, by positivity, H⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_UniformKernelBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying the uniform prime kernels to integral tensors

The binary and ternary cyclotomic sums specialize to the protected eighth-
and ninth-root extensions. Their respective bounds may have different constants.
Taking every local factor equal to the binary shear yields the Fourier input.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

/-- Uniform prime Fourier estimates imply the integral estimate for every
bounded width, without any restriction on coefficients or ranks. -/
theorem boundedGridTensorEstimate_of_uniformKernels {β : ℝ} (hβ : 0 ≤ β)
    (hb : UniformPrimeKernelBound.{0} 2 β) (ht : UniformPrimeKernelBound.{0} 3 β)
    (d : ℕ) (hd : 2 ≤ d) : ∃ C > (0 : ℝ), BoundedGridTensorEstimate ℤ 2 d β C := by
  obtain ⟨B, hB, H₂⟩ := hb
  obtain ⟨T, hT, H₃⟩ := ht
  apply boundedGridTensorEstimate_of_protectedKernels hβ hB.le hT.le _ _ d hd
  · let E := ProtectedCyclotomic {2} 9
    let : IsDomain E := protectedCyclotomic_isDomain {2} 9 (by decide)
    let a : E := AdjoinRoot.root (cyclotomic 9 (protectedRationals {2}))
    have h3 : IsUnit (3 : E) := protectedCyclotomic_isUnit 9 (d := 3) (by decide) (by norm_num)
    have hζ : IsPrimitiveRoot (a^3) 3 := IsPrimitiveRoot.pow (by decide : 0 < 9)
      (protectedCyclotomic_primitive {2} 9 (by decide)) (by decide : 9 = 3*3)
    simpa using H₃ E (by simpa using h3) (a^3) (hζ.geom_sum_eq_zero (by decide))
  · intro L _ ho
    let E := ProtectedCyclotomic L 8
    have h2 : IsUnit (2 : E) := protectedCyclotomic_isUnit 8 (d := 2) (by decide)
      (fun l hl => Nat.coprime_two_right.mpr (ho l hl))
    simpa using H₂ E (by simpa using h2) (-1) (by norm_num [Finset.sum_range_succ])

/-- The tensor theorem on local width two computes the exact integral shear
used by the finite abelian Fourier upper bound. -/
theorem BoundedGridTensorEstimate.integralShearBound {β C : ℝ}
    (h : BoundedGridTensorEstimate ℤ 2 2 β C) : IntegralShearBound β C := by
  intro j
  let M := gridTensor (fun _ : Fin j => unitShear ℤ)
  obtain ⟨s, hs, p, hp⟩ := realizableAtMost_complexity M
  refine ⟨s, p, hp, (Nat.cast_le (α := ℝ) |>.mpr hs).trans ?_⟩
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    using h j (fun _ => 2) (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => unitShear ℤ)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralTensorBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integral tensor products of bounded-width local matrices

Companion Theorem 11.1 and its binary shear specialization, obtained by
running the prime Fourier construction over its two integral coefficient rings.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Uniform gate bound for every list of integral square factors of widths
between two and `d`, independent of their entries and ranks. -/
theorem boundedGridTensorEstimate (d : ℕ) (hd : 2 ≤ d) {β : ℝ} (hβ : 1/2 < β) :
    ∃ C > (0 : ℝ), BoundedGridTensorEstimate ℤ 2 d β C :=
  boundedGridTensorEstimate_of_uniformKernels (by linarith) (uniformPrimeKernelBound 2 hβ)
    (uniformPrimeKernelBound 3 hβ) d hd

/-- The integral tensor shear estimate used by the Fourier grid algorithm. -/
theorem integralShearBound_oai {β : ℝ} (hβ : 1/2 < β) : ∃ C > (0 : ℝ), IntegralShearBound β C := by
  obtain ⟨C, hC, H⟩ := boundedGridTensorEstimate 2 le_rfl hβ
  exact ⟨C, hC, H.integralShearBound⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

theorem solution : type_of% @OAI.LinearAlgebra.FiniteFourier.integralShearBound_oai := @OAI.LinearAlgebra.FiniteFourier.integralShearBound_oai
