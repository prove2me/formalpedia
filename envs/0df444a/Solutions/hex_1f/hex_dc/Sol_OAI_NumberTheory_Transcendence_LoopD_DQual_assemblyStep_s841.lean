-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.DQual.assemblyStep_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:28:10.21274+00:00
-- url     : https://prove2.me/submissions/a7f2267d-7be8-4f83-8d04-eadd4e578305

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_e4.hex_e9.Def_OAIQ841OZ004
import Definitions.hex_b6.hex_5f.Def_OAIQ841OZ005

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Matrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix tensor operations and tensor expressions

Low-level API over arbitrary commutative rings. Column vectors.
* `FI` bundles finite index types.
* `glSum`, `glTens`, `glDual`: blocks, Kronecker product, contragredient,
  bundled as group morphisms.
* `TensorExpr`: formal +,⊗,dual expressions in a generator and the tensor unit.
  `TensorExpr.eval` on invertible matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker TensorProduct

section linear

variable {m n R S : Type*} [CommRing R] [CommRing S]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

lemma map_glTens (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glTens (x, y)) =
      glTens (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  exact map_mul σ _ _

lemma map_glDual (σ : R →+* S) (x : GL n R) :
    GeneralLinearGroup.map σ (glDual x) = glDual (GeneralLinearGroup.map σ x) :=
  rfl

end linear

/-! ## Column vectors and the usual direct sum, tensor product and dual

We give the correspondence also on general rectangular matrices (not just GL).
-/

end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Groups_RSys_Block
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite direct sums, and continuity of matrix tensor operations
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {ι : Type*} {d : ι → Type*}
variable [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]
variable {R S : Type*} [CommRing R] [CommRing S]

section Copies

variable (J : Type*) [DecidableEq J] [Fintype J]

lemma glCopies_val (x : GL ι R) :
    (glCopies J x).val = kronecker 1 x.val := rfl

lemma glCopies_val_apply (x : GL ι R) (ij kl : J × ι) :
    (glCopies J x).val ij kl = if ij.1 = kl.1 then x.val ij.2 kl.2 else 0 := by
  simp [glCopies_val, one_apply]

lemma map_glCopies (σ : R →+* S) (x : GL ι R) :
    GeneralLinearGroup.map σ (glCopies J x) =
      glCopies J (GeneralLinearGroup.map σ x) := by
  simpa [glCopies] using map_glTens σ (1 : GL J R) x

end Copies
end OAI.NumberTheory.Transcendence.Groups
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Torsion_ZHat
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Profinite integers

We use the product of the p-adic integers, with its product topology.
Here we develop its reduction maps and their inverse-limit property.
Also records our name `QZ` for rational numbers mod 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace ZHat
open Function Topology Filter

section Mod
variable (m : ℕ) [NeZero m]

lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp

lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]

lemma dvd_sub_mod_val (x : ZHat) : (m : ZHat) ∣ x - (mod m x).val := by
  rw [← mod_eq]
  simp

lemma eq_mod (f : ZHat →+* ZMod m) : f = mod m := by
  ext x
  simpa [sub_eq_zero] using map_dvd f (dvd_sub_mod_val m x)

end Mod

lemma cast_mod {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : ZHat) :
    (mod n x).cast = mod m x := by
  exact DFunLike.congr_fun (eq_mod _ ((ZMod.castHom h (ZMod m)).comp (mod n))) _

lemma mod_prime_pow (p : Nat.Primes) (k : ℕ) (x : ZHat) :
    mod (p.val ^ k) x = PadicInt.toZModPow k (x p) :=
  DFunLike.congr_fun (eq_mod _ ((PadicInt.toZModPow k).comp (proj p))).symm _

end ZHat
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Kalman_Exact
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From rigidity to exact relation stability

For an integral vector with zero evaluation, rigidity forces every small
lift of every multiple of a Galois translate (modulo the primary level) to
have zero evaluation too. Pigeonholing, then p-adic separation in a finite
module, implies exact vanishing on the Galois translate.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman

open Matrix Filter Arith

variable {ι : Type} [Fintype ι]

/-- Simultaneous short lift of a multiple, with a bound on the multiplier. -/
lemma short {q d : ℕ} [NeZero q] (hd : 0 < d) (a : ι → ZMod q) :
    ∃ m : ℕ, 0 < m ∧ m ≤ d ^ Fintype.card ι ∧
      ∃ v : ι → ℤ, (∀ i, ‖v i‖ * d ≤ (q:ℝ)) ∧ (fun i => (v i : ZMod q)) = m • a := by
  classical
  let color (z : ZMod q) : Fin d :=
    ⟨(d * z.val) / q, (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
      (Nat.mul_lt_mul_of_pos_left z.val_lt hd)⟩
  have close {x y} (h : color x = color y) :
      ‖(x.val : ℤ) - y.val‖ * d ≤ (q:ℝ) := by
    have hdiv : (d * x.val) / q = (d * y.val) / q := congrArg Fin.val h
    rw [Int.norm_eq_abs, mul_comm, ← abs_of_nonneg (a := (d:ℝ)) (by positivity),
      ← abs_mul]
    have h₁ := Nat.mod_add_div (d * x.val) q
    rw [hdiv] at h₁
    have h₂ := Nat.mod_add_div (d * y.val) q
    have hx := Nat.mod_lt (d * x.val) (NeZero.pos q)
    have hy := Nat.mod_lt (d * y.val) (NeZero.pos q)
    have : |(d:ℤ) * ((x.val : ℤ) - y.val)| ≤ q := by
      rw [mul_sub, ← Int.natCast_mul, ← Int.natCast_mul, abs_le]
      omega
    exact_mod_cast this
  let f (t : Fin (d ^ Fintype.card ι + 1)) (i : ι) := color (t.val • a i)
  obtain ⟨x, y, lt, eq⟩ : ∃ x y, x < y ∧ f x = f y := by
    obtain ⟨x, y, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    exact (lt_or_gt_of_ne ne).elim (fun h => ⟨x, y, h, eq⟩) (fun h => ⟨y, x, h, eq.symm⟩)
  refine ⟨y.val - x.val, by omega, by omega,
    fun i => (y.val • a i).val - ((x.val • a i).val:ℤ),
    fun i => close (congrFun eq.symm i), ?_⟩
  rw [sub_nsmul _ (show x.val ≤ y.val from lt.le)]
  ext
  simp [sub_eq_add_neg]

/-- Krull separation applied to multiples of an input.

We work in the image of an evaluation map on the p-adic lattice.
If a small multiple m of a value is divisible there by p^N, lose
at most log base p of m digits by cancelling m. The resulting
divisibility of the original value suffices for separation. -/
lemma vanishes {p : ℕ} [Fact p.Prime] [Module ℤ_[p] ℂ]
    (a : ι → ℤ_[p]) (t : (ι → ℤ_[p]) →ₗ[ℤ_[p]] ℂ)
    (h : ∀ k : ℕ, ∃ N ≥ k, ∃ m : ℕ, 0 < m ∧ m < p^(N-k) ∧ ∃ v,
      t v = 0 ∧ ∀ i, PadicInt.toZModPow N (v i) = m • PadicInt.toZModPow N (a i)) :
    t a = 0 := by
  let I := IsLocalRing.maximalIdeal ℤ_[p]
  have hp : (p : ℤ_[p]) ∈ I := by
    rw [show I = _ from PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  suffices hmem : t.rangeRestrict a ∈ ⨅ k : ℕ, I ^ k • (⊤ : Submodule ℤ_[p] t.range) by
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I (Ideal.IsPrime.ne_top inferInstance),
      Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  rw [Submodule.mem_iInf]
  intro k
  obtain ⟨N, hN, m, hm, hm', v, hv, eq⟩ := h k
  have hmdiv : (m : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (N-k) := by
    apply (ValuationRing.dvd_total _ _).resolve_right
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_natCast, ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.le_of_dvd hm d).not_gt hm'
  obtain ⟨r, hr⟩ := hmdiv
  have hdiv (i) : (p : ℤ_[p]) ^ N ∣ (m • a - v) i := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      Pi.sub_apply, Pi.smul_apply, map_sub, map_nsmul, eq, sub_self]
  choose b hb using hdiv
  have hb' : t (m • a - v) = t (((p : ℤ_[p]) ^ N) • b) := congrArg t (funext hb)
  rw [map_sub, map_nsmul, hv, sub_zero, map_smul] at hb'
  have he : t.rangeRestrict a = ((p : ℤ_[p]) ^ k) • (r • t.rangeRestrict b) := by
    apply Subtype.ext
    change t a = _ • (_ • t b)
    apply (nsmul_right_inj hm.ne').mp
    rw [hb', ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, smul_smul, mul_right_comm,
      ← hr, ← pow_add, Nat.sub_add_cancel hN]
  rw [he]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp _) Submodule.mem_top

variable [DecidableEq ι] (p : Nat.Primes) {K : IntermediateField ℚ ℂ} (P : GL ι ℂ)
    (gal : GK K →* GL ι ZHat)

local notation "post" s => MonoidHom.comp (GeneralLinearGroup.map (ZHat.mod (level s p))) gal

variable (rigid : ∀ᶠ s : ℕ in atTop, ∀ᶠ B : ℝ in atTop,
      Rigid s p K P ((GeneralLinearGroup.map (ZHat.mod (level s p))).comp gal) B)
    (f : ι → qbar) (hf : ∀ i, (f i : ℂ) ∈ K) (e : ι → ℤ)

local notation:max "probe" x:max => ((fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ x))

include rigid hf in
lemma kills_short (he : probe (fun i => (e i : ℂ)) = 0) :
    ∀ᶠ s in atTop, ∀ v : ι → ℤ,
      (∀ i, ‖v i‖ * (alphabet s : ℝ) ^ 100 ≤ level s p) →
      (fun i => (v i : ZMod (primary s p))) ∈ reachable s p K (post s) e →
      probe (fun i => (v i : ℂ)) = 0 := by
  have small : ∀ᶠ s in atTop, ∀ i, ‖e i‖ ≤ 2 ^ s := by
    exact eventually_all.mpr fun i =>
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2) |>.eventually
        (eventually_ge_atTop _)
  filter_upwards [rigid, small, eventually_ge_atTop p.val,
    eventually_ge_atTop (Fintype.card ι ^ 2), eventually_ge_atTop (Module.finrank ℚ K)]
    with s hr se sp si sk
  intro v hv reach
  by_contra nz
  -- Increase the height budget until v counts as a transverse lift.
  let z := probe (fun i => (v i : ℂ))
  obtain ⟨B, rigidB, b1, b2, b3⟩ := (hr.and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (affineHeight f)).and (eventually_ge_atTop (-Real.log ‖z‖))))).exists
  refine rigidB f e v ?_ reach
  refine ⟨si, sp, sk.trans (Nat.lt_two_pow_self.le), b1, hf, b2, se, ?_, hv, ?_⟩
  · rw [he, norm_zero]
    positivity
  · exact (Real.le_log_iff_exp_le (norm_pos_iff.mpr nz)).mp (neg_le.mp b3)

lemma room (k b : ℕ) :
    ∀ᶠ s in atTop, k ≤ digits s ∧
      (alphabet s ^ 100) ^ b < p.val ^ (digits s - k) := by
  filter_upwards [eventually_ge_atTop (k + 100*b + 2)] with s hs
  suffices h : k + s ^ 10000 * (100 * b) < digits s by
    refine ⟨(Nat.le_add_right ..).trans h.le, ?_⟩
    rw [alphabet_def, ← pow_mul, ← pow_mul]
    exact lt_of_lt_of_le
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_sub_iff_add_lt'.mpr h))
      (Nat.pow_le_pow_left p.2.two_le _)
  rw [digits_def]
  have h : 10000 + 1 ≤ (20000 : ℕ) := by decide
  generalize 10000 = a at h ⊢
  generalize 20000 = d at h ⊢
  have sp : 0 < s := by omega
  have sap : 0 < s ^ a := pow_pos sp _
  calc
    _ ≤ s ^ a * (k + 100*b) := by
      rw [mul_add]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ sap) _
    _ < s ^ a * s := Nat.mul_lt_mul_of_pos_left (by omega) sap
    _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right sp h

lemma reduced_mem (s : ℕ) (σ : GK K) :
    (fun i => ZHat.mod (primary s p)
      (((gal σ).val *ᵥ (fun i => (e i : ZHat))) i)) ∈ reachable s p K (post s) e := by
  apply Submodule.subset_span
  refine ⟨σ, ?_⟩
  have hh :
      (((post s) σ).val.map (project s p)) =
      (gal σ).val.map (ZHat.mod (primary s p)) := by
    ext i j
    exact ZHat.cast_mod (primary_dvd_level s p) _
  funext i
  beta_reduce
  rw [hh]
  rw [RingHom.map_mulVec]
  simp [Function.comp_def]

include rigid hf in
/-- Stability of the zero along a Galois orbit, if the system passes the
rigidity tests at sufficiently large scales. -/
theorem rigid_exact
    (he : (fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ))) = 0)
    (φ : ℤ_[p.val] →+* ℂ) (σ : GK K) :
    (fun i => (f i : ℂ)) ⬝ᵥ
      ((P * GeneralLinearGroup.map (φ.comp (ZHat.proj p)) (gal σ)).val *ᵥ
        (fun i => (e i : ℂ))) = 0 := by
  let y := (gal σ).val *ᵥ (fun i => (e i : ZHat))
  let a (i) := y i p
  let := φ.toAlgebra
  let t : (ι → ℤ_[p.val]) →ₗ[ℤ_[p.val]] ℂ :=
    { toFun := fun x => probe (fun i => φ (x i))
      map_add' := by
        intro x y
        rw [show (fun i => φ ((x+y) i)) = (fun i => φ (x i)) + (fun i => φ (y i)) from
          funext fun _ => map_add _ _ _, mulVec_add, dotProduct_add]
      map_smul' := by
        intro c x
        rw [show (fun i => φ ((c • x) i)) = c • (fun i => φ (x i)) from
          funext fun _ => map_mul _ _ _, mulVec_smul, dotProduct_smul]
        rfl }
  have ha :
      (GeneralLinearGroup.map (φ.comp (ZHat.proj p)) (gal σ)).val *ᵥ
        (fun i => (e i : ℂ)) = fun i => φ (a i) := by
    funext i
    change _ = φ.comp (ZHat.proj p) (((gal σ).val *ᵥ _) i)
    rw [RingHom.map_mulVec]
    simp [Function.comp_def]
  rw [Units.val_mul, ← mulVec_mulVec, ha]
  change t a = 0
  apply vanishes
  intro k
  obtain ⟨s, kill, hN, big⟩ :=
    ((kills_short p P gal rigid f hf e he).and (room p k (Fintype.card ι))).exists
  obtain ⟨m, hm, hm', v, hv, eq⟩ :=
    short (pow_pos (NeZero.pos (alphabet s)) 100) (fun i => ZHat.mod (primary s p) (y i))
  refine ⟨digits s, hN, m, hm, hm'.trans_lt big, fun i => (v i : ℤ_[p.val]), ?_, ?_⟩
  · change probe (fun i => φ (v i : ℤ_[p.val])) = 0
    simp only [map_intCast]
    apply kill
    · intro i
      have h := hv i
      rw [Nat.cast_pow] at h
      exact h.trans (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) (primary_dvd_level s p)))
    · rw [eq]
      exact Submodule.smul_of_tower_mem _ _ (reduced_mem p gal e s σ)
  · intro i
    rw [map_intCast]
    change _ = m • PadicInt.toZModPow (digits s) (y i p)
    rw [← ZHat.mod_prime_pow]
    exact congrFun eq i

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_MvPolynomial_Coefficient
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

-- `MvPolynomial.coeff` (exponent before the polynomial) is now in Mathlib.

theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m

theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m

end MvPolynomial
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.run_nil _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

variable {R S : Type*}

section

variable [CommMonoid R] [CommMonoid S]

lemma map_evalVec {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (x : σ → R) (m : Mon σ d) :
    f (evalVec d x m) = evalVec d (fun i => f (x i)) m := by
  simp only [evalVec, map_finsuppProd, map_pow]

end

open MvPolynomial

variable [CommSemiring R] [CommSemiring S]

lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl

lemma coeffVec_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have H (r : MvPolynomial σ R) (hr : r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm

variable [Finite σ]

lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl

lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le

@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]

@[simp] lemma fromCoeffs_coeffVec {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)

lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]

lemma map_coeffVec_dotProduct (f : R →+* S) (x : σ → S)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    (fun m => f (coeffVec d p m)) ⬝ᵥ evalVec d x = eval₂Hom f x p := by
  rw [← eval₂Hom_fromCoeffs, fromCoeffs_coeffVec hp]

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]

variable {out inp f}

lemma coeff_vecMul_subMat [Fintype I] (hi : Function.Injective out)
    {p : MvPolynomial τ R} (hp : ∀ m ∈ p.support, m ∈ Set.range out)
    (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R) :
    (fun i => coeff (out i) p) ᵥ* subMat out inp f =
      fun j => coeff (inp j) (bind₁ f p) := by
  funext j
  exact (coeff_bind₁_of_support hi hp f (inp j)).symm

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]

end affine

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma map_affMat (φ : R →+* S) :
    (affMat d M b).map φ = affMat d (M.map φ) (φ ∘ b) := by
  simp_rw [affMat, map_subMat, map_affine]

variable {d} [Finite τ]

lemma coeffVec_bind₁_affine {p : MvPolynomial τ R} (hp : p.totalDegree ≤ d) :
    coeffVec d (bind₁ (affine M b) p) = coeffVec d p ᵥ* affMat d M b :=
  (coeff_vecMul_subMat Mon.val_injective (totalDegree_le_iff_Mon.mp hp) _ _).symm

end affMat

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/

namespace OAI.NumberTheory.Transcendence.AGL

open Matrix PolyAction

variable {ι R S : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S]
variable (d : ℕ)

lemma map_sym (φ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map φ (sym d g) = sym d (map φ g) :=
  Units.ext (map_affMat d g.lin.val g.offset φ)

open MvPolynomial (aeval X)

end OAI.NumberTheory.Transcendence.AGL
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Rep
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The contragredient affine representation

We use the contragredient of `AGL.sym`: a module of polynomials.
There is a linear-invariant reading (constant term) which after translations
probes all coordinates.

After substituting many copies of the original space, this representation can
test arbitrary polynomial relations in a linear automorphism's entries. See
`rho`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix Groups PolyAction

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)

lemma lin_eq (g : GL ι R) : lin d g = rep d (AGL.linear g) := rfl

lemma rho_eq (g : GL ι R) : rho d g = lin d (glCopies ι g) := rfl

lemma val_rep (g : AGL ι R) :
    (rep d g).val = (AGL.sym d g⁻¹).valᵀ := by
  rw [map_inv]; rfl

lemma val_lin (g : GL ι R) :
    (lin d g).val = (affMat d g⁻¹.val 0)ᵀ := by
  rw [lin_eq, val_rep, ← map_inv]
  rfl

lemma val_rho (g : GL ι R) :
    (rho d g).val = (affMat d (glCopies ι g⁻¹).val 0)ᵀ := by
  rw [rho_eq, val_lin, map_inv]

lemma map_rep (σ : R →+* S) (g : AGL ι R) :
    GeneralLinearGroup.map σ (rep d g) = rep d (AGL.map σ g) := by
  simp only [rep, MonoidHom.comp_apply, map_glDual, AGL.map_sym]

lemma map_lin (σ : R →+* S) (g : GL ι R) :
    GeneralLinearGroup.map σ (lin d g) = lin d (GeneralLinearGroup.map σ g) := by
  rw [lin_eq, lin_eq, map_rep, AGL.map_linear]

lemma map_rho (σ : R →+* S) (g : GL ι R) :
    GeneralLinearGroup.map σ (rho d g) = rho d (GeneralLinearGroup.map σ g) := by
  rw [rho_eq, rho_eq, map_lin, map_glCopies]

open MvPolynomial (bind₁)

lemma rho_mulVec_coeffVec (g : GL ι R) {p : MvPolynomial (ι × ι) R}
    (hp : p.totalDegree ≤ d) :
    (rho d g).val *ᵥ coeffVec d p =
      coeffVec d (bind₁ (affine (glCopies ι g⁻¹).val 0) p) := by
  rw [val_rho, mulVec_transpose, coeffVec_bind₁_affine _ _ hp]

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Drive.instSubsingletonVertexOfIsEmpty _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.run_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial tests of the comparison matrix

We pass from linear readings in the contragredient polynomial representation
to arbitrary polynomial tests of the comparison matrix itself.

* Up to multinomial factors, a single integral vector in the polynomial
  representation encodes the monomials in entries of the inverse matrix.
* Qualitative rigidity then gives stability of **all** polynomial relations
  by the absolute Galois action (on the Betti side).
* The amplified lower bound similarly gives the linear hybrid measure, and
  in particular the quantitative conclusion needed for curve periods.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Matrix Groups MvPolynomial PolyAction Arith
open Real (exp log)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-! ## Trace vector -/

namespace Trace

variable {σ : Type}

lemma weight_dvd (m : Mon σ d) : weight m ∣ d.factorial := by
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial m.le)
  rw [Finsupp.degree_apply, ← Nat.multinomial_spec, weight, Finsupp.multinomial_eq]
  exact dvd_mul_left ..

lemma weight_ne (m : Mon σ d) : weight m ≠ 0 :=
  ne_zero_of_dvd_ne_zero d.factorial_ne_zero (weight_dvd m)

section
variable [Fintype σ]

lemma degree_series (d : ℕ) (x : σ → ℂ) : (series d x).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun n hn => (totalDegree_pow ..).trans ?_
  exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    (totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le ..).trans (totalDegree_X ..).le)).trans
      (mul_one d).le

lemma coeffVec_series (x : σ → ℂ) (m : Mon σ d) :
    coeffVec d (series d x) m = weight m * evalVec d x m := by
  simp [series, coeffVec_apply, coeff_sum, coeff_linearCombination_X_pow_of_fintype,
    show m.val.sum (fun _ n => n) = m.val.degree from rfl, m.le, weight, evalVec]

end

lemma bind_series (g : GL ι ℂ) :
    bind₁ (affine (glCopies ι g).val 0)
      (series d (fun i => if i.1 = i.2 then 1 else 0)) =
    series d (fun i => g.val i.1 i.2) := by
  have tr : bind₁ (affine (glCopies ι g).val 0)
      (∑ i : ι × ι, (if i.1 = i.2 then (1:ℂ) else 0) • X i)
      = ∑ i : ι × ι, g.val i.1 i.2 • X i := by
    simp [Fintype.sum_prod_type, ite_smul]
    simp [affine, Fintype.sum_prod_type, glCopies_val_apply, smul_eq_C_mul, apply_ite C,
      ite_mul]
  simp_rw [series, map_sum, map_pow, tr]

/-- The key identity. Think of the variables `Xᵢⱼ` grouped by their first index,
so `glCopies` acts separately on each row. Substituting with the inverse
then sends the trace to the generic linear combination with coefficients the
matrix entries of the inverse. Looking at powers picks up all the monomials. -/
lemma rho_seed (g : GL ι ℂ) (m : Mon (ι × ι) d) :
    ((rho d g).val *ᵥ (fun k => (seed ι d k : ℂ))) m =
      weight m * evalVec d (fun i => g⁻¹.val i.1 i.2) m := by
  have h : (fun k => (seed ι d k : ℂ)) =
      coeffVec d (series d (fun i => if i.1 = i.2 then 1 else 0)) := by
    funext k
    rw [coeffVec_series, seed, Int.cast_mul, Int.cast_natCast]
    change _ * Int.castRingHom ℂ (evalVec ..) = _
    rw [map_evalVec]
    simp
  rw [h, rho_mulVec_coeffVec _ _ (degree_series ..), bind_series, coeffVec_series]

lemma reading_seed (p : MvPolynomial (ι × ι) qbar) (hp : p.totalDegree ≤ d)
    (g : GL ι ℂ) :
    reading (rho d g) (test d p) (seed ι d) = aeval (fun i => g⁻¹.val i.1 i.2) p := by
  refine Eq.trans ?_ (map_coeffVec_dotProduct (algebraMap qbar ℂ) _ hp)
  apply Finset.sum_congr rfl
  intro m _
  change algebraMap qbar ℂ (test d p m) * _ = _
  rw [rho_seed, test, map_div₀, map_natCast, ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (weight_ne m))]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma test_mem (K : IntermediateField ℚ ℂ) (p : MvPolynomial (ι × ι) qbar)
    (hp : ∀ m, (↑(p.coeff m : qbar) : ℂ) ∈ K) (m : Mon (ι × ι) d) :
    (test d p m : ℂ) ∈ K := by
  change algebraMap qbar ℂ (test d p m) ∈ K
  rw [test, map_div₀, map_natCast]
  exact K.div_mem (hp _) (K.natCast_mem _)

end Trace

/-! ## Qualitative stability -/

variable {K : IntermediateField ℚ ℂ}

private lemma clear_inverse (p : MvPolynomial (ι × ι) K) :
    ∃ (n : ℕ) (q : MvPolynomial (ι × ι) K), ∀ g : GL ι ℂ,
      aeval (ent g) q = g.val.det ^ n * aeval (ent g⁻¹) p := by
  let Xmat : Matrix ι ι (MvPolynomial (ι × ι) K) := .of fun i j => X (i, j)
  have val (g : GL ι ℂ) : (aeval (ent g)).mapMatrix Xmat = g.val :=
    Matrix.ext fun i j => aeval_X (ent g) (i, j)
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨n,q,h⟩ := hp
    obtain ⟨n',q',h'⟩ := hp'
    refine ⟨n+n', q * Xmat.det ^ n' + q' * Xmat.det ^ n, fun g => ?_⟩
    simp only [map_add, map_mul, map_pow, AlgHom.map_det, val, h, h', pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨n,q,h⟩ := hp
    refine ⟨n+1, q * Xmat.adjugate i.1 i.2, fun g => ?_⟩
    have adj : (aeval (ent g)).mapMatrix Xmat.adjugate = g.val.det • g⁻¹.val := by
      rw [AlgHom.map_adjugate, val]
      simpa [_root_.mul_assoc] using congrArg (· * g⁻¹.val) (adjugate_mul g.val)
    have adj' : aeval (ent g) (Xmat.adjugate i.1 i.2) = g.val.det * ent g⁻¹ i :=
      congrArg (fun M => M i.1 i.2) adj
    rw [map_mul, h, map_mul, adj', aeval_X, pow_succ]
    exact mul_mul_mul_comm ..

variable [NumberField K]

/-- Turn a polynomial vanishing test into a reading vanishing test. -/
private lemma realize (p : MvPolynomial (ι × ι) K) :
    ∃ (d : ℕ) (f : Mon (ι × ι) d → qbar) (e : Mon (ι × ι) d → ℤ),
      (∀ m, (f m : ℂ) ∈ K) ∧ ∀ g : GL ι ℂ,
        (reading (rho d g) f e = 0 ↔ aeval (ent g) p = 0) := by
  obtain ⟨n, q, hq⟩ := clear_inverse p
  let ιK := (IntermediateField.inclusion (show K ≤ qbar from le_algebraicClosure _ _ _)).toRingHom
  let r := MvPolynomial.map ιK q
  refine ⟨_, Trace.test r.totalDegree r, Trace.seed ι r.totalDegree,
    Trace.test_mem K _ (fun m => ?_), fun g => ?_⟩
  · unfold r
    rw [coeff_map_apply]
    exact (q.coeff m).property
  · have val : aeval (ent g⁻¹) r = aeval (ent g⁻¹) q :=
      eval₂Hom_map_hom ιK _ (algebraMap qbar ℂ) _
    rw [Trace.reading_seed _ le_rfl, show (fun i => g⁻¹.val i.1 i.2) = ent g⁻¹ from rfl,
      val, hq, inv_inv, mul_eq_zero_iff_left (pow_ne_zero n (g⁻¹).det_ne_zero)]

open MixedTate.Kalman

/-- Qualitative transfer. `rigid_exact` gives the stability of the vanishing
of any reading. The realization above expresses the vanishing of any polynomial
as the vanishing of a reading in a suitable degree, uniformly on the group. -/
theorem DQual.assemblyStep_s841_oai (h : DRigid) : DQual := by
  intro K _ ι _ _ V hv hc q hq p φ σ
  obtain ⟨d, f, e, hf, van⟩ := realize q
  have gal_eq (n : ℕ) [NeZero n] :
      (GeneralLinearGroup.map (ZHat.mod n)).comp ((rho d).comp V.gal)
      = (rho d).comp (V.galMod n) :=
    MonoidHom.ext fun _ => map_rho ..
  apply (van _).mp
  rw [map_mul, ← map_rho]
  exact rigid_exact p _ ((rho d).comp V.gal)
    (by simpa only [gal_eq] using h K ι V hv hc d p)
    f hf e ((van V.P).mpr hq) φ σ

/-! ## Quantitative estimate

We pick the parameters of the test for evaluating a polynomial of degree ≤ J and
coefficient field degree ≤ 2^J: d is J rounded up, s is a large power of d+2.
Thus s dominates the threshold to use the amplified lower bound, the dimension
cost associated to recovery of the evaluation (monomial count), the log of the
joint field degree (including base field), and the factorial loss above. Finally
rewrite the precision at scale s as a linear hybrid bound.
-/

end OAI.NumberTheory.Transcendence.LoopD
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.DQual.assemblyStep_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.DQual.assemblyStep_s841_oai
