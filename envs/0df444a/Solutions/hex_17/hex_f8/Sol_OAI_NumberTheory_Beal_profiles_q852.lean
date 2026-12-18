-- Prove2me | solution 1 for OAI.NumberTheory.Beal.profiles_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:58:36.294694+00:00
-- url     : https://prove2.me/submissions/d5159aae-1c1e-475f-8998-97c2dd32a43b

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010

section
-- module Solutions.OAIQ852BL.ABC_Witt_Vec
attribute [-instance] _root_.OAI.NumberTheory.ABC.Witt.W.instFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A wrapper around truncated Witt vectors

Mathlib's truncated Witt vectors are definitionally ordinary functions,
so truncated Witt vector operations and pointwise operations (and the
operations for different primes) coexist on defeq types. Our wrapper is a
structure, and the ring operations are kept opaque. We provide explicit
maps on coefficients, a quotient map from the infinite Witt vectors
and a ring equivalence back to Mathlib's type.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

namespace W

variable {p s : ℕ} {R S : Type*}

variable [Fact p.Prime] [CommRing R] [CommRing S]

theorem base_apply [NeZero s] (x : W p s R) : base x = x.slot 0 := rfl

end W
end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ852BL.ABC_Witt_Basic
attribute [-instance] _root_.OAI.NumberTheory.ABC.Witt.W.instFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.ghost_teich _root_.OAI.NumberTheory.ABC.Witt.W.map_final _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.W.slot_final _root_.OAI.NumberTheory.ABC.Witt.W.trunc_ofFull _root_.OAI.NumberTheory.ABC.Witt.W.trunc_refl _root_.OAI.NumberTheory.ABC.Witt.W.trunc_teich _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.slot_wx _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic identities of Witt vectors

This file covers the pure-slot formulas and basic ring consequences
in §2 of the paper, for the truncated wrapper `W`. We record:
* Disjoint addition and decomposition as sum of single slots.
* Teichmüller multiplication (arbitrary ring).
* Pure-slot multiplication in characteristic `p`.
* API for the filtration by vanishing initial slots.
* Unit criterion and description of multiplication by `p`.

We use Mathlib's full Witt vectors and in particular the projection
and Verschiebung formulas from
`Mathlib.RingTheory.WittVector.Identities`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt.W

variable {p s : ℕ} {R : Type*} [CommRing R]

variable [Fact p.Prime]

/-! ## Full Witt vector auxiliary formulas -/

/-! ## Disjoint addition -/

/-! ## Pure-slot formulas -/

/-! ## Vanishing initial slots -/

variable {m n : ℕ} {x y : W p s R}

section
variable [CharP R p]

omit [CharP R p] in
@[simp] theorem base_teich [NeZero s] (r : R) : base (p := p) (s := s) (teich r) = r := by
  simp [base_apply]

end

end OAI.NumberTheory.ABC.Witt.W
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Shape
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile

namespace Shape

variable {R A : Type} [CommRing R] [CommRing A] (S : Shape)

lemma ext {x y : S.X R} (h : ∀ d, S.coord x d = S.coord y d) : x = y :=
  S.coord.injective <| funext h

@[simp]
lemma scale_one_apply (x : S.X R) : S.scale (1 : R) x = x :=
  S.ext (by simp)

@[simp]
lemma scale_zero_apply (x : S.X R) : S.scale (0 : R) x = 0 :=
  S.ext fun d => by simp [zero_pow (S.pos d).ne']

lemma scale_mul_apply (a b : R) (x : S.X R) :
    S.scale (a * b) x = S.scale a (S.scale b x) :=
  S.ext (by simp [mul_pow, mul_assoc])

end Shape
end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.ABC_Witt_Shape
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

open OAI.NumberTheory.Beal.Profile

namespace OAI.NumberTheory.ABC.Witt.W

variable {R T : Type} [CommRing R] [CommRing T]
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}

/-! ## Truncated operations -/

lemma ghost_dvd (x : W p (n+1) R) :
    (p : R) ∣ base x ^ (p ^ n) - ghost x := by
  rw [ghost_def, Fin.sum_univ_succ, base_apply, Fin.val_zero, pow_zero,
    Nat.sub_zero, one_mul, sub_add_cancel_left, dvd_neg]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left
    (dvd_pow_self _ (Nat.succ_ne_zero _)) _

/-! ## Weighted shape -/

end OAI.NumberTheory.ABC.Witt.W
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Asymptotic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Asymptotic.outer_inj _root_.OAI.NumberTheory.Beal.Asymptotic.outer_le _root_.OAI.NumberTheory.Beal.Asymptotic.pack_const_const _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prices modulo vanishing errors

The ordered real vector space `OAI.NumberTheory.Beal.Asymptotic u` treats inequalities between
possibly divergent quantities up to errors going to zero along the ultrafilter
`u`. All elements between real constants are real constants.
-/

section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Beal

variable {ι : Type*} (u : Ultrafilter ι)

namespace Asymptotic

variable {u} {f g : ι → ℝ} {a b : ℝ}

variable {x y : Asymptotic u}

theorem eq_of_forall_abs_sub_le_const (h : ∀ ε : ℝ, 0 < ε → |x - y| ≤ const u ε) : x = y := by
  have : |x - y| ≤ 0 := le_of_forall_le_add_const fun ε hε => by simpa using h ε hε
  simpa [sub_eq_zero] using this

end Asymptotic

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Asymptotic_Iteration
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.Beal

variable {ι κ : Type*} (u : Ultrafilter ι) (v : Ultrafilter κ)

namespace Asymptotic

variable {u v} {x y : ι → Asymptotic v}

theorem pack_congr (h : x =ᶠ[u] y) : pack u v x = pack u v y :=
  le_antisymm (pack_mono h.le) (pack_mono h.ge)

theorem pack_add (x y : ι → Asymptotic v) :
    pack u v (fun i => x i + y i) = pack u v x + pack u v y := map_add (pack u v) x y

theorem pack_sub (x y : ι → Asymptotic v) :
    pack u v (fun i => x i - y i) = pack u v x - pack u v y := map_sub (pack u v) x y

variable (u v)

theorem outer_mk (f : ι → ℝ) :
    outer u v (mk u f) = mk (tensor u v) (fun ik => f ik.1) := outerFn_mk ..

theorem pack_const (f : ι → ℝ) :
    pack u v (fun i => const v (f i)) = outer u v (mk u f) := by
  simp_rw [← mk_const, pack_mk, outer_mk]

@[simp]
theorem outer_const (a : ℝ) :
    outer u v (const u a) = const _ a := by simp_rw [← mk_const, outer_mk]

end Asymptotic
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_LocalModel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal
noncomputable section

open Cone Filter

namespace LocalModel
open scoped Classical

variable {B : Type}

theorem tendsto_prec : Tendsto prec (U B).toFilter atTop :=
  tendsto_atTop.2 fun k => (eventually_ge_mem k ∅).mono fun _ hi => hi.1

end LocalModel

namespace LocalModel
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) {i : ι B} {x y : B}
open scoped Classical

theorem red_sub (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x - y) = L.red i x - L.red i y := by
  rw [L.red_of_mem ((L.S i).sub_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_sub (L.π i) ⟨x, hx⟩ ⟨y, hy⟩

@[simp] theorem red_neg (i : ι B) (x : B) : L.red i (-x) = -L.red i x := by
  by_cases hx : x ∈ L.S i
  · simpa using L.red_sub (L.S i).zero_mem hx
  · simp [red, hx]

theorem red_pow (hx : x ∈ L.S i) (n : ℕ) :
    L.red i (x ^ n) = L.red i x ^ n := by
  rw [L.red_of_mem ((L.S i).pow_mem hx _), L.red_of_mem hx]
  exact map_pow (L.π i) ⟨x, hx⟩ n

end LocalModel

end
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Sector
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

export OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory ProbabilityTheory

variable (s h k c : ℝ) (a b : Plane)

theorem up_sub : up (h-k) = up h - up k := by rw [sub_eq_add_neg, up_add, up_neg, sub_eq_add_neg]

end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Price
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Classical

variable {L : PriceModel} {X Y : Type}

/-! ### Backs -/

namespace Body

theorem FrameLE.mono {b c : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (hle : d ≤ d') :
    b.FrameLE c d' :=
  by
    intro Y _ _ f s hs
    exact (h f s hs).trans (add_le_add le_rfl hle)

end Body
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Constructors
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {b : ∀ i, Body (L.lab i) (X i)} {b' : ∀ i, Body (L.lab i) (Y i)}

theorem good_mono {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    {b : Body K X} {d e : ℝ} (h : Good b d) (k : d ≤ e) : Good b e :=
  ⟨h.sep,h.taps,h.neg.mono k,h.shear.mono k⟩

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeLinear
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]

namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

theorem mk_tr (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) (h : I ≤ J) :
    mk J (P.tr I Q f) = (mk I P).tr (mk J Q) f :=
  ext fun _ _ => (has_mk_tr h).trans (has_tr_add h).symm

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeLattice
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs] {P Q : Probe L I X}

namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

variable {R : Probe L I X}

theorem modular (Q : Probe L I X) (h : P ≤ R) :
    P ⊔ (Q ⊓ R) = (P ⊔ Q) ⊓ R := by
  refine le_antisymm (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right)) ?_
  rw [le_iff]
  intro W x hx
  obtain ⟨hp,hqr⟩ := has_sup.mp hx
  obtain ⟨y,hy,hz⟩ := has_inf.mp hqr
  exact has_inf.mpr ⟨y, has_sup.mpr ⟨by simpa using hp.sub (hz.mono h), hy⟩, hz⟩

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeDefect
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem defect_nonneg (P Q : Probe L I X) : 0 ≤ P.defect Q :=
  sub_nonneg.mpr (len_mono le_sup_right)

@[simp] theorem defect_le_zero : P.defect Q ≤ 0 ↔ P ≤ Q := by
  rw [← defect_eq_zero]
  exact ⟨fun h => le_antisymm h (defect_nonneg _ _), Eq.le⟩

end Probe

namespace World

/-- Supply of probes is closed under approximation in defect. -/
theorem has_of_approx (hx : W.Typed I x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q : Probe L I X, W.Has Q x ∧ P.defect Q ≤ Asymptotic.const u ε) :
    W.Has P x := by
  rw [has_iff]
  refine ⟨hx, hx.1, ?_⟩
  filter_upwards [W.eventually_root_le, hx.1, hx.2] with c hc r ht
  intro D _ _ Δ f he
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const fun ε hε => ?_) (Δ.inc_nonneg _ _)
  obtain ⟨Q,hq,hd⟩ := h ε hε
  have hs := ((has_iff.mp hq).2.eval hc r).ext he
  refine (Ctx.inc_le_defect (ht.ext he) hs).trans ?_
  rwa [Probe.mk_rep, Probe.mk_rep, zero_add]

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeShift
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

section
variable {a b : ι → Plane}

theorem shiftSeq_inf (P Q : Probe L I X) (a : ι → Plane) :
    (P ⊓ Q).shiftSeq a = P.shiftSeq a ⊓ Q.shiftSeq a := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  simp only [has_inf, has_shiftSeq]

end

theorem shift_inf (P Q : Probe L I X) (a : Plane) :
    (P ⊓ Q).shift a = P.shift a ⊓ Q.shift a :=
  shiftSeq_inf _ _ _

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbePull
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

variable (f : ∀ i, X i →+ Y i) (F G : Probe L I Y)

theorem defect_pull_interval
    (h : (G.pull a f).len - (F.pull a f).len = G.len - F.len)
    {U V : Probe L I Y} (hu₀ : F ≤ U) (hu₁ : U ≤ G) (hv₀ : F ≤ V) (hv₁ : V ≤ G) :
    (U.pull a f).defect (V.pull a f) = U.defect V := by
  let d (T : Probe L I Y) := (T.pull a f).len - T.len
  have hd : Antitone d := by
    intro R S hrs
    have k := defect_pull_le f S R a
    rw [defect_of_ge (pull_mono f hrs), defect_of_ge hrs] at k
    rw [← sub_nonpos, sub_sub_sub_comm] at k
    exact sub_nonpos.mp k
  have e (R S : Probe L I Y) :
      (S.pull a f).len - (R.pull a f).len = S.len - R.len ↔ d S = d R := by
    unfold d
    rw [sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add, add_comm S.len]
  have ec {T} (h₀ : F ≤ T) (h₁ : T ≤ G) : d T = d F :=
    le_antisymm (hd h₀) (((e F G).mp h).ge.trans (hd h₁))
  rw [defect, ← pull_sup, defect]
  exact (e ..).mpr ((ec (hu₀.trans le_sup_left) (sup_le hu₁ hv₁)).trans (ec hv₀ hv₁).symm)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeRestriction
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Probe
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World
variable {P Q : Probe L I X}

variable [Costs]

theorem res_shift (P : Probe L I X) (a : Plane) (h : J ≤ I) :
    (P.shift a).res J = (P.res J).shift a := res_shiftSeq P _ h

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeSplice
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

theorem res_inf (P Q : Probe L I X) (h : J ≤ I) :
    (P ⊓ Q).res J = P.res J ⊓ Q.res J := by
  refine le_antisymm (le_inf (res_mono h inf_le_left) (res_mono h inf_le_right)) ?_
  obtain ⟨R,rj,rk⟩ := surgery (P.res J ⊓ Q.res J) (P ⊓ Q) h
  rw [← rj]
  exact res_mono h (le_inf
    (le_of_res h (rj.le.trans inf_le_left) (fun K k ha =>
      (rk K k ha).le.trans (res_mono k inf_le_left)))
    (le_of_res h (rj.le.trans inf_le_right) (fun K k ha =>
      (rk K k ha).le.trans (res_mono k inf_le_right))))

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeFocus
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem shift_focus (P : Probe L J X) (a b : Plane) (h : J ≤ I) :
    (P.focus I a).shift b = (P.shift b).focus I (a+b) := by
  apply eq_focus h
  · rw [res_shift _ _ h, res_focus _ _ h]
  · intro K k ha
    rw [res_shift _ _ k, res_focus_apart _ _ h k ha, shift_tap]

theorem focus_raise (P : Probe L J X) (h : J ≤ I)
    (hab : ∀ r ∈ I, temp r a ≤ temp r b) :
    P.focus I a ⊔ tap b = (P ⊔ tap b).focus I b := by
  apply eq_focus h
  · rw [res_sup _ _ h, res_focus _ _ h, res_tap _ h]
  · intro K k ha
    rw [res_sup _ _ k, res_focus_apart _ _ h k ha, res_tap _ k]
    exact sup_eq_right.mpr (tap_mono fun r hr => hab r (k hr))

/-! ## Masks -/

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbePack
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

variable {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}
variable {I J : Sector}

namespace Probe

variable [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
variable (P Q : ∀ i, Probe (L i) I (X i))

variable [Costs]

theorem defect_pack_raw (I : Sector) (P Q : ∀ i, Raw (L i) (X i)) :
    (mk I (Raw.pack u P)).defect (mk I (Raw.pack u Q)) =
      Asymptotic.pack u v (fun i => (mk I (P i)).defect (mk I (Q i))) := by
  simp only [defect_eq_mk, Asymptotic.pack_mk]
  refine congrArg _ (funext fun z => ?_)
  unfold Raw.defectAt
  rfl

theorem mk_pack (I : Sector) (P : ∀ i, Raw (L i) (X i)) :
    mk I (Raw.pack u P) = pack u (fun i => mk I (P i)) := by
  unfold pack
  apply le_antisymm <;> rw [← defect_eq_zero, defect_pack_raw] <;>
    simp only [mk_rep, defect_self] <;> exact map_zero (Asymptotic.pack u v)

theorem defect_pack :
    (pack u P).defect (pack u Q) = Asymptotic.pack u v (fun i => (P i).defect (Q i)) := by
  simp only [pack, defect_pack_raw, mk_rep]

theorem pack_tapSeq (a : ι → κ → Plane) :
    pack u (fun i => (tapSeq (a i) : Probe (L i) I (X i))) =
      tapSeq (fun z => a z.1 z.2) := by
  simp only [tapSeq, ← mk_pack]

theorem pack_tap (a : Plane) :
    pack u (fun i => (tap a : Probe (L i) I (X i))) = tap a :=
  pack_tapSeq _ _

theorem pack_shiftSeq (a : ι → κ → Plane) :
    pack u (fun i => (P i).shiftSeq (a i)) = (pack u P).shiftSeq (fun z => a z.1 z.2) := by
  show pack u (fun i => mk I ((P i).rep.shift (a i))) = (mk I _).shiftSeq _
  rw [← mk_pack, ← mk_shift]

theorem pack_shift (a : Plane) :
    pack u (fun i => (P i).shift a) = (pack u P).shift a :=
  pack_shiftSeq _ _ _

theorem pack_ask (R : ∀ i, Probe (L i) I (Y i)) (f : ∀ i j, X i j →+ Y i j) :
    pack u (fun i => (P i).ask (R i) (f i)) =
      (pack u P).ask (pack u R) (fun z => f z.1 z.2) := by
  show pack u (fun i => mk I ((P i).rep.ask (R i).rep (f i))) =
    (mk I _).ask (mk I _) _
  rw [← mk_pack, ← mk_ask _ _ _ le_rfl]

theorem pack_pull (a : Plane) (f : ∀ i j, Y i j →+ X i j) :
    pack u (fun i => (P i).pull a (f i)) = (pack u P).pull a (fun z => f z.1 z.2) := by
  simp_rw [pull]
  rw [pack_ask, pack_tap]

theorem pack_transfer (R : ∀ i, Probe (L i) I (Y i)) (f : ∀ i j, Y i j →+ X i j) :
    pack u (fun i => (P i).transfer (f i) (R i)) =
      (pack u P).transfer (fun z => f z.1 z.2) (pack u R) := by
  show pack u (fun i => mk I ((R i).rep.tr I (P i).rep (f i))) =
    (mk I _).tr (mk I _) _
  rw [← mk_pack, ← mk_tr _ _ _ le_rfl]

theorem pack_res (h : J ≤ I) :
    pack u (fun i => (P i).res J) = (pack u P).res J := by
  show pack u (fun i => mk J (P i).rep) = (mk I _).res J
  rw [← mk_pack, ← mk_res _ h]

theorem pack_sup : pack u (fun i => P i ⊔ Q i) = pack u P ⊔ pack u Q :=
  pack_ask u P Q (fun _ _ => .id _)

theorem pack_inf : pack u (fun i => P i ⊓ Q i) = pack u P ⊓ pack u Q :=
  pack_transfer u Q P (fun _ _ => .id _)

theorem pack_focus (a : Plane) (h : I ≤ J) :
    pack u (fun i => (P i).focus J a) = (pack u P).focus J a := by
  apply eq_focus h
  · rw [← pack_res _ _ h]
    simp only [res_focus _ _ h]
  · intro K k ha
    rw [← pack_res _ _ k]
    simp only [res_focus_apart _ _ h k ha, pack_tap]

variable {u P Q}

theorem pack_mono (h : ∀ᶠ i in u, P i ≤ Q i) : pack u P ≤ pack u Q := by
  rw [← defect_eq_zero, defect_pack, ← map_zero (Asymptotic.pack u v)]
  exact Asymptotic.pack_congr (h.mono fun _ hi => defect_eq_zero.mpr hi)

theorem pack_congr (h : ∀ᶠ i in u, P i = Q i) : pack u P = pack u Q :=
  le_antisymm (pack_mono (h.mono fun _ hi => hi.le)) (pack_mono (h.mono fun _ hi => hi.ge))

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadModel
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
variable {R S : Read L A} {x : ∀ i, D i → X i}

namespace Ctx

theorem Free.run {b : ∀ i, Body (L.lab i) (D i)} (h : Γ.Free b)
    (r : Rig L X B) (x : ∀ i, D i → X i) :
    ((Γ.more b).run r x).price = (Γ.run r x).price := by
  have e : (Γ.more b).run r x = (Γ.run r x).more (fun i => (b i).comap Prod.fst) := by
    refine Ctx.ext (by funext; simp) ?_
    funext i
    simp only [run_b, more_b, Body.comap_add]
    exact add_right_comm ..
  rw [e]
  exact h (Γ.run_ext r x)

end Ctx

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadInterpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

theorem Ctx.price_shift_mix [Costs] (Γ : Ctx L D)
    {t : ℝ} (h : c = (1-t) • a + t • b) :
    (Γ.shift (fun _ => c)).price =
      (1-t) • (Γ.shift (fun _ => a)).price + t • (Γ.shift (fun _ => b)).price := by
  simp only [price_shift, h, Costs.drift_mix, Asymptotic.mk_add, Asymptotic.mk_const_mul, smul_add]
  rw [add_add_add_comm ((1-t) • Γ.price), mix_eq]

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

variable [Costs] {x : ∀ i, D i → X i}

theorem Interp.mono (h : Interp t R₀ R₁ Rm)
    (h₀ : R₀ ≤ S₀) (h₁ : R₁ ≤ S₁) (hm : Sm ≤ Rm) :
    Interp t S₀ S₁ Sm := by
  intro ε hε
  obtain ⟨_,_,_,k,k₀,k₁,km⟩ := h ε hε
  exact ⟨_,_,_, k, k₀.mono le_rfl h₀, k₁.mono le_rfl h₁, km.mono hm le_rfl⟩

omit [Costs] in
theorem interp_of_approx (h : ∀ ε : ℝ, 0 < ε →
    ∃ S₀ S₁ Sm : Read L A, Interp t S₀ S₁ Sm ∧
      S₀.UB R₀ (Asymptotic.const u ε) ∧ S₁.UB R₁ (Asymptotic.const u ε) ∧
      Rm.UB Sm (Asymptotic.const u ε)) :
    Interp t R₀ R₁ Rm := by
  intro ε hε
  obtain ⟨_,_,_,k,h₀,h₁,hm⟩ := h _ (half_pos hε)
  obtain ⟨_,_,_,bk,k₀,k₁,km⟩ := k _ (half_pos hε)
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, bk, k₀.trans h₀, k₁.trans h₁, hm.trans km⟩

theorem interp_ticket_shift (p : ProbeRequest L X) (h : c = (1 - t) • a + t • b) :
    Interp t (mk A (p.shift (fun _ => a))) (mk A (p.shift (fun _ => b)))
      (mk A (p.shift (fun _ => c))) := by
  refine Blend.interp ⟨_, _, _, _, _, models_ticket _, models_ticket _, models_ticket _, ?_, ?_⟩
  · subst c
    exact .of_forall fun i => ((Body.Slide.refl (p.P.b i)).shift a b).comap _
  · simp only [Rig.ticket_fee, ProbeRequest.shift, Raw.seed_shift]
    exact Ctx.price_shift_mix _ h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadSplit
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ} {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}

variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable [∀ i j, Finite (Y i j)] [∀ i j, Nonempty (Y i j)]

namespace Ctx

variable {u}
variable {D : ι × κ → Type} [∀ z, Finite (D z)] [∀ z, Nonempty (D z)]
variable {Γ : Ctx (Series.pack u L) D} {Δ : ∀ i, Ctx (L i) (fun j => D (i,j))}
variable {x : ∀ z, D z → X z.1 z.2}

theorem slices_exists (Γ : Ctx (Series.pack u L) D) :
    ∃ Δ : ∀ i, Ctx (L i) (fun j => D (i,j)), Γ.Slices Δ := by
  classical
  let Δ i : Ctx (L i) (fun j => D (i,j)) :=
    if h : ∀ᶠ j in v, (Γ.b (i,j)).Sep then
      ⟨fun j => Γ.A (i,j), fun j => Γ.b (i,j), h⟩
    else base (L i) (fun j => Γ.A (i,j))
  refine ⟨Δ, ?_⟩
  filter_upwards [(eventually_tensor ..).mp Γ.sep] with i hi
  simp [Δ, hi]

theorem Slices.price (h : Γ.Slices Δ) :
    Γ.price = Asymptotic.pack u v (fun i => (Δ i).price) := by
  simp only [Ctx.price, Asymptotic.pack_mk]
  exact Asymptotic.mk_congr ((eventually_tensor ..).mpr (h.mono fun i hi =>
    .of_forall fun j => congrArg₂ _ (hi j).2 (hi j).1))

omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
theorem Slices.request (h : Γ.Slices Δ) (p : ∀ i, ProbeRequest (L i) (X i))
    (x : ∀ z, D z → X z.1 z.2) :
    (Γ.request (ProbeRequest.pack u p) x).Slices
      (fun i => (Δ i).request (p i) (fun j => x (i,j))) := by
  filter_upwards [h] with i hi
  intro j
  simp only [Ctx.request, att_A, att_b, (hi j).1, (hi j).2]
  exact ⟨trivial,trivial⟩

omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
theorem Slices.charge (h : Γ.Slices Δ) (p : ∀ i, ProbeRequest (L i) (X i))
    (x : ∀ z, D z → X z.1 z.2) :
    Γ.charge (ProbeRequest.pack u p) x =
      Asymptotic.pack u v (fun i => (Δ i).charge (p i) (fun j => x (i,j))) := by
  have hs : (ProbeRequest.pack u p).P.seed.Slices (fun i => (p i).P.seed) :=
    .of_forall fun _ _ => ⟨rfl,rfl⟩
  simp only [Ctx.charge, inc, Asymptotic.pack_sub]
  exact congrArg₂ _ (congrArg₂ _ (h.request p x).price h.price) hs.price

theorem Slices.run (h : Γ.Slices Δ) (r : ∀ i, Rig (L i) (X i) (B i))
    (x : ∀ z, D z → X z.1 z.2) :
    (Γ.run (Rig.pack u r) x).Slices (fun i => (Δ i).run (r i) (fun j => x (i,j))) := by
  filter_upwards [h] with i hi
  intro j
  simp only [run_A, run_b, (hi j).1, (hi j).2]
  exact ⟨trivial,trivial⟩

omit [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)] in
/-- Assignments split after a free addition. -/
theorem Assigns.slices_exists [Costs]
    (hx : Γ.Assigns (fun z => A z.1 z.2) x) :
    ∃ (b : ∀ z, Body ((Series.pack u L).lab z) (D z))
      (Δ : ∀ i, Ctx (L i) (fun j => D (i,j))),
      Γ.Free b ∧ (Γ.more b).Slices Δ ∧
      ∀ᶠ i in u, (Δ i).Assigns (A i) (fun j => x (i,j)) := by
  let b z := Body.tap ((Series.pack u L).lab z) 0 (x z)
  obtain ⟨Δ,h⟩ := Ctx.slices_exists (Γ.more b)
  refine ⟨b, Δ, hx.2, h, ?_⟩
  filter_upwards [h, (eventually_tensor ..).mp hx.1] with i hi hx
  refine ⟨hx.mono fun j hj => ?_, at_body (.of_forall fun j => ?_)⟩
  · rw [← (hi j).1]
    exact hj
  · rw [← (hi j).2, more_b]
    simp [b,add_assoc]

end Ctx

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadPack
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ} {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}

namespace Read

variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable (R S : ∀ i, Read (L i) (A i))

variable [Costs]

section
variable {u R S}
variable {p q : ∀ i, ProbeRequest (L i) (X i)}

theorem ub_mk_pack {d : ι → Asymptotic v}
    (h : ∀ᶠ i in u, (mk (A i) (p i)).UB (mk (A i) (q i)) (d i)) :
    (mk (fun z => A z.1 z.2) (ProbeRequest.pack u p)).UB
      (mk _ (ProbeRequest.pack u q)) (Asymptotic.pack u v d) := by
  intro D _ _ Γ x hx
  obtain ⟨b, Δ, hb, hs, hΔ⟩ := hx.slices_exists
  rw [Ctx.eval_mk hx, Ctx.eval_mk hx,
    ← hb.charge (ProbeRequest.pack u p), ← hb.charge (ProbeRequest.pack u q),
    hs.charge, hs.charge, ← Asymptotic.pack_add]
  apply Asymptotic.pack_mono
  filter_upwards [h, hΔ] with i hi hΔ
  simpa only [Ctx.eval_mk hΔ] using hi hΔ

theorem mk_pack_mono (h : ∀ᶠ i in u, mk (A i) (p i) ≤ mk (A i) (q i)) :
    mk (fun z : ι × κ => A z.1 z.2) (ProbeRequest.pack u p) ≤ mk _ (ProbeRequest.pack u q) := by
  rw [le_iff_ub_zero, ← map_zero (Asymptotic.pack u v)]
  exact ub_mk_pack (h.mono fun _ => ub_zero)

theorem ub_pack {d : ι → Asymptotic v}
    (h : ∀ᶠ i in u, (R i).UB (S i) (d i)) :
    (pack u R).UB (pack u S) (Asymptotic.pack u v d) := by
  unfold pack
  exact ub_mk_pack (by simpa)

theorem pack_mono (h : ∀ᶠ i in u, R i ≤ S i) : pack u R ≤ pack u S := by
  unfold pack
  exact mk_pack_mono (by simpa)

end

/-- Representative rule. -/
theorem pack_eq_mk {u : Ultrafilter ι} (R : ∀ i, Read (L i) (A i))
    {p : ∀ i, ProbeRequest (L i) (X i)}
    (h : ∀ᶠ i in u, R i = mk (A i) (p i)) :
    pack u R = mk _ (ProbeRequest.pack u p) := by
  unfold pack
  apply le_antisymm <;> apply mk_pack_mono
  · exact h.mono fun i hi => ((mk_rep _).trans hi).le
  · exact h.mono fun i hi => ((mk_rep _).trans hi).ge

theorem pack_sup : pack u (fun i => R i ⊔ S i) = pack u R ⊔ pack u S := by
  rw [pack_eq_mk (p := fun i => (R i).rep.join (S i).rep)]
  · rw [pack, pack, ← mk_join]
  · exact .of_forall fun i => by rw [mk_join, mk_rep, mk_rep]

theorem pack_tapSeq (a : ι → κ → Plane) (f : ∀ i j, X i j → Y i j) :
    pack u (fun i => (tapSeq (a i) (f i) : Read (L i) (A i))) =
      tapSeq (fun z : ι × κ => a z.1 z.2) (fun z : ι × κ => f z.1 z.2) :=
  pack_eq_mk (p := fun i => ProbeRequest.tap (a i) (f i)) _ (.of_forall fun _ => rfl)

theorem pack_tap (a : Plane) (f : ∀ i j, X i j → Y i j) :
    pack u (fun i => (tap a (f i) : Read (L i) (A i))) =
      tap a (fun z : ι × κ => f z.1 z.2) :=
  pack_tapSeq ..

variable {u}

variable {R S}

theorem models_pack [∀ i j, Finite (Y i j)] [∀ i j, Nonempty (Y i j)]
    {r : ∀ i, Rig (L i) (X i) (B i)} (h : ∀ᶠ i in u, (R i).Models (r i)) :
    (pack u R).Models (Rig.pack u r) := by
  intro D _ _ Γ x hx
  obtain ⟨b, Δ, hb, hs, hΔ⟩ := hx.slices_exists
  rw [pack, Ctx.eval_mk hx, ← hb.charge, ← hb.run, ← hb.price,
      hs.charge, (hs.run r x).price, hs.price]
  have hf : (Rig.pack u r).fee = Asymptotic.pack u v (fun i => (r i).fee) := rfl
  rw [hf, ← Asymptotic.pack_sub, ← Asymptotic.pack_sub]
  apply Asymptotic.pack_congr
  filter_upwards [h, hΔ] with i hi hΔ
  have k := hi hΔ
  exact k

theorem blend_pack (u : Ultrafilter ι) {Rm : ∀ i, Read (L i) (A i)} {t : ℝ}
    (k : ∀ i, Blend t (R i) (S i) (Rm i)) :
    Nonempty (Blend t (pack u R) (pack u S) (pack u Rm)) := by
  refine ⟨⟨_, _, _, _, _,
    models_pack (r := fun i => (k i).r₀) (.of_forall fun i => (k i).h₀),
    models_pack (r := fun i => (k i).r₁) (.of_forall fun i => (k i).h₁),
    models_pack (r := fun i => (k i).rm) (.of_forall fun i => (k i).hm),
    (eventually_tensor ..).mpr (.of_forall fun i => (k i).slide), ?_⟩⟩
  simp only [← map_smul, ← map_add]
  exact Asymptotic.pack_congr (.of_forall fun i => (k i).fee)

theorem interp_pack {Rm : ∀ i, Read (L i) (A i)} {t : ℝ}
    (h : ∀ᶠ i in u, Interp t (R i) (S i) (Rm i)) :
    Interp t (pack u R) (pack u S) (pack u Rm) := by
  intro ε hε
  have pick (i : ι) :
      ∃ a b c, Nonempty (Blend t a b c) ∧ (Interp t (R i) (S i) (Rm i) →
        a.UB (R i) (Asymptotic.const v ε) ∧ b.UB (S i) (Asymptotic.const v ε) ∧
        (Rm i).UB c (Asymptotic.const v ε)) := by
    by_cases k : Interp t (R i) (S i) (Rm i)
    · obtain ⟨_,_,_,h1,h2⟩ := k ε hε
      exact ⟨_,_,_,h1,fun _ => h2⟩
    · exact ⟨_,_,_,blend_refl t (R i),fun hk => (k hk).elim⟩
  choose a b c hb hq using pick
  rw [← Asymptotic.pack_const_const u v]
  exact ⟨_,_,_, blend_pack u (fun i => (hb i).some),
    ub_pack (h.mono fun i k => (hq i k).1),
    ub_pack (h.mono fun i k => (hq i k).2.1),
    ub_pack (h.mono fun i k => (hq i k).2.2)⟩

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBridge
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem Probe.read_mk (p : Raw L Y) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (mk I p).read f = Read.mk A ⟨_,p,f⟩ :=
  Read.ext fun _ _ hx => by
    rw [World.sees_read hf, World.has_mk, World.sees_mk, and_iff_right (hx.typed hf)]

end

variable [Costs]

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {t : ℝ}

theorem interp_read_shift [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (P : Probe L I Y) (h : c = (1 - t) • a + t • b) :
    Interp t ((P.shift a).read f : Read L A)
      ((P.shift b).read f) ((P.shift c).read f) := by
  simp only [Probe.shift, Probe.shiftSeq, Probe.read_mk _ hf]
  exact interp_ticket_shift ⟨_,P.rep,f⟩ h

end Read

namespace Read

variable {κ : Type} {v : Ultrafilter κ}
variable {L : ι → Series v} {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)}
variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]

theorem pack_read [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
    (P : ∀ i, Probe (L i) I (Y i))
    {f : ∀ i j, X i j → Y i j}
    (hf : ∀ᶠ i in u, ∀ᶠ j in v, (A i j).Typed I (f i j)) :
    pack u (fun i => ((P i).read (f i) : Read (L i) (A i))) =
      (Probe.pack u P).read (fun z => f z.1 z.2) := by
  have p := Probe.mk_pack u I (fun i => (P i).rep)
  simp only [Probe.mk_rep] at p
  rw [← p, Probe.read_mk _ ((eventually_tensor ..).mpr hf)]
  exact pack_eq_mk (p := fun i => ⟨_,(P i).rep,f i⟩) _ (.of_forall fun _ => rfl)

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeComplete
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

/-- Make a diagonal choice respecting countably many eventual truths. -/
theorem diagonal (hu : ∃ n : ι → ℕ, Tendsto n u atTop)
    {D : Type} [Countable D] [Nonempty D] (p : D → ℕ → ι → Prop)
    (h : ∀ d, ∀ᶠ k in atTop, ∀ᶠ i in u, p d k i) :
    ∃ k : ι → ℕ, ∀ d, ∀ᶠ i in u, p d (k i) i := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨d,hd⟩ := exists_surjective_nat D
  have hfin (m : ℕ) : ∃ k, ∀ᶠ i in u, ∀ j : Fin m, p (d j) k i :=
    (show ∀ᶠ k in atTop, ∀ᶠ i in u, ∀ j : Fin m, p (d j) k i from
      by simp only [eventually_all]; exact fun _ => h _).exists
  choose k hk using hfin
  let q i m := ∀ j : Fin m, p (d j) (k m) i
  let m i := Nat.findGreatest (q i) (n i)
  refine ⟨k ∘ m, fun d' => ?_⟩
  obtain ⟨j,rfl⟩ := hd d'
  filter_upwards [hk (j+1), hn.eventually (eventually_ge_atTop (j+1))] with i hi hni
  have hj : j+1 ≤ m i := Nat.le_findGreatest hni hi
  have hq : q i (m i) := Nat.findGreatest_spec hni hi
  exact hq ⟨j,hj⟩

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem exists_limit (hu : ∃ n : ι → ℕ, Tendsto n u atTop)
    (F : ℕ → Probe L I X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (F m).defect (F n) ≤ Asymptotic.const u ε) :
    ∃ P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (F n).Close P (Asymptotic.const u ε) := by
  let G n := (F n).rep
  choose N hN using h
  have hpair {ε : ℝ} (he : 0 < ε) {m k : ℕ} (hm : N ε he ≤ m) (hk : N ε he ≤ k) :
      ∀ᶠ i in u, Raw.defectAt I (G m) (G k) i ≤ ε + ε := by
    have hh : (mk I (G m)).defect (mk I (G k)) ≤ Asymptotic.const u ε := by
      simpa [G] using hN ε he m hm k hk
    rw [defect_eq_mk, ← Asymptotic.mk_const] at hh
    exact Asymptotic.mk_le.mp hh ε he
  let p (z : ℚ × ℕ) k i :=
    ∀ hq : (0 : ℝ) < z.1,
      Good ((G k).b i) z.1 ∧
      (N z.1 hq ≤ z.2 →
        Raw.defectAt I (G z.2) (G k) i ≤ z.1 + (z.1 : ℝ) ∧
        Raw.defectAt I (G k) (G z.2) i ≤ z.1 + (z.1 : ℝ))
  obtain ⟨k,hk⟩ := diagonal hu p (by
    intro z
    simp only [p, eventually_all, eventually_and]
    intro hq
    exact ⟨.of_forall fun k => (G k).valid _ hq, fun hm =>
      ⟨(eventually_ge_atTop _).mono fun _ h => hpair hq hm h,
       (eventually_ge_atTop _).mono fun _ h => hpair hq h hm⟩⟩)
  let P : Raw L X := {
    Y i := (G (k i)).Y i
    B i := (G (k i)).B i
    addB i := (G (k i)).addB i
    b i := (G (k i)).b i
    valid := by
      intro ε hε
      obtain ⟨q,hq,hqe⟩ := exists_rat_btwn hε
      exact (hk (q,0)).mono fun _ hi => good_mono (hi hq).1 hqe.le
  }
  have e (i : ι) : P.entry i = (G (k i)).entry i := rfl
  refine ⟨mk I P, fun ε hε => ?_⟩
  obtain ⟨q,hq,hqe⟩ := exists_rat_btwn (half_pos hε)
  have h2 : (q : ℝ) + q ≤ ε := by linarith
  filter_upwards [eventually_ge_atTop (N q hq)] with m hm
  have hmk : mk I (G m) = F m := mk_rep _
  rw [← hmk, Close, defect_eq_mk, defect_eq_mk, ← Asymptotic.mk_const]
  refine ⟨Asymptotic.mk_mono ((hk (q,m)).mono fun i hi => ?_),
    Asymptotic.mk_mono ((hk (q,m)).mono fun i hi => ?_)⟩
  · rw [Raw.defectAt, e]
    exact ((hi hq).2 hm).1.trans h2
  · rw [Raw.defectAt, e]
    exact ((hi hq).2 hm).2.trans h2

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadingLaws
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The reading calculus (API)

-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}

/-! ## Worlds, typing, tap supply -/

namespace World

theorem At.cool (hx : W.At a x) (h : ∀ r, temp r b ≤ temp r a) :
    W.At b x :=
  Internal.World.At.cool hx h

theorem Typed.of_factors (hx : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Typed I y :=
  Internal.World.Typed.of_factors hx h

end World

/-! ## Worlds and probe logic -/

section Logic

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : Probe L I X}

namespace World

theorem has_inf :
    W.Has (P ⊓ Q) x ↔ ∃ y, W.Has P y ∧ W.Has Q (x-y) :=
  Internal.World.has_inf

/-- Supply of probes is closed under approximation in defect. -/
theorem has_of_approx (hx : W.Typed I x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q : Probe L I X, W.Has Q x ∧ P.defect Q ≤ Asymptotic.const u ε) :
    W.Has P x :=
  Internal.World.has_of_approx hx h

end World
end Logic

/-! ## Length, lattice, defect -/

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q R : Probe L I X}

theorem modular (Q : Probe L I X) (h : P ≤ R) :
    P ⊔ (Q ⊓ R) = (P ⊔ Q) ⊓ R :=
  Internal.Probe.modular Q h

theorem defect_nonneg (P Q : Probe L I X) : 0 ≤ P.defect Q :=
  Internal.Probe.defect_nonneg P Q

@[simp] theorem defect_le_zero : P.defect Q ≤ 0 ↔ P ≤ Q :=
  Internal.Probe.defect_le_zero

theorem defect_eq_sub_inf (P Q : Probe L I X) :
    P.defect Q = P.len - (P ⊓ Q).len :=
  Internal.Probe.defect_eq_sub_inf P Q

theorem len_sub_le_defect (P Q : Probe L I X) : P.len - Q.len ≤ P.defect Q :=
  Internal.Probe.len_sub_le_defect P Q

theorem defect_mono {P' Q' : Probe L I X} (hp : P ≤ P') (hq : Q' ≤ Q) :
    P.defect Q ≤ P'.defect Q' :=
  Internal.Probe.defect_mono hp hq

theorem exists_limit (hu : ∃ n : ι → ℕ, Tendsto n u atTop)
    (F : ℕ → Probe L I X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (F m).defect (F n) ≤ Asymptotic.const u ε) :
    ∃ P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (F n).Close P (Asymptotic.const u ε) :=
  Internal.Probe.exists_limit hu F h

section

variable {a b : Plane}

theorem shift_inf (P Q : Probe L I X) (a : Plane) :
    (P ⊓ Q).shift a = P.shift a ⊓ Q.shift a :=
  Internal.Probe.shift_inf P Q a

end

/-! ## Pull and transfer -/

section

variable (f : ∀ i, X i →+ Y i) (F G : Probe L I Y)

theorem defect_pull_interval
    (h : (G.pull a f).len - (F.pull a f).len = G.len - F.len)
    {U V : Probe L I Y} (hu₀ : F ≤ U) (hu₁ : U ≤ G) (hv₀ : F ≤ V) (hv₁ : V ≤ G) :
    (U.pull a f).defect (V.pull a f) = U.defect V :=
  Internal.Probe.defect_pull_interval f F G h hu₀ hu₁ hv₀ hv₁

end

/-! ## Sector restrictions -/

theorem defect_res_le (P Q : Probe L I X) (h : J ≤ I) :
    (P.res J).defect (Q.res J) ≤ P.defect Q :=
  Internal.Probe.defect_res_le P Q h

theorem res_mono (h : J ≤ I) (hle : P ≤ Q) : P.res J ≤ Q.res J :=
  Internal.Probe.res_mono h hle

theorem res_inf (P Q : Probe L I X) (h : J ≤ I) :
    (P ⊓ Q).res J = P.res J ⊓ Q.res J :=
  Internal.Probe.res_inf P Q h

theorem res_pull (Q : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.pull a f).res J = (Q.res J).pull a f :=
  Internal.Probe.res_pull Q a f h

/-! ## Focus -/

theorem shift_focus (P : Probe L J X) (a b : Plane) (h : J ≤ I) :
    (P.focus I a).shift b = (P.shift b).focus I (a+b) :=
  Internal.Probe.shift_focus P a b h

theorem focus_raise (P : Probe L J X) (h : J ≤ I)
    (hab : ∀ r ∈ I, temp r a ≤ temp r b) :
    P.focus I a ⊔ tap b = (P ⊔ tap b).focus I b :=
  Internal.Probe.focus_raise P h hab

/-! ## Masks -/

end Probe

/-! ## Reading order and logic -/

/-! ## Read bounds -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}

theorem UB.trans (h : R.UB S d) (k : S.UB T e) : R.UB T (d+e) :=
  Internal.Read.UB.trans h k

theorem UB.sup_right (h : R.UB S d) (T : Read L A) :
    (R ⊔ T).UB (S ⊔ T) d :=
  Internal.Read.UB.sup_right h T

/-! ## Basic costs -/

/-! ## Substitution -/

/-! ## Products, decoupling and fresh variables -/

end Read

/-! ## Reading comparison by defect -/

/-! ## Joint convexity -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

theorem Interp.mono (h : Interp t R₀ R₁ Rm)
    (h₀ : R₀ ≤ S₀) (h₁ : R₁ ≤ S₁) (hm : Sm ≤ Rm) :
    Interp t S₀ S₁ Sm :=
  Internal.Read.Interp.mono h h₀ h₁ hm

theorem interp_of_approx (h : ∀ ε : ℝ, 0 < ε →
    ∃ S₀ S₁ Sm : Read L A, Interp t S₀ S₁ Sm ∧
      S₀.UB R₀ (Asymptotic.const u ε) ∧ S₁.UB R₁ (Asymptotic.const u ε) ∧
      Rm.UB Sm (Asymptotic.const u ε)) :
    Interp t R₀ R₁ Rm :=
  Internal.Read.interp_of_approx h

theorem interp_read_shift [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (P : Probe L I Y) (h : c = (1 - t) • a + t • b) :
    Interp t ((P.shift a).read f : Read L A)
      ((P.shift b).read f) ((P.shift c).read f) :=
  Internal.Read.interp_read_shift hf P h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Cone ProbeCalculus Profile Filter MeasureTheory
open scoped ENNReal Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

theorem LocalModel.bose [Bose] (L : LocalModel B p) : L.BoseLaws := Bose.laws L

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Pack
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

variable {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}
variable {I J : Sector}

namespace Probe

variable [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
variable (P Q : ∀ i, Probe (L i) I (X i))

theorem defect_pack :
    (pack u P).defect (pack u Q) = Asymptotic.pack u v (fun i => (P i).defect (Q i)) :=
  Internal.Probe.defect_pack u P Q

theorem pack_sup : pack u (fun i => P i ⊔ Q i) = pack u P ⊔ pack u Q :=
  Internal.Probe.pack_sup u P Q

theorem pack_inf : pack u (fun i => P i ⊓ Q i) = pack u P ⊓ pack u Q :=
  Internal.Probe.pack_inf u P Q

theorem pack_tap (a : Plane) :
    pack u (fun i => (tap a : Probe (L i) I (X i))) = tap a :=
  Internal.Probe.pack_tap u a

theorem pack_shift (a : Plane) :
    pack u (fun i => (P i).shift a) = (pack u P).shift a :=
  Internal.Probe.pack_shift u P a

theorem pack_pull (a : Plane) (f : ∀ i j, Y i j →+ X i j) :
    pack u (fun i => (P i).pull a (f i)) = (pack u P).pull a (fun z => f z.1 z.2) :=
  Internal.Probe.pack_pull u P a f

theorem pack_res (h : J ≤ I) :
    pack u (fun i => (P i).res J) = (pack u P).res J :=
  Internal.Probe.pack_res u P h

theorem pack_focus (a : Plane) (h : I ≤ J) :
    pack u (fun i => (P i).focus J a) = (pack u P).focus J a :=
  Internal.Probe.pack_focus u P a h

variable {u P Q}

theorem pack_mono (h : ∀ᶠ i in u, P i ≤ Q i) : pack u P ≤ pack u Q :=
  Internal.Probe.pack_mono h

theorem pack_congr (h : ∀ᶠ i in u, P i = Q i) : pack u P = pack u Q :=
  Internal.Probe.pack_congr h

end Probe

namespace Read

variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable (R S : ∀ i, Read (L i) (A i))

theorem pack_sup : pack u (fun i => R i ⊔ S i) = pack u R ⊔ pack u S :=
  Internal.Read.pack_sup u R S

theorem pack_tap (a : Plane) (f : ∀ i j, X i j → Y i j) :
    pack u (fun i => (tap a (f i) : Read (L i) (A i))) =
      tap a (fun z : ι × κ => f z.1 z.2) :=
  Internal.Read.pack_tap u a f

variable {u}

theorem pack_read [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
    (P : ∀ i, Probe (L i) I (Y i))
    {f : ∀ i j, X i j → Y i j}
    (hf : ∀ᶠ i in u, ∀ᶠ j in v, (A i j).Typed I (f i j)) :
    pack u (fun i => ((P i).read (f i) : Read (L i) (A i))) =
      (Probe.pack u P).read (fun z => f z.1 z.2) :=
  Internal.Read.pack_read P hf

variable {R S}

theorem ub_pack {d : ι → Asymptotic v}
    (h : ∀ᶠ i in u, (R i).UB (S i) (d i)) :
    (pack u R).UB (pack u S) (Asymptotic.pack u v d) :=
  Internal.Read.ub_pack h

theorem pack_mono (h : ∀ᶠ i in u, R i ≤ S i) : pack u R ≤ pack u S :=
  Internal.Read.pack_mono h

theorem interp_pack {Rm : ∀ i, Read (L i) (A i)} {t : ℝ}
    (h : ∀ᶠ i in u, Interp t (R i) (S i) (Rm i)) :
    Interp t (pack u R) (pack u S) (pack u Rm) :=
  Internal.Read.interp_pack h

end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Radial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {a b t : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}

lemma Radial.inf₂ (hf : Radial a f) (hg : Radial b g) :
    Radial (min a b) (fun r => min (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.min measurable_snd) min_le_min

lemma Radial.inf (hf : Radial a f) (hg : Radial a g) :
    Radial a (fun r => min (f r) (g r)) :=
  min_self a ▸ hf.inf₂ hg

lemma Radial.hinge (a b : ℝ) (ht : 0 < t) :
    Radial a (fun r => max a (b - t / r)) := by
  refine ⟨by fun_prop, fun _ _ => le_max_left .., ⟨max a b, ?_⟩, ?_⟩
  · exact fun _ hr => max_le_max_left _ (sub_le_self _ (div_nonneg ht.le hr.le))
  · have h : Tendsto (fun r => t / r) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ht
    filter_upwards [h.eventually (eventually_ge_atTop (b - a))] with r hr
    exact max_eq_left (sub_le_comm.mpr hr)

lemma Radial.integrable (hf : Radial a f) {μ : Measure ℝ}
    (hp : ∀ᵐ r ∂μ, 0 < r) (hμ : ∀ l, 0 < l → μ (Ici l) < ∞) :
    Integrable (fun r => f r - a) μ := by
  obtain ⟨l, hl, h⟩ := hf.lower
  exact hf.integrable_of_support hp measurableSet_Ici (hμ l hl)
    fun r hr hlo => h r hr (not_le.mp hlo)

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Covers
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open Set

variable {q a : ℝ} {s s' : Set ℝ}

lemma Covers.finite_tail (h : Covers q s) (hq : 1 < q) (hs : IsBand s) :
    ∃ A > 0, ∀ D : ℝ, ∃ N : ℕ, ∀ r ∈ Icc A D, ∃ n < N, r / q ^ n ∈ s := by
  have hq0 := zero_lt_one.trans hq
  obtain ⟨l, u, hl, _, hs'⟩ := hs.compactRange
  obtain ⟨A, hA⟩ := exists_gt (max u 0)
  obtain ⟨hAu, hA0⟩ := max_lt_iff.mp hA
  refine ⟨A, hA0, fun D => ?_⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (D / l) hq
  rw [div_lt_iff₀ hl] at hN
  refine ⟨N, fun r hr => ?_⟩
  obtain ⟨k, hk⟩ := h r (hA0.trans_le hr.1)
  obtain ⟨h₁, h₂⟩ := hs' hk
  have hk0 : k ≤ 0 := by
    by_contra! hk0
    have hr' : r ≤ q ^ k * r :=
      le_mul_of_one_le_left (hA0.trans_le hr.1).le (one_le_zpow₀ hq.le hk0.le)
    exact (hr'.trans h₂).not_gt (hAu.trans_le hr.1)

  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
  rw [zpow_neg, zpow_natCast, ← div_eq_inv_mul] at hk h₁
  refine ⟨n, ?_, hk⟩
  rw [le_div_iff₀' (pow_pos hq0 _)] at h₁
  by_contra! hn
  exact hN.not_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le hn) hl.le).trans
    (h₁.trans hr.2))

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Energy
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open Cone

variable {I J K : Sector} {f g h f' g' h' : ℝ → ℝ}

lemma weight_mono {r : ℝ} (hr : 0 ≤ r) (h : ∀ r, 0 < r → f r ≤ g r) : r * f r ≤ r * g r := by
  rcases hr.eq_or_lt with rfl|hr
  · simp
  · exact mul_le_mul_of_nonneg_left (h r hr) hr.le

lemma EnergyLe.mono (e : EnergyLe I J K f g h)
    (hf : ∀ r, 0 < r → f r ≤ f' r) (hg : ∀ r, 0 < r → g r ≤ g' r)
    (hh : ∀ r, 0 < r → h' r ≤ h r) : EnergyLe I J K f' g' h' := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  exact (weight_mono hr.le hh).trans ((e x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs).trans
    (add_le_add (weight_mono h₁ hf) (weight_mono h₂ hg)))

lemma EnergyLe.const (t : ℝ) : EnergyLe I J K (fun _ => t) (fun _ => t) (fun _ => t) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hadd _
  rw [← add_mul, hadd]

lemma EnergyLe.add (e : EnergyLe I J K f g h) (e' : EnergyLe I J K f' g' h') :
    EnergyLe I J K (fun r => f r + f' r) (fun r => g r + g' r) (fun r => h r + h' r) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  rw [mul_add, mul_add, mul_add, add_add_add_comm]
  exact add_le_add (e x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs)
    (e' x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs)

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Raster
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Profile Cone ProbeCalculus MeasureTheory Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

theorem raster_choice (h : ∃ W, L.RasterLaws W) : L.RasterLaws L.raster :=
  Classical.epsilon_spec h

end OAI.NumberTheory.Beal.LocalModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Definitions
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)

lemma win_def (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Z.win I S a f = Probe.pack Z.u (fun i => (Z.lab i).raster I S a (fun r => f (Z.b i * r))) := by
  rw [win]

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterBasic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h s t k : ℝ} {f g j : ℝ → ℝ}

lemma radial_line (hs : 0 < s) : Radial a (line a b s) :=
  .hinge _ _ hs

lemma radial_bend_pos (hf : Radial a f) (hk : 0 < k) :
    Radial h (bend h k f) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine (Radial.hinge h M hk).of_le ?_ (fun _ _ => le_max_left ..)
    (fun r hr => max_le_max_left _ (sub_le_sub_right (hM r hr) _))
  unfold bend
  exact measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id'))

lemma radial_bend (hf : Radial a f) (hh : a ≤ h) (hk : 0 ≤ k) :
    Radial h (bend h k f) := by
  obtain hk | rfl := hk.lt_or_eq
  · exact radial_bend_pos hf hk
  · unfold bend
    simpa only [zero_div, sub_zero] using hf.raise hh

/-- Two successive bends. -/
lemma bend_bend (hh : a ≤ h) (hk : 0 ≤ k) {r : ℝ} (hr : 0 < r) :
    bend h k (bend a s f) r = bend h (s + k) f r := by
  unfold bend
  rw [← max_sub_sub_right, ← max_assoc, max_eq_left ((sub_le_self a (div_nonneg hk hr.le)).trans hh),
    sub_sub, add_div]

lemma bend_sup (h k : ℝ) (f g : ℝ → ℝ) :
    bend h k (f ⊔ g) = bend h k f ⊔ bend h k g := by
  funext r
  simp only [bend, Pi.sup_apply, ← max_sub_sub_right]
  ac_rfl

lemma bend_shift (h k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    bend (h + t) k (fun r => f r + t) = fun r => bend h k f r + t := by
  funext r; unfold bend
  rw [add_sub_right_comm, max_add_add_right]

/-! ### Bose costs -/

variable (μ : Measure ℝ)

lemma cost_nonneg : 0 ≤ cost μ f g := integral_nonneg fun _ => le_max_right ..

lemma cost_shift (f g : ℝ → ℝ) (t : ℝ) :
    cost μ (fun r => f r + t) (fun r => g r + t) = cost μ f g := by simp [cost]

section
variable [Spectrum μ]

lemma integral_congr (h : ∀ r, 0 < r → f r = g r) : ∫ r, f r ∂μ = ∫ r, g r ∂μ :=
  integral_congr_ae (Spectrum.positive.mono h)

lemma cost_congr {F G : ℝ → ℝ}
    (h : ∀ r, 0 < r → max (f r - g r) 0 = max (F r - G r) 0) :
    cost μ f g = cost μ F G :=
  integral_congr μ h

lemma cost_of_le (h : ∀ r, 0 < r → f r ≤ g r) : cost μ f g = 0 := by
  rw [← cost_self μ g]
  exact cost_congr μ fun r hr => by rw [max_eq_right (sub_nonpos.mpr (h r hr)), sub_self, max_self]

lemma integral_le (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ r, 0 < r → f r ≤ g r) : ∫ r, f r ∂μ ≤ ∫ r, g r ∂μ :=
  integral_mono_ae hf hg (Spectrum.positive.mono h)

lemma cost_of_ge (h : ∀ r, 0 < r → g r ≤ f r) :
    cost μ f g = ∫ r, f r - g r ∂μ :=
  integral_congr μ fun r hr => max_eq_left (sub_nonneg.mpr (h r hr))

lemma cost_base (hf : Radial a f) :
    cost μ f (fun _ => a) = ∫ r, f r - a ∂μ :=
  cost_of_ge μ fun _ hr => hf.le hr

lemma integrable_base (hf : Radial a f) :
    Integrable (fun r => f r - a) μ :=
  hf.integrable Spectrum.positive Spectrum.tail

lemma cost_int_of_le (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b) :
    Integrable (fun r => max (f r - g r) 0) μ := by
  apply (integrable_base μ hf).mono'
    ((hf.measurable.sub hg.measurable).max measurable_const).aestronglyMeasurable
  filter_upwards [Spectrum.positive (μ := μ)] with r hr
  change ‖max (f r - g r) 0‖ ≤ f r - a
  rw [Real.norm_of_nonneg (le_max_right ..)]
  exact max_le (sub_le_sub_left (hab.trans (hg.le hr)) _) (sub_nonneg.mpr (hf.le hr))

lemma cost_int (hf : Radial a f) (hg : Radial a g) :
    Integrable (fun r => max (f r - g r) 0) μ :=
  cost_int_of_le μ hf hg le_rfl

lemma cost_triangle (hf : Radial a f) (hg : Radial a g) (hj : Radial a j) :
    cost μ f j ≤ cost μ f g + cost μ g j := by
  rw [cost, cost, cost, ← integral_add (cost_int μ hf hg) (cost_int μ hg hj)]
  apply integral_le μ (cost_int μ hf hj) ((cost_int μ hf hg).add (cost_int μ hg hj))
  exact fun _ _ => max_le
    (le_trans (sub_add_sub_cancel _ _ _).symm.le (add_le_add (le_max_left ..) (le_max_left ..)))
    (add_nonneg (le_max_right ..) (le_max_right ..))

lemma cost_bend_le (hf : Radial a f) (hg : Radial a g) (hh : a ≤ h) (hk : 0 ≤ k) :
    cost μ (bend h k f) (bend h k g) ≤ cost μ f g := by
  apply integral_le μ (cost_int μ (radial_bend hf hh hk) (radial_bend hg hh hk)) (cost_int μ hf hg)
  intro r _
  apply max_le _ (le_max_right ..)
  unfold bend
  rw [← max_sub_sub_right]
  exact max_le
    ((sub_nonpos.mpr (le_max_left ..)).trans (le_max_right ..))
    ((sub_le_sub_left (le_max_right ..) _).trans (by rw [sub_sub_sub_cancel_right]; exact le_max_left ..))

lemma cost_mono_measure (hf : Radial a f) (hg : Radial a g) {ν : Measure ℝ} (h : ν ≤ μ) :
    cost ν f g ≤ cost μ f g :=
  integral_mono_measure h (Eventually.of_forall fun _ => le_max_right ..) (cost_int μ hf hg)

lemma cost_sup_add_inf (hf : Radial a f) (hg : Radial a g) :
    cost μ (f ⊔ g) (fun _ => a) + cost μ (f ⊓ g) (fun _ => a) =
      cost μ f (fun _ => a) + cost μ g (fun _ => a) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  have hi : Radial a (f ⊓ g) := hf.inf hg
  rw [cost_base μ hs, cost_base μ hi, cost_base μ hf, cost_base μ hg,
    ← integral_add (integrable_base μ hs) (integrable_base μ hi),
    ← integral_add (integrable_base μ hf) (integrable_base μ hg)]
  apply integral_congr
  intro r _
  rw [Pi.sup_apply, Pi.inf_apply, sub_add_sub_comm, max_add_min, ← sub_add_sub_comm]

lemma cost_eq_sub (hf : Radial a f) (hg : Radial a g) :
    cost μ f g = cost μ (f ⊔ g) (fun _ => a) - cost μ g (fun _ => a) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  rw [cost_base μ hs, cost_base μ hg,
    ← integral_sub (integrable_base μ hs) (integrable_base μ hg)]
  apply integral_congr
  intro r _
  rw [Pi.sup_apply, sub_sub_sub_cancel_right, ← max_sub_sub_right, sub_self]

end

/-! ### Shape measure -/

section
variable [Bose]

instance instSpectrumμShape : Spectrum (L.μShape I S b) where
  positive := Measure.ae_sum_iff.mpr fun _ =>
    ae_mono (L.bose.μ_le_logHaar _ _) logHaar_ae_pos
  tail l hl := by
    let := Fintype.ofFinite S.D
    rw [μShape, Measure.sum_apply _ measurableSet_Ici, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => L.bose.μ_Ici_lt_top _ _ hl

lemma μ_mono (h : J ≤ I) : L.μ J b ≤ L.μ I b := by
  induction h using Sector.subsector_induction with
  | self => exact le_rfl
  | split v _ _ ih =>
    apply ih.trans
    rcases v with v | v <;> rw [L.bose.μ_split v]
    · intro s; rw [Measure.add_apply]; exact le_self_add
    · intro s; rw [Measure.add_apply]; exact le_add_self

lemma μShape_mono (h : J ≤ I) : L.μShape J S b ≤ L.μShape I S b := by
  let := Fintype.ofFinite S.D
  rw [μShape, μShape, Measure.sum_fintype, Measure.sum_fintype]
  exact Finset.sum_le_sum fun _ _ => μ_mono h

end

lemma up_le (hh : a ≤ h) : ∀ r ∈ I, temp r (up a) ≤ temp r (up h) := by
  intros; simpa using hh

local notation "Q" => q L I S

section
variable [Bose]

lemma tap_le_q (hs : 0 ≤ s) : Probe.tap (up a) ≤ Q a b s :=
  L.bose.tap_le_query hs

lemma q_floor (hs : 0 ≤ s) (hh : a ≤ h) :
    Q a b s ⊔ Probe.tap (up h) = Q h b s :=
  L.bose.query_floor hs (up_le hh)

lemma q_le_tap (hs : 0 ≤ s) (ha : a ≤ h) (hb : b ≤ h) :
    Q a b s ≤ Probe.tap (up h) :=
  (L.bose.query_le_taps hs).trans
    (sup_le (Probe.tap_mono (up_le ha)) (Probe.tap_mono (up_le hb)))

lemma q_eq_tap (hs : 0 ≤ s) (h : b ≤ a) :
    Q a b s = Probe.tap (up a) :=
  le_antisymm (q_le_tap hs le_rfl h) (tap_le_q hs)

lemma q_mono (hb : b ≤ h) (ht : 0 ≤ t) (hs : t ≤ s) :
    Q a b s ≤ Q a h t :=
  L.bose.query_mono ht hs (up_le hb)

lemma shift_q (hs : 0 ≤ s) (t : ℝ) :
    (Q a b s).shift (up t) = Q (a + t) (b + t) s := by
  unfold q
  rw [L.bose.shift_query hs, up_add, up_add]

lemma res_q (hs : 0 ≤ s) (h : J ≤ I) : (Q a b s).res J = q L J S a b s :=
  L.bose.res_query hs h

lemma cap_q (hs : 0 < s) :
    (Q a b s).cap (up a) =
      Asymptotic.const (U B) (cost (L.μShape I S 1) (line a b s) (fun _ => a)) := by
  let := Fintype.ofFinite S.D
  have he : cost (L.μShape I S 1) (line a b s) (fun _ => a) =
      ∫ r, max (b - a - s / r) 0 ∂L.μShape I S 1 := by
    rw [cost_base _ (radial_line hs)]
    refine integral_congr _ fun r _ => ?_
    unfold line bend
    rw [← max_sub_sub_right, sub_self, sub_right_comm, max_comm]
  unfold q
  rw [he, μShape, Measure.sum_fintype,
    integral_finsetSum_measure (fun _ _ => L.bose.integrable_hinge _ _ _ hs),
    map_sum, L.bose.cap_query S hs.le]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hw : (0 : ℝ) < S.w d := by exact_mod_cast S.pos d
  simpa only [up_sub, add_sub_cancel, div_one, div_div_eq_mul_div, mul_comm s]
    using L.bose.cap_ask I (up a) (b - a) (one_div_pos.mpr hw) hs

lemma defect_q_tap (hs : 0 < s) (hh : a ≤ h) :
    (Q a b s).defect (Probe.tap (up h)) =
      Asymptotic.const (U B) (cost (L.μShape I S 1) (line a b s) (fun _ => h)) := by
  rw [Probe.defect, q_floor hs.le hh, ← Probe.cap, cap_q hs]
  refine congrArg _ (cost_congr _ fun r _ => ?_)
  unfold line bend
  rw [← max_sub_sub_right, ← max_sub_sub_right]
  grind

end

/-! ### Pulls and scalars -/

section
variable {α : Type} {u : Ultrafilter α} {s : Series u}
  {X Y Z : α → Type}
  [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
  [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]

lemma probe_ext {P R : Probe s I X}
    (h : ∀ (W : World s) x, W.Has P x ↔ W.Has R x) : P = R :=
  le_antisymm (Probe.le_iff.mpr fun W x => (h W x).mpr) (Probe.le_iff.mpr fun W x => (h W x).mp)

lemma pull_id (P : Probe s I X) (a : Plane) :
    P.pull a (fun i => AddMonoidHom.id (X i)) = P ⊔ Probe.tap a := by
  apply probe_ext
  intro W x
  rw [World.has_pull, World.has_sup]
  exact and_comm

lemma pull_comp (P : Probe s I Z) (a : Plane) (g : ∀ i, Y i →+ Z i)
    (f : ∀ i, X i →+ Y i) (j : ∀ i, X i →+ Z i)
    (h : ∀ᶠ i in u, ∀ x, g i (f i x) = j i x) :
    (P.pull a g).pull a f = P.pull a j := by
  apply probe_ext
  intro W x
  rw [World.has_pull, World.has_pull, World.has_pull, and_congr_right_iff]
  intro hx
  rw [and_iff_right]
  · have he : ∀ᶠ i in u, (fun w => g i (f i (x i w))) = (fun w => j i (x i w)) :=
      h.mono fun _ hi => funext fun _ => hi _
    exact ⟨fun hx => hx.congr he, fun hx => hx.congr (he.mono fun _ => Eq.symm)⟩
  · rw [World.has_tap] at hx ⊢
    exact ⟨hx.1.map _, hx.2.map _⟩

end

variable {c d : B}

lemma Score.nonneg (hc : Score L c k) : 0 ≤ k := by
  simpa [hc.av] using L.av_le_one hc.mem

lemma Score.mul (hc : Score L c k) (hd : Score L d t) : Score L (c * d) (k + t) := by
  refine ⟨L.O.mul_mem hc.mem hd.mem, ?_⟩
  rw [map_mul, hc.av, hd.av, neg_add, Real.exp_add]

lemma score_one : Score L 1 0 :=
  ⟨L.O.one_mem, by simp⟩

lemma exists_score (L : LocalModel B p) (hk : 0 < k) : ∃ c, Score L c k := by
  obtain ⟨c, hc⟩ := L.onto _ (Real.exp_pos (-k))
  exact ⟨c, L.mem_O_of_lt (by simpa [hc] using hk), hc⟩

lemma pull_one (P : L.Screen I S) (a : ℝ) :
    P.pull (up a) (sc L S 1) = P ⊔ Probe.tap (up a) := by
  rw [← pull_id]
  congr 1
  funext i
  ext x
  simp [sc]

lemma pull_sc_mul (hc : Score L c k) (hd : Score L d t) (P : L.Screen I S) (a : ℝ) :
    (P.pull (up a) (sc L S c)).pull (up a) (sc L S d) =
      P.pull (up a) (sc L S (c * d)) := by
  apply pull_comp
  filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd x
  rw [sc, sc, sc, L.red_mul hc hd, S.scale_mul_apply]

lemma pull_sc_raise (hh : a ≤ h) (P : L.Screen I S) (c : B) :
    P.pull (up h) (sc L S c) = P.pull (up a) (sc L S c) ⊔ Probe.tap (up h) :=
  Probe.pull_raise _ _ (up_le hh)

lemma pull_sc_sup_tap (hh : a ≤ h) (P : L.Screen I S) (c : B) :
    (P ⊔ Probe.tap (up a)).pull (up h) (sc L S c) = P.pull (up h) (sc L S c) := by
  rw [Probe.pull_sup, sup_eq_left]
  exact (Probe.pull_mono _ (Probe.tap_mono (up_le hh))).trans
    ((Probe.pull_tap _ _).le.trans (Probe.tap_le_pull _ _ _))

lemma pull_q [Bose] (hc : Score L c k) (hs : 0 ≤ s) :
    (Q a b s).pull (up a) (sc L S c) = Q a b (s + k) :=
  L.bose.pull_query_scale hs hc.mem hc.av

end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterExpression
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "Q" => q L I S
local notation "C" => Asymptotic.const (U B)
local notation "ν" => L.μShape I S 1

lemma le_const_of_tendsto {α β : Type*} {u : Ultrafilter α} {x : Asymptotic u}
    {l : Filter β} [l.NeBot] {y : β → ℝ} (hy : Tendsto y l (𝓝 a))
    (h : ∀ᶠ i in l, x ≤ Asymptotic.const u (y i)) :
    x ≤ Asymptotic.const u a := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨i, hi, hy⟩ := (h.and (hy.eventually (ge_mem_nhds (lt_add_of_pos_right a hε)))).exists
  rw [← map_add]
  exact hi.trans (Asymptotic.const_le.mpr hy)

lemma tendsto_cost (μ : Measure ℝ) [Spectrum μ]
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {j : α → ℝ → ℝ}
    (hf : Radial a f) (hj : ∀ᶠ i in l, Measurable (j i) ∧ ∀ r, 0 < r → a ≤ j i r)
    (h : ∀ r, 0 < r → Tendsto (fun i => max (f r - j i r) 0) l (𝓝 (max (f r - g r) 0))) :
    Tendsto (fun i => cost μ f (j i)) l (𝓝 (cost μ f g)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (integrable_base μ hf)
    (Spectrum.positive.mono h)
  · exact hj.mono fun i hi =>
      ((hf.measurable.sub hi.1).max measurable_const).aestronglyMeasurable
  · refine hj.mono fun i hi => Spectrum.positive.mono fun r hr => ?_
    rw [Real.norm_of_nonneg (le_max_right ..)]
    exact max_le (sub_le_sub_left (hi.2 r hr) _) (sub_nonneg.mpr (hf.le hr))

lemma clip_hi : clip a (f ⊔ g) = clip a f ⊔ clip a g := by
  funext r; simp only [Pi.sup_apply, clip]; ac_rfl

lemma clip_lo : clip a (f ⊓ g) = clip a f ⊓ clip a g :=
  funext fun _ => sup_inf_left ..

lemma clip_atom : clip a (fun u => b - s * u) = line a b s :=
  funext fun r => by rw [clip, line, bend, div_eq_mul_inv]

namespace Span

lemma radial (hf : Span a f P) : Radial h (clip h f) := by
  induction hf with
  | atom hs => rw [clip_atom]; exact radial_line hs
  | hi _ _ x y => rw [clip_hi]; exact x.sup y
  | lo _ _ x y => rw [clip_lo]; exact x.inf y

lemma anti (hf : Span a f P) : Antitone f := by
  induction hf with
  | atom hs => exact fun _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_left h hs.le) _
  | hi _ _ x y => exact x.max y
  | lo _ _ x y => exact x.min y

lemma cross (hf : Span a f P) (h : ℝ) : ∃ u, f u = h := by
  induction hf with
  | @atom b s hs =>
    exact ⟨(b - h) / s, by dsimp only;  rw [mul_div_cancel₀ (b - h) hs.ne', sub_sub_cancel]⟩
  | hi hf hg x y =>
    obtain ⟨x, rfl⟩ := x
    obtain ⟨y, hy⟩ := y
    rcases le_total y x with h | h
    · exact ⟨x, max_eq_left ((hg.anti h).trans_eq hy)⟩
    · exact ⟨y, (max_eq_right ((hf.anti h).trans_eq hy.symm)).trans hy⟩
  | lo hf hg x y =>
    obtain ⟨x, rfl⟩ := x
    obtain ⟨y, hy⟩ := y
    rcases le_total x y with h | h
    · exact ⟨x, min_eq_left (hy.ge.trans (hg.anti h))⟩
    · exact ⟨y, (min_eq_right (hy.le.trans (hf.anti h))).trans hy⟩

lemma lipschitz (hf : Span a f P) : ∀ᶠ s in atTop, Monotone (fun u => f u + s * u) := by
  induction hf with
  | @atom b t _ =>
    filter_upwards [eventually_ge_atTop t] with s hs x y h
    dsimp only
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]
  | hi _ _ x y =>
    filter_upwards [x, y] with s x y
    simpa only [Pi.sup_apply, ← max_add_add_right] using x.max y
  | lo _ _ x y =>
    filter_upwards [x, y] with s x y
    simpa only [Pi.inf_apply, ← min_add_add_right] using x.min y

variable [Bose]

lemma tap_le (hf : Span a f P) : Probe.tap (up a) ≤ P := by
  induction hf with
  | atom hs => exact tap_le_q hs.le
  | hi _ _ x _ => exact x.trans le_sup_left
  | lo _ _ x y => exact le_inf x y

lemma res (hf : Span a f P) (h : J ≤ I) : Span a f (P.res J) := by
  induction hf with
  | atom hs => rw [res_q hs.le h]; exact atom hs
  | hi _ _ x y => rw [Probe.res_sup _ _ h]; exact hi x y
  | lo _ _ x y => rw [Probe.res_inf _ _ h]; exact lo x y

omit [Bose] in
lemma adjust (hf : Span a f P) (h : ∀ r, f r = g r) : Span a g P :=
  funext h ▸ hf

lemma shift (hf : Span a f P) (t : ℝ) :
    Span (a + t) (fun u => f u + t) (P.shift (up t)) := by
  induction hf with
  | atom hs =>
    rw [shift_q hs.le]
    exact (atom hs).adjust fun u => add_sub_right_comm ..
  | hi _ _ x y =>
    rw [Probe.shift_sup]
    exact (hi x y).adjust fun _ => max_add_add_right ..
  | lo _ _ x y =>
    rw [Probe.shift_inf]
    exact (lo x y).adjust fun _ => min_add_add_right ..

lemma majorant (hf : Span a f P) (hh : a ≤ h) {u : ℝ} (hu : f u ≤ h) :
    ∀ᶠ s in atTop, P ≤ Q h (h + s * u) s := by
  induction hf with
  | hi _ _ x y =>
    obtain ⟨x', y'⟩ := max_le_iff.mp hu
    filter_upwards [x x', y y'] with s x y using sup_le x y
  | lo _ _ x y =>
    rcases min_le_iff.mp hu with h | h
    · exact (x h).mono fun _ x => inf_le_left.trans x
    · exact (y h).mono fun _ y => inf_le_right.trans y
  | @atom b t ht =>
    filter_upwards [eventually_ge_atTop t] with s hts
    have hs := ht.trans_le hts
    have hfrac : t / s ∈ Icc (0 : ℝ) 1 := ⟨(div_pos ht hs).le, (div_le_one hs).mpr hts⟩
    calc
      _ ≤ Q h b t := le_sup_left.trans_eq (q_floor ht.le hh)
      _ ≤ Q h (h + t * u) t := q_mono (sub_le_iff_le_add.mp hu) ht.le le_rfl
      _ ≤ Q h h 0 ⊔ Q h (h + s * u) s := by
        have he : (1 - t / s) * h + t / s * (h + s * u) = h + t * u := by
          rw [mul_add, ← mul_assoc _ s u, div_mul_cancel₀ _ hs.ne']
          ring
        have H := L.bose.query_interp (I := I) (S := S) (a := up h)
          (c := up h) (d := up (h + s * u)) le_rfl hs.le hfrac
        rw [← up_mul, ← up_mul, ← up_add, he, mul_zero, zero_add, div_mul_cancel₀ _ hs.ne'] at H
        exact H
      _ ≤ _ := by rw [q_eq_tap le_rfl le_rfl]; exact sup_le (tap_le_q hs.le) le_rfl

lemma le_tap (hf : Span a f P) (hh : a ≤ h) (hu : f 0 ≤ h) :
    P ≤ Probe.tap (up h) := by
  obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop 0).and (hf.majorant hh hu)).exists
  rwa [mul_zero, add_zero, q_eq_tap hs le_rfl] at hs'

omit [Bose] in
lemma layer_mono {X Y : L.Screen I S} (h : P ≤ R) (hxy : X ≤ Y) :
    P.defect X - P.defect Y ≤ R.defect X - R.defect Y := by
  have e : ∀ Z, R.defect (P ⊔ Z) = R.defect Z - P.defect Z := by
    intro Z; unfold Probe.defect
    rw [← sup_assoc, sup_eq_left.mpr h, sub_sub_sub_cancel_right]
  have he : R.defect (P ⊔ Y) ≤ R.defect (P ⊔ X) :=
    Probe.defect_mono le_rfl (sup_le_sup_left hxy _)
  rw [e, e] at he
  linear_combination (norm := abel_nf) he
  exact le_rfl

omit [Bose] in
lemma layer_pt {u r δ : ℝ} (hf : Antitone f) (hu : f u = h) (hs : 0 ≤ s) (hd : 0 ≤ δ) :
    max (line h (h + s * u) s r - h) 0 - max (line h (h + s * u) s r - (h + δ)) 0 ≤
      max (clip b f r - (h - δ)) 0 - max (clip b f r - h) 0 := by
  rcases le_total r⁻¹ u with hl | hr
  · have : h ≤ clip b f r := (hu.ge.trans (hf hl)).trans (le_max_right ..)
    grind
  · have : line h (h + s * u) s r = h :=
      max_eq_left (by rw [div_eq_mul_inv, sub_le_iff_le_add]
                      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hs))
    grind

/-- The upper estimate on capacity. At mesh `δ`, we lag the floor in
the comparison integral by `δ`; then the bound follows layer by layer
without Riemann sums. -/
lemma lag (hf : Span a f P) {δ : ℝ} (hd : 0 < δ) (hb : b ≤ a - δ) (hh : a ≤ h) :
    P.defect (Probe.tap (up h)) ≤ C (cost ν (clip b f) (fun _ => h - δ)) := by
  obtain ⟨n, hn⟩ := Archimedean.arch (f 0 - h) hd
  induction n generalizing h with
  | zero =>
    rw [zero_smul, sub_nonpos] at hn
    rw [Probe.defect_eq_zero.mpr (hf.le_tap hh hn)]
    exact Asymptotic.const_nonneg.mpr (cost_nonneg ν)
  | succ n ih =>
    have hh' : h ≤ h + δ := le_add_of_nonneg_right hd.le
    specialize ih (hh.trans hh') (by rw [← sub_sub, sub_le_iff_le_add, ← succ_nsmul]; exact hn)
    rw [add_sub_cancel_right] at ih
    apply sub_le_sub_iff_right _ |>.mp
    apply le_trans _ (sub_le_sub_left ih _)
    obtain ⟨u, hu⟩ := hf.cross h
    obtain ⟨s, hs, hq⟩ := ((eventually_gt_atTop 0).and (hf.majorant hh hu.le)).exists
    apply (layer_mono hq (Probe.tap_mono (up_le hh'))).trans
    rw [defect_q_tap hs le_rfl, defect_q_tap hs hh', ← map_sub, ← map_sub, Asymptotic.const_le]
    have hb' : b ≤ h - δ := hb.trans (sub_le_sub_right hh _)
    have hr : Radial h (line h (h + s * u) s) := radial_line hs
    have h₁ := cost_int ν hr (.const _)
    have h₂ := cost_int_of_le ν hr (.const _) hh'
    have h₃ := cost_int_of_le ν hf.radial (.const _) hb'
    have h₄ := cost_int_of_le ν hf.radial (.const _) (hb'.trans (sub_le_self _ hd.le))
    unfold cost
    rw [← integral_sub h₁ h₂, ← integral_sub h₃ h₄]
    exact integral_le ν (h₁.sub h₂) (h₃.sub h₄) fun _ _ => layer_pt hf.anti hu hs.le hd.le

lemma cap_le (hf : Span a f P) :
    P.cap (up a) ≤ C (cost ν (clip a f) (fun _ => a)) := by
  obtain ⟨b, hb⟩ := exists_lt a
  have he : cost ν (clip a f) (fun _ => a) = cost ν (clip b f) (fun _ => a) := by
    refine cost_congr _ fun _ _ => ?_
    unfold clip
    grind
  rw [he, ← Probe.defect_tap_right hf.tap_le]
  have hl : Tendsto (fun δ => a - δ) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (@tendsto_id ℝ (𝓝 0)).const_sub a
  have hb' := hl.eventually (le_mem_nhds hb)
  refine le_const_of_tendsto (tendsto_cost _ hf.radial
    (hb'.mono fun δ hd => ⟨measurable_const, fun _ _ => hd⟩)
    (fun _ _ => (hl.const_sub _).max tendsto_const_nhds)) ?_
    (y := fun δ => cost ν (clip b f) (fun _ => a - δ))
  exact (hb'.and self_mem_nhdsWithin).mono fun _ hd => hf.lag hd.2 hd.1 le_rfl

private lemma cap_step (hf : Span a f P) (hg : Span a g R)
    (hp : P.cap (up a) = C (cost ν (clip a f) (fun _ => a)))
    (hr : R.cap (up a) = C (cost ν (clip a g) (fun _ => a))) :
    (P ⊔ R).cap (up a) = C (cost ν (clip a (f ⊔ g)) (fun _ => a)) ∧
    (P ⊓ R).cap (up a) = C (cost ν (clip a (f ⊓ g)) (fun _ => a)) := by
  apply (add_eq_add_iff_eq_and_eq (hi hf hg).cap_le (lo hf hg).cap_le).mp
  rw [← map_add, clip_hi, clip_lo, cost_sup_add_inf _ hf.radial hg.radial, map_add, ← hp, ← hr]
  unfold Probe.cap
  rw [sub_add_sub_comm, Probe.len_sup_add_len_inf, ← sub_add_sub_comm]

lemma cap (hf : Span a f P) :
    P.cap (up a) = C (cost ν (clip a f) (fun _ => a)) := by
  induction hf with
  | atom hs => rw [clip_atom]; exact cap_q hs
  | hi hf hg x y => exact (cap_step hf hg x y).1
  | lo hf hg x y => exact (cap_step hf hg x y).2

lemma defect (hf : Span a f P) (hg : Span a g R) :
    P.defect R = C (cost ν (clip a f) (clip a g)) := by
  rw [cost_eq_sub ν hf.radial hg.radial, map_sub, ← clip_hi, ← (hi hf hg).cap, ← hg.cap]
  unfold Probe.defect Probe.cap
  rw [sub_sub_sub_cancel_right]

lemma pull_le (hf : Span a f P) (hh : a ≤ h) (hc : Score L c k) :
    ∃ R, Span h (fun u => f u - k * u) R ∧ P.pull (up h) (sc L S c) ≤ R := by
  induction hf with
  | atom hs =>
    rw [pull_sc_raise hh, pull_q hc hs.le, q_floor (add_nonneg hs.le hc.nonneg) hh]
    exact ⟨_, (atom (add_pos_of_pos_of_nonneg hs hc.nonneg)).adjust
      (fun u => by dsimp only; rw [add_mul, sub_sub]), le_rfl⟩
  | hi _ _ x y =>
    obtain ⟨_, hx, hx'⟩ := x
    obtain ⟨_, hy, hy'⟩ := y
    rw [Probe.pull_sup]
    exact ⟨_, (hi hx hy).adjust (fun _ => max_sub_sub_right ..), sup_le_sup hx' hy'⟩
  | lo _ _ x y =>
    obtain ⟨_, hx, hx'⟩ := x
    obtain ⟨_, hy, hy'⟩ := y
    exact ⟨_, (lo hx hy).adjust (fun _ => min_sub_sub_right ..), le_inf
      ((Probe.pull_mono _ inf_le_left).trans hx') ((Probe.pull_mono _ inf_le_right).trans hy')⟩

omit [Bose] in
/-- Comparing with a steep line through a crossing point.
At frequencies at or to the left of the crossing (in
inverse-frequency coordinates), both curves lie above the floor
after the bend, and the line dominates; to the right both lie below,
with ordering reversed. -/
lemma through {x r : ℝ}
    (hh : a ≤ h) (hk : 0 ≤ k) (ha : Antitone (fun u => f u - k * u))
    (hx : f x - k * x = h) (hs : Monotone (fun u => f u + s * u))
    (hb : b = f x + s * x) (hr : 0 < r) :
    max (clip a (fun u => b - s * u) r - clip a f r) 0 =
      (clip h (fun u => b - (s + k) * u) r - h) - (clip h (fun u => f u - k * u) r - h) := by
  simp only [clip]
  rw [add_mul, ← sub_sub, sub_sub_sub_cancel_right]
  rcases le_total r⁻¹ x with hl | hl
  · have h₁ : h ≤ f r⁻¹ - k * r⁻¹ := hx.ge.trans (ha hl)
    have h₂ : f r⁻¹ ≤ b - s * r⁻¹ := le_sub_iff_add_le.mpr ((hs hl).trans_eq hb.symm)
    have h₃ : a ≤ f r⁻¹ :=
      hh.trans (h₁.trans (sub_le_self _ (mul_nonneg hk (inv_nonneg.mpr hr.le))))
    rw [max_eq_right h₃, max_eq_right (h₃.trans h₂), max_eq_right h₁,
      max_eq_right (h₁.trans (sub_le_sub_right h₂ _)),
      sub_sub_sub_cancel_right, max_eq_left (sub_nonneg.mpr h₂)]
  · have h₁ : f r⁻¹ - k * r⁻¹ ≤ h := (ha hl).trans_eq hx
    have h₂ : b - s * r⁻¹ ≤ f r⁻¹ := sub_le_iff_le_add.mpr (hb.le.trans (hs hl))
    rw [max_eq_left h₁, max_eq_left ((sub_le_sub_right h₂ _).trans h₁), sub_self,
      max_eq_right (sub_nonpos.mpr (max_le_max_left _ h₂))]

lemma pull (hf : Span a f P) (hh : a ≤ h) (hc : Score L c k) :
    Span h (fun u => f u - k * u) (P.pull (up h) (sc L S c)) := by
  obtain ⟨R, hg, hl⟩ := hf.pull_le hh hc
  suffices R.len ≤ (P.pull (up h) (sc L S c)).len by
    rwa [Probe.eq_of_len_le hl this]
  obtain ⟨x, hx⟩ := hg.cross h
  obtain ⟨s, hpos, hs⟩ := ((eventually_gt_atTop 0).and hf.lipschitz).exists
  let b := f x + s * x
  have hk := add_pos_of_pos_of_nonneg hpos hc.nonneg
  have hq : Span a (fun u => b - s * u) (Q a b s) := atom hpos
  have hq' : Span h (fun u => b - (s + k) * u) (Q h b (s + k)) := atom hk
  apply (sub_le_sub_iff_left (Q h b (s + k)).len).mp
  apply (Probe.len_sub_le_defect _ _).trans
  have he : (Q a b s).pull (up h) (sc L S c) = Q h b (s + k) := by
    rw [pull_sc_raise hh, pull_q hc hpos.le, q_floor hk.le hh]
  rw [← he]
  apply (Probe.defect_pull_le _ _ _ _).trans_eq
  rw [he, hq.defect hf,
    show (Q h b (s + k)).len - R.len = (Q h b (s + k)).cap (up h) - R.cap (up h) from
      (sub_sub_sub_cancel_right ..).symm,
    hq'.cap, hg.cap, ← map_sub,
    cost_base _ (hq'.radial (h := h)), cost_base _ (hg.radial (h := h)),
    ← integral_sub (integrable_base ν (hq'.radial (h := h))) (integrable_base ν (hg.radial (h := h)))]
  exact congrArg _ <| integral_congr _ fun _ => through hh hc.nonneg hg.anti hx hs rfl

end Span

namespace Rep

lemma congr (hf : Rep a f P) (h : ∀ r, 0 < r → f r = g r) : Rep a g P := by
  obtain ⟨e, he, he'⟩ := hf
  exact ⟨e, he, fun r hr => (he' r hr).trans (h r hr)⟩

lemma atom (hs : 0 < s) : Rep a (line a b s) (Q a b s) :=
  ⟨_, .atom hs, fun _ _ => congrFun clip_atom _⟩

lemma sup (hf : Rep a f P) (hg : Rep a g R) :
    Rep a (f ⊔ g) (P ⊔ R) := by
  obtain ⟨_, he, he'⟩ := hf
  obtain ⟨_, hj, hj'⟩ := hg
  exact ⟨_, .hi he hj, fun r hr => by rw [clip_hi, Pi.sup_apply, Pi.sup_apply, he' r hr, hj' r hr]⟩

lemma inf (hf : Rep a f P) (hg : Rep a g R) :
    Rep a (f ⊓ g) (P ⊓ R) := by
  obtain ⟨_, he, he'⟩ := hf
  obtain ⟨_, hj, hj'⟩ := hg
  exact ⟨_, .lo he hj, fun r hr => by rw [clip_lo, Pi.inf_apply, Pi.inf_apply, he' r hr, hj' r hr]⟩

variable [Bose]

lemma defect (hf : Rep a f P) (hg : Rep a g R) :
    P.defect R = C (cost ν f g) := by
  obtain ⟨_, he, he'⟩ := hf
  obtain ⟨_, hj, hj'⟩ := hg
  rw [he.defect hj]
  exact congrArg _ <| cost_congr _ fun r hr => by rw [he' r hr, hj' r hr]

lemma le (hf : Rep a f P) (hg : Rep a g R) (h : ∀ r, 0 < r → f r ≤ g r) :
    P ≤ R := by
  rw [← Probe.defect_eq_zero, hf.defect hg, cost_of_le _ h, map_zero]

lemma res (hf : Rep a f P) (h : J ≤ I) : Rep a f (P.res J) := by
  obtain ⟨_, he, he'⟩ := hf
  exact ⟨_, he.res h, he'⟩

lemma shift (hf : Rep a f P) (t : ℝ) :
    Rep (a + t) (fun r => f r + t) (P.shift (up t)) := by
  obtain ⟨_, he, he'⟩ := hf
  exact ⟨_, he.shift t, fun r hr => by dsimp only; rw [← he' r hr]; exact max_add_add_right ..⟩

lemma pull (hf : Rep a f P) (hh : a ≤ h) (hc : Score L c k) :
    Rep h (bend h k f) (P.pull (up h) (sc L S c)) := by
  obtain ⟨_, he, he'⟩ := hf
  refine ⟨_, he.pull hh hc, fun r hr => ?_⟩
  rw [bend, ← he' r hr, clip, clip, ← max_sub_sub_right, ← max_assoc,
    max_eq_left ((sub_le_self _ (div_nonneg hc.nonneg hr.le)).trans hh), div_eq_mul_inv]

lemma raise (hf : Rep a f P) (hh : a ≤ h) :
    Rep h (fun r => max h (f r)) (P ⊔ Probe.tap (up h)) := by
  rw [← pull_one]
  exact (hf.pull hh score_one).congr (by intros; simp [bend])

end Rep
end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterInverse
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "Q" => q L I S
local notation "C" => Asymptotic.const (U B)
local notation "ν" => L.μShape I S 1

lemma bend_line :
    bend b k (line a h s) = line b a k ⊔ line b h (s + k) := by
  funext r
  rw [Pi.sup_apply]
  dsimp only [line, bend]
  rw [← max_sub_sub_right, sub_sub, add_div]
  ac_rfl

lemma eventual_cost_bend (μ : Measure ℝ) [Spectrum μ]
    (hf : Radial a f) (hg : Radial a g) (hk : 0 ≤ k) :
    ∀ᶠ b in atBot, cost μ (bend b k f) (bend b k g) = cost μ f g := by
  obtain ⟨l, hl, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.near.and hg.near)
  filter_upwards [eventually_le_atBot (a - k / l)] with b hb
  refine cost_congr _ fun r hr => ?_
  dsimp only [bend]
  rcases lt_or_ge r l with h | h
  · obtain ⟨hf', hg'⟩ := he ⟨hr, h⟩
    rw [hf', hg', sub_self, sub_self]
  · have hd : k / r ≤ k / l := div_le_div_of_nonneg_left hk hl h
    rw [max_eq_right (hb.trans (sub_le_sub (hf.le hr) hd)),
      max_eq_right (hb.trans (sub_le_sub (hg.le hr) hd)), sub_sub_sub_cancel_right]

/-- Any radial profile fits under a line of any given slope. -/
lemma exists_majorant (hf : Radial a f) (hs : 0 ≤ s) :
    ∃ h, ∀ r, 0 < r → f r ≤ line a h s r := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨l, hl, he⟩ := hf.lower
  refine ⟨M + s / l, fun r hr => ?_⟩
  rcases lt_or_ge r l with h | h
  · rw [he r hr h]
    exact le_max_left ..
  · exact le_max_of_le_right <| le_sub_iff_add_le.mpr
      (add_le_add (hM r hr) (div_le_div_of_nonneg_left hs hl h))

variable [Bose]

/-- At the low floor, the zero-score query has the same effect
on the interval length as the tap at `a`. Approximate the former
from below by small positive scores. -/
lemma gap (hb : b ≤ a) (hs : 0 < s) :
    (Q b a 0 ⊔ Q b h s).len - (Q b a 0).len = (Q a h s).cap (up a) := by
  rw [sup_comm, ← Probe.defect, ← q_floor hs.le hb, Probe.cap, ← Probe.defect]
  apply le_antisymm _ (Probe.defect_mono le_rfl (q_le_tap le_rfl hb le_rfl))
  rw [defect_q_tap hs hb]
  have ht : Tendsto (fun t => cost ν (line b h s) (line b a t)) (𝓝[>] (0 : ℝ))
      (𝓝 (cost ν (line b h s) (fun _ => a))) := by
    apply tendsto_cost _ (radial_line hs)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨(radial_line ht).measurable, fun _ _ => le_max_left ..⟩
    · intro r _
      apply Tendsto.max _ tendsto_const_nhds
      apply Tendsto.const_sub
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa [line, bend, hb] using
        tendsto_const_nhds (x := b) |>.max (((@tendsto_id ℝ (𝓝 0)).div_const r).const_sub a)
  apply le_const_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  exact le_trans (Probe.defect_mono le_rfl (q_mono le_rfl le_rfl ht.le))
    ((Rep.atom hs).defect (Rep.atom ht)).le

/-! ### The two intervals -/

lemma gap_raise (hb : b ≤ a) (hs : 0 < s) :
    ((Q b a 0 ⊔ Q b h s).pull (up a) (sc L S 1)).len -
      ((Q b a 0).pull (up a) (sc L S 1)).len =
    (Q b a 0 ⊔ Q b h s).len - (Q b a 0).len := by
  rw [gap hb hs, Probe.pull_sup, pull_one, pull_one, q_floor le_rfl hb, q_floor hs.le hb,
    q_eq_tap le_rfl le_rfl, sup_eq_right.mpr (tap_le_q hs.le), Probe.cap]

lemma lower_pull (hc : Score L c k) (hk : 0 < k) :
    Rep b (bend b k (fun _ => a)) ((Q b a 0).pull (up b) (sc L S c)) := by
  rw [pull_q hc le_rfl, zero_add]
  exact .atom hk

lemma upper_pull (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    Rep b (bend b k (line a h s)) ((Q b a 0 ⊔ Q b h s).pull (up b) (sc L S c)) := by
  rw [Probe.pull_sup, pull_q hc hs.le, bend_line]
  exact (lower_pull hc hk).sup (.atom (add_pos hs hk))

lemma eventual_gap_pull (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    ∀ᶠ b in atBot,
    ((Q b a 0 ⊔ Q b h s).pull (up b) (sc L S c)).len -
      ((Q b a 0).pull (up b) (sc L S c)).len =
    (Q b a 0 ⊔ Q b h s).len - (Q b a 0).len := by
  filter_upwards [eventually_le_atBot a,
    eventual_cost_bend ν (radial_line (a := a) (b := h) hs) (.const _) hk.le] with b hb he
  rw [← Probe.defect_of_ge (Probe.pull_mono _ le_sup_left),
    (upper_pull hs hc hk).defect (lower_pull hc hk), he, gap hb hs, cap_q hs]

/-- Compare tests with the same parameters by exactness on both intervals. -/
lemma eventual_test_defect (hf : Radial a f) (hg : Radial a g)
    (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    ∀ᶠ b in atBot, ∀ {P R : L.Screen I S},
      Test a f P h s c k b → Test a g R h s c k b → P.defect R = C (cost ν f g) := by
  filter_upwards [eventually_le_atBot a,
    eventual_gap_pull (I := I) (S := S) (a := a) (h := h) hs hc hk,
    eventual_cost_bend ν hf hg hk.le] with b hb he he'
  rintro P R ⟨X, xl, xu, rfl, xp⟩ ⟨Y, yl, yu, rfl, yp⟩
  rw [← pull_one, ← pull_one, Probe.defect_pull_interval _ _ _ (gap_raise hb hs) xl xu yl yu,
    ← Probe.defect_pull_interval _ _ _ he xl xu yl yu, xp.defect yp, he']

lemma Test.expand (hf : Test a f P h s c k b) (hc : Score L c k)
    {d : B} {j t h' : ℝ} (hd : Score L d j) (hh : h ≤ h') (ht : 0 < t) (hs : t ≤ s) :
    Test a f P h' t (c * d) (k + j) b := by
  obtain ⟨X, xl, xu, xa, xp⟩ := hf
  refine ⟨X, xl, xu.trans (sup_le_sup le_rfl (q_mono hh ht.le hs)), xa, ?_⟩
  rw [← pull_sc_mul hc hd]
  exact (xp.pull le_rfl hd).congr fun _ => bend_bend le_rfl hd.nonneg

lemma Cert.common (hf : Cert a f P) (hg : Cert a g R) :
    ∃ h s c k, 0 < s ∧ Score L c k ∧ 0 < k ∧
      ∀ᶠ b in atBot, Test a f P h s c k b ∧ Test a g R h s c k b := by
  obtain ⟨h, s, c, k, hs, hc, hk, hf⟩ := hf.test
  obtain ⟨h', t, d, j, ht, hd, hj, hg⟩ := hg.test
  refine ⟨max h h', _, _, _, lt_min hs ht, hc.mul hd, add_pos hk hj, ?_⟩
  filter_upwards [hf, hg] with b hf hg
  refine ⟨hf.expand hc hd (le_max_left ..) (lt_min hs ht) (min_le_left ..), ?_⟩
  rw [mul_comm, add_comm]
  exact hg.expand hd hc (le_max_right ..) (lt_min hs ht) (min_le_right ..)

lemma Cert.defect (hf : Cert a f P) (hg : Cert a g R) :
    P.defect R = C (cost ν f g) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.common hg
  obtain ⟨b, ⟨hx, hy⟩, hd⟩ := (he.and
    (eventual_test_defect (h := h) (I := I) (S := S) hf.radial hg.radial hs hc hk)).exists
  exact hd hx hy

lemma Cert.sup (hf : Cert a f P) (hg : Cert a g R) : Cert a (f ⊔ g) (P ⊔ R) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.common hg
  refine ⟨hf.radial.sup hg.radial, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he]
  rintro b ⟨⟨X, xl, xu, xa, xp⟩, ⟨Y, _, yu, ya, yp⟩⟩
  refine ⟨X ⊔ Y, xl.trans le_sup_left, sup_le xu yu, ?_, ?_⟩
  · rw [← xa, ← ya]
    ac_rfl
  · rw [Probe.pull_sup, bend_sup]
    exact xp.sup yp

/-! ### Producing certificates by inverting pull -/

lemma exists_test (hf : Radial a f) (hh : ∀ r, 0 < r → f r ≤ line a h s r)
    (hs : 0 < s) (hc : Score L c k) (hk : 0 < k)
    (hrep : ∃ Y : L.Screen I S, Rep b (bend b k f) Y) :
    ∃ P : L.Screen I S, Test a f P h s c k b := by
  obtain ⟨Y, hy⟩ := hrep
  obtain ⟨X, xl, xu, xp⟩ := Probe.exists_pull_interval (sc L S c)
    (Q b a 0) (Q b a 0 ⊔ Q b h s) le_sup_left
    ((lower_pull hc hk).le hy (fun _ hr =>
      max_le_max_left _ (sub_le_sub_right (hf.le hr) _)))
    (hy.le (upper_pull hs hc hk) (fun r hr =>
      max_le_max_left _ (sub_le_sub_right (hh r hr) _)))
  exact ⟨_, X, xl, xu, rfl, xp.symm ▸ hy⟩

lemma Test.raise (hf : Test a f P h s c k b) (hs : 0 < s)
    {b' : ℝ} (hb : b ≤ b') (ha : b' ≤ a) :
    Test a f P h s c k b' := by
  obtain ⟨X, xl, xu, xa, xp⟩ := hf
  refine ⟨X ⊔ Probe.tap (up b'), ?_, ?_, ?_, ?_⟩
  · rw [← q_floor le_rfl hb]
    exact sup_le_sup xl le_rfl
  · rw [← q_floor le_rfl hb, ← q_floor hs.le hb]
    exact sup_le
      (xu.trans (sup_le_sup le_sup_left le_sup_left))
      (le_sup_right.trans le_sup_right)
  · rw [sup_assoc, sup_eq_right.mpr (Probe.tap_mono (up_le ha)), xa]
  · rw [pull_sc_sup_tap le_rfl, pull_sc_raise hb]
    refine (xp.raise hb).congr fun r _ => ?_
    simp only [bend]
    rw [← max_assoc, max_eq_left hb]

/-- To represent a (possibly nonmonotone) profile, it's enough that
it is representable by expressions after bending. -/
lemma exists_cert (hf : Radial a f) (hk : 0 < k)
    (hrep : ∀ b, ∃ Y : L.Screen I S, Rep b (bend b k f) Y) :
    ∃ P : L.Screen I S, Cert a f P := by
  obtain ⟨c, hc⟩ := exists_score L hk
  obtain ⟨h, hh⟩ := exists_majorant hf zero_le_one
  -- A successful test at one sufficiently low floor ...
  obtain ⟨b, hb, huniq⟩ := ((eventually_le_atBot a).and
    (eventual_test_defect (h := h) (I := I) (S := S) hf hf one_pos hc hk)).exists
  obtain ⟨P, hp⟩ := exists_test hf hh one_pos hc hk (hrep b)
  refine ⟨P, hf, h, 1, c, k, one_pos, hc, hk, ?_⟩
  -- ... gives success at all lower floors by uniqueness.
  filter_upwards [eventually_le_atBot b] with b' hb'
  obtain ⟨R, hr⟩ := exists_test hf hh one_pos hc hk (hrep b')
  have hr' := hr.raise one_pos hb' hb
  have : P = R := le_antisymm (by simpa using huniq hp hr') (by simpa using huniq hr' hp)
  rwa [this]

lemma Cert.line (hs : 0 < s) : Cert a (G.line a h s) (Q a h s) := by
  obtain ⟨c, hc⟩ := exists_score L one_pos
  refine ⟨radial_line hs, h, s, c, 1, hs, hc, one_pos, ?_⟩
  filter_upwards [eventually_le_atBot a] with b hb
  refine ⟨_, le_sup_left, le_rfl, ?_, upper_pull hs hc one_pos⟩
  rw [sup_comm (Q b a 0), sup_assoc,
    sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl), q_floor hs.le hb]

lemma Cert.const : Cert a (fun _ => a) (Probe.tap (up a) : L.Screen I S) := by
  obtain ⟨c, hc⟩ := exists_score L one_pos
  refine ⟨.const _, a, 1, c, 1, one_pos, hc, one_pos, ?_⟩
  filter_upwards [eventually_le_atBot a] with b hb
  exact ⟨_, le_rfl, le_sup_left, sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl),
    lower_pull hc one_pos⟩

/-! ### Stability -/

lemma Cert.res (hf : Cert a f P) (hj : J ≤ I) : Cert a f (P.res J) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.test
  refine ⟨hf.radial, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he]
  rintro b ⟨X, xl, xu, xa, xp⟩
  refine ⟨X.res J, ?_, ?_, ?_, ?_⟩
  · rw [← res_q le_rfl hj]
    exact Probe.res_mono hj xl
  · rw [← res_q le_rfl hj, ← res_q hs.le hj, ← Probe.res_sup _ _ hj]
    exact Probe.res_mono hj xu
  · rw [← xa, Probe.res_sup _ _ hj, Probe.res_tap _ hj]
  · rw [← Probe.res_pull _ _ _ hj]
    exact xp.res hj

lemma Test.shift (hf : Test a f P h s c k b) (hs : 0 < s) (t : ℝ) :
    Test (a + t) (fun r => f r + t) (P.shift (up t)) (h + t) s c k (b + t) := by
  obtain ⟨X, xl, xu, xa, xp⟩ := hf
  refine ⟨X.shift (up t), ?_, ?_, ?_, ?_⟩
  · rwa [← shift_q le_rfl, Probe.shift_le_shift_iff]
  · rwa [← shift_q le_rfl, ← shift_q hs.le, ← Probe.shift_sup, Probe.shift_le_shift_iff]
  · rw [← xa, up_add, Probe.shift_sup, Probe.shift_tap]
  · rw [up_add, ← Probe.shift_pull, bend_shift]
    exact xp.shift t

lemma Cert.shift (hf : Cert a f P) (t : ℝ) :
    Cert (a + t) (fun r => f r + t) (P.shift (up t)) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.test
  refine ⟨hf.radial.shift t, h + t, s, c, k, hs, hc, hk, ?_⟩
  have ht : Tendsto (fun b => b - t) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
  filter_upwards [ht.eventually he] with b hb
  simpa only [sub_add_cancel] using hb.shift hs t

lemma Cert.pull (hf : Cert a f P)
    {a' : ℝ} (ha : a ≤ a') {d : B} (hd : Score L d t) :
    Cert a' (bend a' t f) (P.pull (up a') (sc L S d)) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.test
  refine ⟨radial_bend hf.radial ha hd.nonneg, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he, eventually_le_atBot a']
  rintro b ⟨X, _, xu, xa, xp⟩ hb
  refine ⟨Q b a' 0 ⊔ X.pull (up b) (sc L S d), le_sup_left, ?_, ?_, ?_⟩
  · apply sup_le le_sup_left
    apply (Probe.pull_mono _ xu).trans
    rw [Probe.pull_sup, pull_q hd le_rfl, pull_q hd hs.le]
    exact sup_le_sup
      (q_mono ha le_rfl (le_add_of_nonneg_right hd.nonneg))
      (q_mono le_rfl hs.le (le_add_of_nonneg_right hd.nonneg))
  · rw [sup_comm (Q b a' 0), sup_assoc,
      sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl),
      ← xa, pull_sc_sup_tap ha, ← pull_sc_raise hb]
  · rw [Probe.pull_sup, pull_sc_mul hd hc, mul_comm d c, ← pull_sc_mul hc hd]
    refine ((lower_pull hc hk).sup (xp.pull le_rfl hd)).congr fun r hr => ?_
    rw [Pi.sup_apply, bend_bend le_rfl hd.nonneg hr, add_comm k t]
    simp only [bend, add_div]
    rw [← max_sub_sub_right, sub_sub]
    ac_rfl

end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterDensity
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "ν" => L.μShape I S 1

section
variable (μ : Measure ℝ) [Spectrum μ] {ε : ℝ}

/-- If countably many witnesses cover a target profile from below in
the pointwise-sup sense (overshooting is allowed), some finite supremum
approximates it from below in defect. -/
lemma approx_of_countable (hf : Radial a f) (p : (ℝ → ℝ) → Prop)
    (hsup : ∀ {g h}, Radial a g → Radial a h → p g → p h → p (g ⊔ h))
    {α : Type*} [Countable α] [Nonempty α] (g : α → ℝ → ℝ)
    (hg : ∀ i, Radial a (g i) ∧ p (g i))
    (h : ∀ r, 0 < r → ∀ t, a < t → t < f r → ∃ i, t ≤ g i r)
    (hε : 0 < ε) :
    ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε := by
  obtain ⟨e, he⟩ := exists_surjective_nat α
  let j := Nat.rec (motive := fun _ => ℝ → ℝ) (g (e 0)) (fun n j => j ⊔ g (e (n + 1)))
  have hj (n : ℕ) : Radial a (j n) ∧ p (j n) := by
    induction n with
    | zero => exact hg _
    | succ n ih =>
      obtain ⟨g₁, g₂⟩ := hg (e (n + 1))
      exact ⟨ih.1.sup g₁, hsup ih.1 g₁ ih.2 g₂⟩
  have hm : Monotone j := monotone_nat_of_le_succ fun _ => le_sup_left
  have he' (n) : g (e n) ≤ j n := by cases n; exact le_rfl; exact le_sup_right
  have ht : Tendsto (fun n => cost μ f (j n)) atTop (𝓝 0) := by
    rw [← cost_self μ f]
    refine tendsto_cost μ hf
      (Eventually.of_forall fun n => ⟨(hj n).1.measurable, fun _ hr => (hj n).1.le hr⟩)
      (fun r hr => ?_)
    rw [sub_self, max_self, tendsto_order]
    refine ⟨fun _ ht => Eventually.of_forall fun _ => ht.trans_le (le_max_right ..),
      fun δ hδ => ?_⟩
    obtain ⟨t, ht, ht'⟩ := exists_between (sub_lt_self (f r) hδ)
    have hx : ∀ᶠ n in atTop, t ≤ j n r := by
      rcases le_or_gt t a with h | ha
      · exact Eventually.of_forall fun n => h.trans ((hj n).1.le hr)
      · obtain ⟨i, hi⟩ := h r hr t ha ht'
        obtain ⟨m, rfl⟩ := he i
        exact (eventually_ge_atTop m).mono fun n hn => hi.trans (((he' m).trans (hm hn)) r)
    exact hx.mono fun _ hn => max_lt (sub_lt_comm.mpr (ht.trans_le hn)) hδ
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  exact ⟨_, (hj n).1, (hj n).2, hn⟩

/-- If one can cover a target from below locally by profiles satisfying
some property closed under sup, a single such profile approximates
from below in defect. -/
lemma approx_of_local (hf : Radial a f) (p : (ℝ → ℝ) → Prop)
    (hc : p (fun _ => a))
    (hsup : ∀ {g h}, Radial a g → Radial a h → p g → p h → p (g ⊔ h))
    (h : ∀ r, 0 < r → ∀ t, a < t → t < f r →
      ∃ g, Radial a g ∧ p g ∧ ∀ᶠ x in 𝓝 r, t ≤ g x)
    (hε : 0 < ε) :
    ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε := by
  let s := {x : ℝ × ℝ | 0 < x.1 ∧ a < x.2 ∧ x.2 < f x.1}
  let V (g : {g // Radial a g ∧ p g}) :=
    interior {x : ℝ × ℝ | x.2 ≤ g.val x.1}
  have : Nonempty {g // Radial a g ∧ p g} := ⟨_, .const _, hc⟩
  have hcov : s ⊆ ⋃ g, V g := by
    rintro x ⟨hr, ha, hf⟩
    obtain ⟨t, ht, ht'⟩ := exists_between hf
    obtain ⟨g, hg, hp, ht'⟩ := h _ hr t (ha.trans ht) ht'
    refine mem_iUnion.mpr ⟨⟨g, hg, hp⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [continuousAt_fst.tendsto.eventually ht',
      continuousAt_snd.tendsto.eventually (ge_mem_nhds ht)] with y h k
    exact k.trans h
  obtain ⟨g, hg⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
    V (fun _ => isOpen_interior) hcov
  refine approx_of_countable μ hf p hsup (fun n => (g n).val) (fun n => (g n).property) ?_ hε
  intro r hr t ha ht
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hg (show (r, t) ∈ s from ⟨hr, ha, ht⟩))
  have hx := interior_subset hn
  exact ⟨n, hx⟩

/-- A lower semicontinuous majorant arbitrarily close in defect. -/
lemma exists_lsc (hf : Radial a f) (hε : 0 < ε) :
    ∃ g, Radial a g ∧ LowerSemicontinuous g ∧
      (∀ r, 0 < r → f r ≤ g r) ∧ cost μ g f ≤ ε := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨d, hd, he⟩ := hf.lower
  obtain ⟨l, hl, hl'⟩ := exists_between hd
  let ρ := μ.restrict (Ioi l)
  have : IsFiniteMeasure ρ :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono Ioi_subset_Ici_self).trans_lt (Spectrum.tail _ hl)).ne
  have int (j) (hj : Radial a j) : Integrable j ρ := by
    simpa only [Pi.add_def, sub_add_cancel] using
      ((integrable_base μ hj).mono_measure (show ρ ≤ μ from Measure.restrict_le_self)).add
        (integrable_const a)
  obtain ⟨F, hF, hFl, hFi, hFt, hFε⟩ :=
    exists_lt_lowerSemicontinuous_integral_lt f (int _ hf) hε
  let g (r : ℝ) := if l < r then (min (F r) (M : EReal)).toReal else a
  have hbot (r) : ⊥ < F r := (EReal.bot_lt_coe _).trans (hF r)
  have ge {r} (hr : l < r) : (g r : EReal) = min (F r) M := by
    rw [show g r = _ from ite_eq_left hr]
    exact EReal.coe_toReal
      ((min_le_right ..).trans_lt (EReal.coe_lt_top _)).ne
      (lt_min (hbot _) (EReal.bot_lt_coe _)).ne'
  have hgf (r : ℝ) (hr : 0 < r) : f r ≤ g r := by
    by_cases h : l < r
    · rw [← EReal.coe_le_coe_iff, ge h]
      exact le_min (hF r).le (EReal.coe_le_coe_iff.mpr (hM r hr))
    · exact le_of_eq ((he r hr ((not_lt.mp h).trans_lt hl')).trans (ite_eq_right h).symm)
  have ga (r) : a ≤ g r := by
    by_cases h : l < r
    · exact (hf.le (hl.trans h)).trans (hgf _ (hl.trans h))
    · exact (show g r = a from ite_eq_right h).ge
  have hgl : LowerSemicontinuous g := by
    intro r t ht
    change t < g r at ht
    by_cases h : l < r
    · rw [← EReal.coe_lt_coe_iff, ge h, lt_min_iff] at ht
      filter_upwards [hFl r _ ht.1, lt_mem_nhds h] with x hx kx
      change t < g x
      rw [← EReal.coe_lt_coe_iff, ge kx]
      exact lt_min hx ht.2
    · rw [show g r = a from ite_eq_right h] at ht
      exact Eventually.of_forall fun x => ht.trans_le (ga x)
  have hg : Radial a g := by
    refine ⟨hgl.measurable, fun r _ => ga r, ⟨M, ?_⟩, ?_⟩
    · intro r hr
      by_cases h : l < r
      · rw [← EReal.coe_le_coe_iff, ge h]
        exact min_le_right ..
      · rw [show g r = a from ite_eq_right h]
        exact (hf.le hr).trans (hM _ hr)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hl)]
      exact fun r hr => ite_eq_right (not_lt.mpr hr)
  refine ⟨g, hg, hgl, hgf, ?_⟩
  rw [cost_of_ge μ hgf, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Ioi l)]
  · rw [integral_sub (int _ hg) (int _ hf), sub_le_iff_le_add']
    apply le_trans _ hFε.le
    apply integral_mono_ae (int _ hg) hFi
    filter_upwards [hFt, ae_restrict_mem measurableSet_Ioi] with r hr h
    change g r ≤ (F r).toReal
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hr.ne (hbot r).ne', ge h]
    exact min_le_left ..
  · refine Spectrum.positive.mono fun r hr hlo => ?_
    rw [show g r = a from ite_eq_right hlo, he r hr ((not_lt.mp hlo).trans_lt hl'), sub_self]

end

lemma radial_tent (hs : 0 < s) : Radial a (line a b s ⊓ line a h (-s)) := by
  apply (radial_line hs).of_le
  · simp only [Pi.inf_def, line, bend]
    fun_prop
  · exact fun _ _ => le_min (le_max_left ..) (le_max_left ..)
  · exact fun _ _ => min_le_left ..

variable [Bose]

/-- Tent functions in inverse-frequency coordinates. -/
lemma cert_tent (hs : 0 < s) :
    ∃ P : L.Screen I S, Cert a (line a b s ⊓ line a h (-s)) P := by
  obtain ⟨k, hk⟩ := exists_gt s
  have hk' := hs.trans hk
  refine exists_cert ?_ hk' ?_
  · exact radial_tent hs
  · intro d
    have be : ∀ f g, bend d k (f ⊓ g) = bend d k f ⊓ bend d k g := by
      intro f g; funext r
      simp only [bend, Pi.inf_apply]
      rw [← min_sub_sub_right, sup_inf_left]
    rw [be, bend_line, bend_line]
    exact ⟨_, ((Rep.atom hk').sup (.atom (add_pos hs hk'))).inf
      ((Rep.atom hk').sup (.atom (show 0 < -s + k by linarith)))⟩

omit [Bose] in
lemma local_tent (hf : Radial a f) (hf' : LowerSemicontinuous f)
    {r : ℝ} (hr : 0 < r) (ha : a < t) (ht : t < f r) :
    ∃ j, (∃ b h s, 0 < s ∧ j = line a b s ⊓ line a h (-s)) ∧
      (∀ x, 0 < x → j x ≤ f x) ∧
      ∀ᶠ x in 𝓝 r, t ≤ j x := by
  obtain ⟨h, hh, hh'⟩ := exists_between ht
  have hi := tendsto_inv₀ (inv_ne_zero hr.ne')
  rw [inv_inv] at hi
  obtain ⟨δ, hd, hf'⟩ := Metric.eventually_nhds_iff.mp (hi.eventually (hf' r _ hh'))
  let s := (h - a) / δ
  have hs : 0 < s := div_pos (sub_pos.mpr (ha.trans hh)) hd
  let j (x : ℝ) := max a (h - s * |x⁻¹ - r⁻¹|)
  refine ⟨j, ?_, ?_, ?_⟩
  · have he : j = line a (h + s * r⁻¹) s ⊓ line a (h - s * r⁻¹) (-s) := by
      funext x
      simp only [j, line, bend, Pi.inf_apply]
      rw [← sup_inf_left, abs_eq_max_neg, mul_max_of_nonneg _ _ hs.le,
        ← min_sub_sub_left, div_eq_mul_inv, div_eq_mul_inv]
      ring_nf
    exact ⟨_, _, _, hs, he⟩
  · intro x hx
    refine max_le (hf.le hx) ?_
    rcases lt_or_ge |x⁻¹ - r⁻¹| δ with hd' | hd'
    · have hhx : h < f x := by
        simpa using hf' (y := x⁻¹) (by rwa [Real.dist_eq])
      exact (sub_le_self _ (mul_nonneg hs.le (abs_nonneg _))).trans hhx.le
    · have he : s * δ = h - a := div_mul_cancel₀ _ hd.ne'
      exact (sub_le_comm.mpr (he.ge.trans (mul_le_mul_of_nonneg_left hd' hs.le))).trans (hf.le hx)
  · have hj : ContinuousAt j r := by unfold j; fun_prop (disch := exact hr.ne')
    have ht : t < j r := by simp [j, hh]
    exact hj.tendsto.eventually (le_mem_nhds ht)

lemma cert_dense (hf : Radial a f) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, (∃ P : L.Screen I S, Cert a j P) ∧
      cost ν f j ≤ ε ∧ cost ν j f ≤ ε := by
  obtain ⟨g, hg, hg', hgf, hgε⟩ := exists_lsc ν hf hε
  let p j := (∃ P : L.Screen I S, Cert a j P) ∧ ∀ r, 0 < r → j r ≤ g r
  have hp : ∃ j, Radial a j ∧ p j ∧ cost ν f j ≤ ε := by
    refine approx_of_local _ hf p ⟨⟨_, .const⟩, fun _ hr => hg.le hr⟩ ?_ ?_ hε
    · rintro _ _ _ _ ⟨⟨_, c⟩, h⟩ ⟨⟨_, d⟩, k⟩
      exact ⟨⟨_, c.sup d⟩, fun _ hr => max_le (h _ hr) (k _ hr)⟩
    · intro r hr t ha ht
      obtain ⟨_, ⟨_, _, _, hs, rfl⟩, h, k⟩ :=
        local_tent hg hg' hr ha (ht.trans_le (hgf _ hr))
      exact ⟨_, radial_tent hs, ⟨cert_tent hs, h⟩, k⟩
  obtain ⟨j, hj, ⟨c, h⟩, k⟩ := hp
  refine ⟨_, c, k, (cost_triangle ν hj hg hf).trans ?_⟩
  rwa [cost_of_le _ h, zero_add]

end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterComplete
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "C" => Asymptotic.const (U B)
local notation "ν" => L.μShape I S 1

variable [Bose]

namespace Completion

omit [Bose] in
lemma of_cert (hf : Cert a f P) : Completion a f P := by
  refine ⟨hf.radial, fun ε hε => ⟨_, _, hf, ?_⟩⟩
  simp [Probe.Close, hε.le]

lemma ex (hf : Radial a f) : ∃ P : L.Screen I S, Completion a f P := by
  obtain ⟨δ, hδ, hδt⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hex (n : ℕ) : ∃ g, ∃ R : L.Screen I S,
      Cert a g R ∧ cost ν f g ≤ δ n ∧ cost ν g f ≤ δ n := by
    obtain ⟨g, ⟨R, c⟩, h⟩ := cert_dense (L := L) (I := I) (S := S) hf (hδt.1 n)
    exact ⟨_, _, c, h⟩
  choose g R hc hfε hgε using hex

  have hcauchy (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N, (R m).defect (R n) ≤ C ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hδt.2.eventually (ge_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [(hc m).defect (hc n), Asymptotic.const_le]
    exact (cost_triangle ν (hc m).radial hf (hc n).radial).trans
      (add_halves ε ▸ add_le_add ((hgε m).trans (hN m hm)) ((hfε n).trans (hN n hn)))
  obtain ⟨P, hp⟩ := Probe.exists_limit ⟨_, tendsto_prec⟩ R hcauchy
  refine ⟨P, hf, fun ε hε => ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((hδt.2.eventually (ge_mem_nhds hε)).and (hp ε hε)).exists
  exact ⟨_, _, hc n, (hfε n).trans hn, (hgε n).trans hn, hn'⟩

lemma defect (hf : Completion a f P) (hg : Completion a g R) :
    P.defect R = C (cost ν f g) := by
  apply Asymptotic.eq_of_forall_abs_sub_le_const
  intro ε hε
  let d := ε / 4
  have hd : 0 < d := by dsimp [d] <;> positivity
  have he : d + d + d + d = ε := by dsimp [d] <;> ring
  obtain ⟨f', P', cf, ff, ff', pf, pf'⟩ := hf.step d hd
  obtain ⟨g', R', cg, gg, gg', pg, pg'⟩ := hg.step d hd
  have pc {p r p' r' : L.Screen I S} (h₁ : p.defect p' ≤ C d) (h₂ : r'.defect r ≤ C d) :
      p.defect r ≤ C d + (p'.defect r' + C d) :=
    (Probe.defect_triangle _ _ _).trans (add_le_add h₁
      ((Probe.defect_triangle _ _ _).trans (add_le_add le_rfl h₂)))
  have cc {x y x' y' : ℝ → ℝ} (hx : Radial a x) (hy : Radial a y)
      (hx' : Radial a x') (hy' : Radial a y')
      (h₁ : cost ν x x' ≤ d) (h₂ : cost ν y' y ≤ d) :
      C (cost ν x y) ≤ C d + (C (cost ν x' y') + C d) := by
    rw [← map_add, ← map_add, Asymptotic.const_le]
    exact (cost_triangle ν hx hx' hy).trans (add_le_add h₁
      ((cost_triangle ν hx' hy' hy).trans (add_le_add le_rfl h₂)))
  rw [← he, map_add, map_add, map_add, abs_le]
  have hm := cf.defect cg
  constructor
  · rw [neg_le, neg_sub, sub_le_iff_le_add]
    apply (cc hf.radial hg.radial cf.radial cg.radial ff gg').trans
    rw [← hm]
    exact (add_le_add le_rfl (add_le_add (pc pf pg') le_rfl)).trans_eq (by abel)
  · rw [sub_le_iff_le_add]
    apply (pc pf' pg).trans
    rw [hm]
    exact (add_le_add le_rfl (add_le_add
      (cc cf.radial cg.radial hf.radial hg.radial ff' gg) le_rfl)).trans_eq (by abel)

lemma uniq (hf : Completion a f P) (hg : Completion a f R) : P = R :=
  le_antisymm (by simpa using hf.defect hg) (by simpa using hg.defect hf)

lemma res (hf : Completion a f P) (h : J ≤ I) : Completion a f (P.res J) := by
  refine ⟨hf.radial, fun ε hε => ?_⟩
  obtain ⟨g, R, cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.res h,
    (cost_mono_measure _ hf.radial cg.radial (μShape_mono h)).trans h₁,
    (cost_mono_measure _ cg.radial hf.radial (μShape_mono h)).trans h₂,
    (Probe.defect_res_le _ _ h).trans h₃,
    (Probe.defect_res_le _ _ h).trans h₄⟩

lemma pull (hf : Completion a f P) (hh : a ≤ h) (hc : Score L c k) :
    Completion h (bend h k f) (P.pull (up h) (sc L S c)) := by
  refine ⟨radial_bend hf.radial hh hc.nonneg, fun ε hε => ?_⟩
  obtain ⟨g, R, cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.pull hh hc,
    (cost_bend_le _ hf.radial cg.radial hh hc.nonneg).trans h₁,
    (cost_bend_le _ cg.radial hf.radial hh hc.nonneg).trans h₂,
    (Probe.defect_pull_le _ _ _ _).trans h₃,
    (Probe.defect_pull_le _ _ _ _).trans h₄⟩

lemma shift (hf : Completion a f P) (t : ℝ) :
    Completion (a + t) (fun r => f r + t) (P.shift (up t)) := by
  refine ⟨hf.radial.shift _, fun ε hε => ?_⟩
  obtain ⟨g, R, cg, h₁, h₂, h₃⟩ := hf.step ε hε
  refine ⟨_, _, cg.shift t, ?_, ?_, ?_⟩
  · rwa [cost_shift]
  · rwa [cost_shift]
  · simpa only [Probe.Close, Probe.defect_shift]

end Completion

lemma _root_.OAI.NumberTheory.Beal.LocalModel.raster_laws (L : LocalModel B p) : L.RasterLaws L.raster := by
  have key (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
      ∃ P : L.Screen I S, Radial a f → Completion a f P := by
    by_cases hf : Radial a f
    · obtain ⟨P, hp⟩ := Completion.ex (L := L) (I := I) (S := S) hf
      exact ⟨P, fun _ => hp⟩
    · exact ⟨Probe.tap (up a), fun h => (hf h).elim⟩
  choose W hW using key
  have un {I : Sector} {S : Shape} {a f} {P : L.Screen I S} (c : Completion a f P) :
      W I S a f = P :=
    (hW _ _ _ _ c.radial).uniq c
  exact L.raster_choice ⟨W, {
    const := un (.of_cert .const)
    hinge hs := un (.of_cert (.line hs))
    defect hf hg := (hW _ _ _ _ hf).defect (hW _ _ _ _ hg)
    tilt hf hh _ _ hc hk := (un ((hW _ _ _ _ hf).pull hh ⟨hc, hk⟩)).symm
    res hf h := (un ((hW _ _ _ _ hf).res h)).symm
    shift hf t := (un ((hW _ _ _ _ hf).shift t)).symm
  }⟩

end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterLaws
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
open G

variable {a b k s t : ℝ} {f g : ℝ → ℝ} {c : B} {D : Cut}
variable [Bose]

local notation "P" => L.raster I S
local notation "ν" => L.μShape I S 1
local notation "V" => L.layer D S

lemma raster_const : P a (fun _ => a) = Probe.tap (up a) :=
  L.raster_laws.const

lemma raster_line (hs : 0 < s) : P a (line a b s) = q L I S a b s :=
  L.raster_laws.hinge hs

lemma raster_defect (hf : Radial a f) (hg : Radial a g) :
    (P a f).defect (P a g) = Asymptotic.const (U B) (cost ν f g) :=
  L.raster_laws.defect hf hg

lemma raster_pull (hf : Radial a f) (hab : a ≤ b) (hc : Score L c k) :
    (P a f).pull (up b) (sc L S c) = P b (bend b k f) :=
  L.raster_laws.tilt hf hab hc.mem hc.av

lemma raster_raise (hf : Radial a f) (hab : a ≤ b) :
    P a f ⊔ Probe.tap (up b) = P b (fun r => max b (f r)) := by
  rw [← pull_one, raster_pull hf hab score_one]
  unfold bend
  simp

lemma raster_mono_ae (hf : Radial a f) (hg : Radial b g)
    (hab : a ≤ b) (h : ∀ᵐ r ∂ν, f r ≤ g r) :
    P a f ≤ P b g := by
  apply (le_sup_left (b := Probe.tap (up b))).trans
  rw [raster_raise hf hab, ← Probe.defect_eq_zero, raster_defect (hf.raise hab) hg,
    Asymptotic.const_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [h, Spectrum.positive] with r h hr
  exact max_eq_right (sub_nonpos.mpr (max_le (hg.le hr) h))

omit [Bose] in
lemma floor_le (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    a ≤ b := by
  obtain ⟨r, e, hr⟩ := (hg.near.and self_mem_nhdsWithin).exists
  exact (hf.le hr).trans ((h r hr).trans_eq e)

lemma raster_mono (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    P a f ≤ P b g :=
  raster_mono_ae hf hg (floor_le hf hg h) (Spectrum.positive.mono h)

lemma raster_congr (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r = g r) :
    P a f = P b g :=
  le_antisymm (raster_mono hf hg fun _ hr => (h _ hr).le)
    (raster_mono hg hf fun _ hr => (h _ hr).ge)

lemma tap_le_raster (hf : Radial a f) : Probe.tap (up a) ≤ P a f := by
  rw [← raster_const]
  exact raster_mono (.const _) hf (fun _ hr => hf.le hr)

lemma raster_le_tap (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ b) :
    P a f ≤ Probe.tap (up b) := by
  rw [← raster_const]
  exact raster_mono hf (.const _) h

lemma raster_cap' (hf : Radial a f) :
    (P a f).cap (up a) = Asymptotic.const (U B) (cost ν f (fun _ => a)) := by
  rw [← Probe.defect_tap_right (tap_le_raster hf), ← raster_const, raster_defect hf (.const _)]

lemma raster_cap (hf : Radial a f) :
    (P a f).cap (up a) = Asymptotic.const (U B) (∫ r, f r - a ∂ν) := by
  rw [raster_cap' hf, cost_base ν hf]

lemma raster_sup (hf : Radial a f) (hg : Radial a g) :
    P a f ⊔ P a g = P a (f ⊔ g) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  apply Probe.eq_of_len (sup_le
    (raster_mono hf hs fun _ _ => le_max_left ..)
    (raster_mono hg hs fun _ _ => le_max_right ..))
  apply sub_left_inj (a := (P a g).len) |>.mp
  rw [← Probe.defect, raster_defect hf hg, cost_eq_sub ν hf hg,
    map_sub, ← raster_cap' hs, ← raster_cap' hg, Probe.cap, Probe.cap, sub_sub_sub_cancel_right]

lemma raster_inf (hf : Radial a f) (hg : Radial a g) :
    P a f ⊓ P a g = P a (f ⊓ g) := by
  have hs : Radial a (f ⊓ g) := hf.inf hg
  have hl : P a (f ⊓ g) ≤ P a f := raster_mono hs hf fun _ _ => min_le_left ..
  symm
  apply Probe.eq_of_len (le_inf hl (raster_mono hs hg fun _ _ => min_le_right ..))
  apply (sub_right_inj (a := (P a f).len)).mp
  rw [← Probe.defect_of_ge hl, ← Probe.defect_eq_sub_inf, raster_defect hf hs, raster_defect hf hg]
  exact congrArg _ <| cost_congr _ fun _ _ => by
    rw [Pi.inf_apply, ← max_sub_sub_left, sub_self]
    rw [max_comm 0 _, max_assoc, max_self]

lemma layer_const : V a (fun _ => a) = Probe.tap (up a) := by
  rw [layer, raster_const, Probe.focus_tap _ D.le]

lemma layer_shift (hf : Radial a f) (t : ℝ) :
    (V a f).shift (up t) = V (a + t) (fun r => f r + t) := by
  rw [layer, Probe.shift_focus _ _ _ D.le, L.raster_laws.shift hf, ← up_add]

lemma layer_raise (hf : Radial a f) (hab : a ≤ b) :
    V a f ⊔ Probe.tap (up b) = V b (fun r => max b (f r)) := by
  rw [layer, Probe.focus_raise _ D.le (up_le hab), raster_raise hf hab]

lemma layer_mono (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    V a f ≤ V b g := by
  have hab := floor_le hf hg h
  apply (le_sup_left (b := Probe.tap (up b))).trans
  rw [layer_raise hf hab]
  exact Probe.focus_mono D.le (raster_mono (hf.raise hab) hg fun r hr => max_le (hg.le hr) (h r hr))

lemma layer_sup (hf : Radial a f) (hg : Radial a g) :
    V a f ⊔ V a g = V a (f ⊔ g) := by
  unfold layer
  rw [← Probe.focus_sup _ _ _ D.le, raster_sup hf hg]

lemma layer_defect (hf : Radial a f) (hg : Radial a g) :
    (V a f).defect (V a g) = Asymptotic.const (U B) (cost (L.μShape D.J S 1) f g) := by
  unfold layer
  rw [Probe.defect_focus _ _ _ D.le, raster_defect hf hg]

lemma layer_pull (hf : Radial a f) (hab : a ≤ b) (hc : Score L c k) :
    (V a f).pull (up b) (sc L S c) = V b (bend b k f) := by
  unfold layer
  rw [pull_sc_raise hab, Probe.pull_focus _ _ _ D.le, Probe.focus_raise _ D.le (up_le hab),
    ← pull_sc_raise hab, raster_pull hf hab hc]

end OAI.NumberTheory.Beal.LocalModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductTransfer
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {c : B} {f g : ℝ → ℝ}
variable [Bose]

namespace H

omit [Bose] in
lemma radial_transferred (hk : 0 ≤ k) (hf : Radial a f) (hg : Radial a g) :
    Radial a (transferred k f g) :=
  hf.of_le (hf.measurable.min (hg.measurable.add (measurable_const.div measurable_id')))
    (fun _ hr => le_min (hf.le hr) ((hg.le hr).trans (le_add_of_nonneg_right (div_nonneg hk hr.le))))
    (fun _ _ => min_le_left ..)

end H
open H

local notation "P" => L.raster I S

/-- Profile formula for transfer. -/
lemma raster_transfer (hf : Radial a f) (hg : Radial a g) (hc : Score L c k) :
    (P a f).transfer (sc L S c) (P a g) = P a (transferred k f g) := by
  have h := radial_transferred hc.nonneg hf hg
  have hl : P a (transferred k f g) ≤ P a f :=
    raster_mono h hf (fun _ _ => min_le_left ..)
  symm
  apply Probe.eq_of_len
  · rw [Probe.le_transfer_iff _ _ _ (tap_le_raster hg), raster_pull h le_rfl hc]
    exact ⟨hl, raster_mono (radial_bend h le_rfl hc.nonneg) hg
      (fun _ hr => max_le (hg.le hr) (sub_le_iff_le_add.mpr (min_le_right ..)))⟩
  · rw [Probe.len_transfer _ _ (tap_le_raster hg), eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
      ← Probe.defect_of_ge hl,
      raster_pull hf le_rfl hc, raster_defect hf h, raster_defect (radial_bend hf le_rfl hc.nonneg) hg]
    refine congrArg _ <| cost_congr _ fun r hr => ?_
    unfold bend transferred
    have := hg.le hr
    grind

lemma eventual_transfer (hc : Score L c k) (hs : 0 < s)
    (hm : Measurable f) (hf : ∀ b, Radial b (bend b k f)) :
    ∀ᶠ b in atBot,
      (P b (line b h s)).transfer (sc L S c) (P b (bend b k f)) ⊔ Probe.tap (up a) =
        P a (line a h s ⊓ fun r => max a (f r)) := by
  have hd : Radial a (line a h s) := radial_line hs
  obtain ⟨l, hl, he⟩ := hd.lower
  filter_upwards [eventually_le_atBot a, eventually_le_atBot (a - k / l)] with b ha hb
  have he' : Radial b (line b h s) := radial_line hs
  have hr : Radial a (line a h s ⊓ fun r => max a (f r)) :=
    hd.of_le (hd.measurable.min (measurable_const.max hm))
      (fun _ hp => le_min (hd.le hp) (le_max_left ..)) (fun _ _ => min_le_left ..)
  have ht := radial_transferred hc.nonneg he' (hf b)
  rw [raster_transfer he' (hf b) hc, raster_raise ht ha]
  refine raster_congr (ht.raise ha) hr fun r hp => ?_
  simp only [Pi.inf_apply, transferred, line, bend]
  rw [← max_add_add_right, sub_add_cancel, sup_inf_left, ← max_assoc a b, max_eq_left ha]
  rcases lt_or_ge r l with hlt | hrl
  · have : max a (h - s / r) = a := he r hp hlt
    rw [this, min_eq_left (le_max_left ..), min_eq_left (le_max_left ..)]
  · have : b + k / r ≤ a := (add_le_add le_rfl (div_le_div_of_nonneg_left hc.nonneg hl hrl)).trans
      (le_sub_iff_add_le.mp hb)
    rw [← max_assoc, max_eq_left this]

lemma eventual_transfer_le (hf : Radial a f) (hc : Score L c k) (hk : 0 < k) (hs : 0 < s) :
    ∀ᶠ b in atBot, (P b (line b h s)).transfer (sc L S c) (P b (bend b k f)) ≤ P a f := by
  filter_upwards [eventual_transfer (I := I) (S := S) (a := a) (h := h)
    hc hs hf.measurable (fun _ => radial_bend_pos hf hk)] with b hb
  refine (le_sup_left.trans_eq hb).trans (raster_mono ?_ hf ?_)
  · exact (radial_line hs).inf (hf.raise le_rfl)
  · exact fun _ hr => (min_le_right ..).trans (max_le (hf.le hr) le_rfl)

lemma eventual_transfer_lines (hc : Score L c k) (hs : 0 < s) (ht : 0 < t + k) {j : ℝ} :
    ∀ᶠ b in atBot,
      (P b (line b h s)).transfer (sc L S c) (P b (line b j (t + k))) ⊔ Probe.tap (up a) =
        P a (line a h s ⊓ line a j t) := by
  let f := fun r => j - t / r
  have he : ∀ b, bend b k f = line b j (t + k) := by
    intro b; funext r
    dsimp only [f, bend, line]
    rw [sub_sub, add_div]
  simpa only [he] using!
    eventual_transfer (I := I) (S := S) (a := a) (h := h) (f := f) hc hs (by fun_prop)
      (fun b => (he b).symm ▸ radial_line ht)

end OAI.NumberTheory.Beal.LocalModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductUnary
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {T : Shape} {a d : ℝ} {f : ℝ → ℝ}

lemma re_line (a b s d : ℝ) :
    re d (line a b s) = line a b (s / d) := by
  funext r
  unfold re line bend
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

variable (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i))
local notation "P" => L.raster I S
local notation "Q" => L.raster I T

variable {φ}
variable [Bose]

namespace Law
variable (law : Law I d φ)
include law

lemma has_line {s b : ℝ} (hs : 0 < s) {W : World L.series} {x}
    (hx : W.Has (P a (line a b (s / d))) x) :
    W.Has (Q a (line a b s)) (fun i w => φ i (x i w)) := by
  rw [raster_line hs]
  rw [raster_line (div_pos hs law.pos)] at hx
  exact (World.has_pull.mp (hx.mono (law.pull hs))).2

lemma tent_le {s b h : ℝ} (hs : 0 < s) :
    (Q a (line a b s ⊓ line a h (-s))).pull (up a) φ ≤
      P a (re d (line a b s ⊓ line a h (-s))) := by
  change _ ≤ P a (re d (line a b s) ⊓ re d (line a h (-s)))
  rw [re_line, re_line]
  obtain ⟨k, hk⟩ := exists_gt s
  obtain ⟨c, c', hc, hc', scale⟩ := law.homogeneous (hs.trans hk)
  have hk : 0 < -s + k := by linarith
  obtain ⟨e, h₁, h₂⟩ :=
    ((eventual_transfer_lines (I := I) (S := T) (a := a) (h := b) (j := h) hc hs hk).and
     (eventual_transfer_lines (I := I) (S := S) (a := a) (h := b) (j := h) (t := -s / d)
       hc' (div_pos hs law.pos) (by rw [← add_div]; exact div_pos hk law.pos))).exists
  rw [← h₁, ← h₂, ← add_div, Probe.le_iff]
  intro W x
  rw [World.has_pull, World.has_sup, World.has_sup,
    World.has_transfer, World.has_transfer, World.has_tap, World.has_tap]
  rintro ⟨⟨y, hy, hx⟩, ht⟩
  refine ⟨ht, ⟨_, law.has_line hk hy, (law.has_line hs hx).congr ?_⟩,
    ht.1.map _, ht.2.map _⟩
  filter_upwards [scale] with i hi
  funext w
  rw [map_sub, hi]

lemma lsc_le (hf : Radial a f) (hf' : LowerSemicontinuous f) :
    (Q a f).pull (up a) φ ≤ P a (re d f) := by
  rw [Probe.le_iff]
  intro W x hx
  have hf₂ : Radial a (re d f) := hf.dilate law.pos
  have ht := hx.mono (tap_le_raster hf₂)
  rw [World.has_pull]
  refine ⟨ht, World.has_of_approx (hx.typed.map _) fun ε hε => ?_⟩
  let μ := L.μShape I T 1
  let p j := W.Has (Q a j) (fun i w => φ i (x i w))
  suffices ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    refine ⟨_, hj', ?_⟩
    rw [raster_defect hf hj, Asymptotic.const_le]
    exact hc
  refine approx_of_local μ hf p ?_ ?_ ?_ hε
  · unfold p; rw [raster_const, World.has_tap]
    exact ⟨hx.typed.map _, (World.has_tap.mp ht).2.map _⟩
  · intro _ _ hg hj pg pj
    unfold p; rw [← raster_sup hg hj, World.has_sup]
    exact ⟨pg, pj⟩
  · intro r hr t ha ht
    obtain ⟨_, ⟨_, _, _, hs, rfl⟩, hle, k⟩ := local_tent hf hf' hr ha ht
    exact ⟨_, radial_tent hs, (World.has_pull.mp (hx.mono
      ((law.tent_le hs).trans (raster_mono ((radial_tent hs).dilate law.pos) hf₂
         fun _ hr => hle _ (mul_pos law.pos hr))))).2, k⟩

lemma le (hf : Radial a f) :
    (Q a f).pull (up a) φ ≤ P a (re d f) := by
  rw [← Probe.defect_eq_zero]
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const fun ε hε => ?_) (Probe.defect_nonneg _ _)
  have hf' : Radial a (re d f) := hf.dilate law.pos
  obtain ⟨g, hg, hg', hle, hc⟩ := exists_lsc (L.μShape I S 1) hf' hε
  apply le_trans (Probe.defect_mono (P' := P a g) ?_ le_rfl)
  · rw [raster_defect hg hf', zero_add, Asymptotic.const_le]
    exact hc
  have hd := inv_pos.mpr law.pos
  have he : re d (re d⁻¹ g) = g := funext fun _ => by unfold re; rw [inv_mul_cancel_left₀ law.pos.ne']
  rw [← he]
  have hg₂ : Radial a (re d⁻¹ g) := hg.dilate hd
  refine (Probe.pull_mono φ (raster_mono hf hg₂ ?_)).trans
    (law.lsc_le hg₂ (hg'.comp (continuous_const.mul continuous_id')))
  intro r hr
  simpa only [re, mul_inv_cancel_left₀ law.pos.ne'] using hle _ (mul_pos hd hr)

lemma piece {g h : ℝ → ℝ} (hf : Radial a f) (hg : Radial a g) (hh : Radial a h)
    (ns : ∀ r, 0 < r → max (g r) (h r) = f r)
    (ni : ∀ r, 0 < r → min (g r) (h r) = a)
    (exact : P a (re d f) ≤ (Q a f).pull (up a) φ) :
    P a (re d g) ≤ (Q a g).pull (up a) φ := by
  have e : Q a f = Q a g ⊔ Q a h := by
    rw [raster_sup hg hh]
    exact (raster_congr (hg.sup hh) hf ns).symm
  rw [e, Probe.pull_sup] at exact
  have hg' : Radial a (re d g) := hg.dilate law.pos
  have hh' : Radial a (re d h) := hh.dilate law.pos
  have hl : P a (re d g) ≤ P a (re d f) :=
    raster_mono hg' (hf.dilate law.pos) (fun _ hr =>
      (le_max_left ..).trans_eq (ns _ (mul_pos law.pos hr)))
  have hu := (hl.trans exact).trans (sup_le_sup le_rfl (law.le hh))
  have hd : P a (re d g) ⊓ P a (re d h) = Probe.tap (up a) := by
    rw [raster_inf hg' hh', ← raster_const]
    exact raster_congr (hg'.inf hh') (.const _) (fun _ hr => ni _ (mul_pos law.pos hr))
  have he := Probe.modular (P a (re d h)) (law.le hg)
  rw [inf_comm, hd, sup_eq_left.mpr (Probe.tap_le_pull _ _ _), inf_of_le_right hu] at he
  exact he.ge

omit law [Bose] in
lemma radial_piecewise {g : ℝ → ℝ} (hf : Radial a f) (hg : Radial a g)
    {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    Radial a (s.piecewise f g) := by
  apply (hf.sup hg).of_le (hf.measurable.piecewise hs hg.measurable)
  · intro r hr
    exact iteInduction (fun _ => hf.le hr) (fun _ => hg.le hr)
  · intro r hr
    simp only [Set.piecewise]
    split <;> simp

lemma eq (hf : Radial a f)
    (ex : ∀ b, (q L I T a b 1).pull (up a) φ = q L I S a b (1 / d)) :
    (Q a f).pull (up a) φ = P a (re d f) := by
  classical
  let line' (b : ℚ) := line a b 1
  let s b := {r | line' b r ≤ f r}
  let g b := (s b).piecewise (line' b) (fun _ => a)
  apply le_antisymm (law.le hf)
  rw [← Probe.defect_le_zero]
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  let p j := P a j ≤ (Q a f).pull (up a) φ
  have hf' : Radial a (re d f) := hf.dilate law.pos
  suffices ∃ j, Radial a j ∧ p j ∧ cost (L.μShape I S 1) (re d f) j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    apply le_trans (Probe.defect_mono le_rfl hj')
    rwa [raster_defect hf' hj, zero_add, Asymptotic.const_le]
  refine approx_of_countable _ hf' p ?_ (fun b => re d (g b)) ?_ ?_ hε
  · intro _ _ hi hj pi pj
    unfold p; rw [← raster_sup hi hj]
    exact sup_le pi pj
  · intro b
    have hl : Radial a (line' b) := radial_line one_pos
    have hs : MeasurableSet (s b) := measurableSet_le hl.measurable hf.measurable
    have hg : Radial a (g b) := radial_piecewise hl (.const _) hs
    have le : Q a (g b) ≤ Q a f := by
      refine raster_mono hg hf fun r hr => ?_
      simp only [g, Set.piecewise]
      split
      · exact ‹r ∈ s b›
      · exact hf.le hr
    have he : P a (re d (line' b)) ≤ (Q a (line' b)).pull (up a) φ := by
      unfold line'
      rw [re_line, raster_line one_pos, raster_line (one_div_pos.mpr law.pos), ex]
    refine ⟨hg.dilate law.pos, (law.piece hl hg
      (radial_piecewise (.const _) hl hs) ?_ ?_ he).trans (Probe.pull_mono _ le)⟩
    all_goals
      intro r hr
      simp only [g, Set.piecewise]
      split <;> simp [hl.le hr]
  · intro r hr t _ ht
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (add_lt_add_left ht (1 / (d * r)))
    have hx : d * r ∈ s b :=
      max_le (hf.le (mul_pos law.pos hr)) (sub_le_iff_le_add.mpr hb'.le)
    refine ⟨b, ?_⟩
    unfold re g
    rw [piecewise_eq_of_mem _ _ _ hx]
    exact (le_sub_iff_add_le.mpr hb.le).trans (le_max_right ..)

end Law

variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)

omit [Bose] in
lemma score_pow {c : B} {k : ℝ} (hc : Score L c k) (n : ℕ) :
    Score L (c ^ n) (n * k) :=
  ⟨L.O.pow_mem hc.mem _, by rw [map_pow, hc.av, ← Real.exp_nat_mul, mul_neg]⟩

omit [Bose] in
private lemma rescale (m n s : ℝ) : s / (n / m) = m * (s / n) := by
  rw [div_div_eq_mul_div, mul_comm s, mul_div_assoc]

include hm hn in
lemma unary_law (g : Shape.Unary m n S T) :
    Law (L := L) I ((n : ℝ) / m) (fun _ => g.f) where
  pos := by positivity
  pull {a b s} hs := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
      L.bose.pull_query_unary_le (I := I) (a := up a) (c := up b) g (div_pos hs hn).le
  homogeneous {k} hk := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨c, hc⟩ := exists_score L (div_pos hk hn)
    rw [rescale]
    refine ⟨c ^ n, _, ?_, score_pow hc m, ?_⟩
    · simpa only [mul_div_cancel₀ _ hn.ne'] using score_pow hc n
    · filter_upwards [L.eventually_mem_S hc.mem] with i hi x
      rw [sc, sc, L.red_pow hi, L.red_pow hi, g.f_scale]

include hm hn in
lemma raster_pull_unary_le (hf : Radial a f) (g : Shape.Unary m n S T) :
    (Q a f).pull (up a) (fun _ => g.f) ≤ P a (fun r => f ((n : ℝ) / m * r)) :=
  (unary_law hm hn g).le hf

include hm hn in
lemma raster_pull_unary (hf : Radial a f) (g : Shape.Unary m n S T) (hg : g.Reflects) :
    (Q a f).pull (up a) (fun _ => g.f) = P a (fun r => f ((n : ℝ) / m * r)) := by
  refine (unary_law hm hn g).eq hf fun b => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
    L.bose.pull_query_unary (I := I) (a := up a) (c := up b) hg (one_div_pos.mpr hn).le

lemma raster_pull_bilin_le {V : Shape} (hf : Radial a f) (g : Shape.Bilin V S T)
    (c : ∀ i, V.X (L.R i)) :
    (Q a f).pull (up a) (fun i => g.f (c i)) ≤ P a f := by
  suffices Law I 1 (fun i => g.f (c i)) by
    simpa only [show re 1 f = f by funext r; simp [re]] using this.le hf
  refine ⟨one_pos, ?_, ?_⟩
  · intro a b s hs
    rw [div_one, Probe.le_iff]
    intro W x hx
    refine World.has_pull.mpr ⟨hx.mono (tap_le_q hs.le), ?_⟩
    simpa only [zero_add] using L.bose.has_query_bilin g le_rfl hs.le (W.has_const _ c) hx
  · intro k hk
    obtain ⟨_, h⟩ := exists_score L hk
    rw [div_one]
    exact ⟨_, _, h, h, Eventually.of_forall fun _ _ => g.scale_r ..⟩

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductFrobenius
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H

open Cone Profile ProbeCalculus G Filter MeasureTheory OAI.NumberTheory.ABC.Witt

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I : Sector} {a d : ℝ} {f : ℝ → ℝ} [Bose]
variable {Ω : World L.series}

local notation "T" => (Probe.tap (up a) : L.Screen I Shape.id)
local notation "P" => L.raster I Shape.id a f

lemma has_low (hf : Radial a f) {c} (hc : Score L c d) (he : Low a d f)
    {x} (hx : Ω.Has T x) (hd : ∀ᶠ i in U B, ∀ w, L.red i c ∣ x i w) :
    Ω.Has P x := by
  have hl : (P).pull (up a) (sc L .id c) ≤ T := by
    rw [raster_pull hf le_rfl hc]
    exact raster_le_tap (radial_bend hf le_rfl hc.nonneg)
      (fun _ hr => max_le le_rfl (sub_le_comm.mpr ((le_div_iff₀' hr).mpr (he _ hr))))
  refine (World.has_pull.mp ((hx.post_tap (fun i => Function.invFun (sc L .id c i))).mono hl)).2.congr ?_
  exact hd.mono fun _ hi => funext fun w => Function.invFun_eq ((hi w).imp fun _ h => h.symm)

lemma has_low_congr (hf : Radial a f) {c} (hc : Score L c d) (he : Low a d f)
    {x y} (hx : Ω.Has P x) (hy : Ω.Has T y)
    (hd : ∀ᶠ i in U B, ∀ w, L.red i c ∣ y i w - x i w) :
    Ω.Has P y := by
  rw [← sub_add_cancel y x]
  exact (has_low hf hc he (hy.sub (hx.mono (tap_le_raster hf))) hd).add hx

/-! ### Truncation lifts -/

variable {m n : ℕ}

attribute [local instance] OAI.NumberTheory.Beal.LocalModel.H.instFactPrimeValNat
omit [Bose] in
lemma μ_witt_succ :
    L.μShape I (W.shape p (n + 1)) 1 =
      L.μShape I (W.shape p n) 1 + L.μShape I .id (1 / ((p ^ n : ℕ) : ℝ)) := by
  rw [μShape_id]
  change Measure.sum (fun j : Fin (n + 1) => L.μ I (1 / ((p ^ j.val : ℕ) : ℝ))) =
    Measure.sum (fun j : Fin n => L.μ I (1 / ((p ^ j.val : ℕ) : ℝ))) + _
  rw [Measure.sum_fintype, Measure.sum_fintype, Fin.sum_univ_castSucc]
  rfl

lemma integral_scale (hf : Radial a f) {b : ℝ} (hb : 0 < b) :
    ∫ r, f r - a ∂L.μShape I .id b =
      ∫ r, f (b * r) - a ∂L.μShape I .id 1 := by
  rw [μShape_id, μShape_id]
  have e := L.bose.μ_mul I 1 hb
  rw [one_mul] at e
  rw [e, integral_map (by fun_prop)]
  exact (hf.measurable.sub measurable_const).aestronglyMeasurable

lemma raster_pull_final (hf : Radial a f) :
    (L.raster I (W.shape p (n + 1)) a f).pull (up a) (fun _ => W.final) =
      L.raster I .id a (fun r => f (((p : ℝ) ^ n)⁻¹ * r)) := by
  have hp : 0 < p.val := p.prop.pos
  simpa only [Nat.cast_one, Nat.cast_pow, one_div] using
    (raster_pull_unary (L := L) (I := I) (by positivity) one_pos hf (W.final_op p n)
      (W.reflects_final p n))

lemma raster_pull_trunc_le (hf : Radial a f) (h : m ≤ n) :
    (L.raster I (W.shape p m) a f).pull (up a) (fun _ => (W.trunc h).toAddMonoidHom) ≤
      L.raster I (W.shape p n) a f := by
  simpa only [Nat.cast_one, div_one, one_mul] using
    (raster_pull_unary_le (L := L) (I := I) one_pos one_pos hf (W.trunc_op p h))

lemma raster_push_trunc_succ (hf : Radial a f) :
    (L.raster I (W.shape p (n + 1)) a f).push (fun _ => (W.trunc n.le_succ).toAddMonoidHom) =
      L.raster I (W.shape p n) a f := by
  apply Probe.push_eq_of_exact (fun _ => W.final)
    (fun _ => W.trunc_surjective _) (fun _ => W.exact_final)
    (tap_le_raster hf) (raster_pull_trunc_le hf _)
  have hp : 0 < p.val := p.prop.pos
  have ht : 0 < ((p : ℝ) ^ n)⁻¹ := by positivity
  rw [raster_pull_final hf, raster_cap hf, raster_cap hf, raster_cap (hf.dilate ht), μ_witt_succ,
    integral_add_measure (integrable_base _ hf) (integrable_base _ hf),
    Nat.cast_pow, one_div, integral_scale hf ht, map_add]

lemma has_trunc_lift (hf : Radial a f)
    {x} (hx : Ω.Has (L.raster I (W.shape p m) a f) x) (h : m ≤ n) :
    ∃ y, Ω.Has (L.raster I (W.shape p n) a f) y ∧ (fun j ω => W.trunc h (y j ω)) = x := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨x, hx, rfl⟩
  | succ n h ih =>
    obtain ⟨z, hz, rfl⟩ := ih
    rw [← raster_push_trunc_succ hf,
      World.has_push (fun _ => W.trunc_surjective _)] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, hy, rfl⟩

lemma has_base_lift (n : ℕ)
    (hf : Radial a f)
    {x} (hx : Ω.Has (L.raster I .id a f) x) :
    ∃ y, Ω.Has (L.raster I (W.shape p (n + 1)) a f) y ∧ (fun j ω => W.base (y j ω)) = x := by
  have hh : Ω.Has ((L.raster I (W.shape p 1) a f).pull (up a) (fun _ => W.final)) x := by
    rw [raster_pull_final hf]
    simpa only [pow_zero, inv_one, one_mul] using hx
  obtain ⟨y, hy, e⟩ := has_trunc_lift hf (World.has_pull.mp hh).2 (Nat.succ_pos n)
  refine ⟨y, hy, ?_⟩
  funext j ω
  exact congrArg W.base (congrFun (congrFun e j) ω)

lemma has_raster_ghost (hf : Radial a f)
    {x} (hx : Ω.Has (L.raster I (W.shape p (n + 1)) a (fun r => f (((p ^ n : ℕ) : ℝ) * r))) x) :
    Ω.Has (L.raster I .id a f) (fun j ω => W.ghost (x j ω)) := by
  have hp : 0 < p.val := p.prop.pos
  have h := raster_pull_unary_le (L := L) (I := I) one_pos (by positivity) hf (W.ghost_op p n)
  simp only [Nat.cast_one, div_one] at h
  exact (World.has_pull.mp (hx.mono h)).2

omit [Bose] in
lemma score_p : Score L p.val (-Real.log (L.av p.val)) :=
  ⟨natCast_mem _ _, by rw [neg_neg, Real.exp_log L.av_p_pos]⟩

theorem has_raster_frob (hf : Radial a f) (he : Low a (-Real.log (L.av p.val)) f)
    (q : ℕ) (hq : ∃ n : ℕ, q = p.val ^ n)
    {x} (hx : Ω.Has (L.raster I .id a (fun r => f (q * r))) x) :
    Ω.Has P (fun i w => x i w ^ q) := by
  obtain ⟨n, rfl⟩ := hq
  have ht : 0 < ((p ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos p.prop.pos n
  obtain ⟨y, hy, rfl⟩ := has_base_lift n (hf.dilate ht) hx
  refine has_low_congr hf score_p he (has_raster_ghost hf hy)
    ((hx.mono (tap_le_raster (hf.dilate ht))).post_tap (fun _ x => x ^ (p ^ n : ℕ))) ?_
  simp only [red_natCast]
  exact Eventually.of_forall fun _ _ => W.ghost_dvd _

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Saturation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.Saturation

open Cone Profile ProbeCalculus G H Filter Set MeasureTheory
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {F : Type} [Finite F] {q : ℕ}

variable {l : F → B}

local notation "X" => code L l

lemma Labels.sep_code (hl : Labels L q l) :
    ∀ᶠ i in U B, Pairwise (fun x y => L.av (L.lift i (X i x) - L.lift i (X i y)) = 1) := by
  filter_upwards [eventually_all.mpr fun x => L.eventually_mem_S (hl.mem x)] with i hi x y hxy
  let u := L.lift i (X i x) - L.lift i (X i y)
  let v := l x - l y
  have hu : L.av (u - v) < 1 := by
    apply lt_of_le_of_lt _ (L.threshold_lt i)
    apply (L.red_eq_iff ((L.S i).sub_mem (L.lift_mem _) (L.lift_mem _))
      ((L.S i).sub_mem (hi x) (hi y))).mp
    rw [L.red_sub (L.lift_mem _) (L.lift_mem _), L.red_sub (hi x) (hi y), red_lift, red_lift]
    rfl
  have hv : L.av v = 1 := hl.sep x y hxy
  have h := hu.trans_eq hv.symm
  simpa only [sub_add_cancel, max_eq_right hu.le, hv] using L.ultra.add_eq_max_of_ne h.ne

lemma Labels.inj (hl : Labels L q l) :
    ∀ᶠ i in U B, Function.Injective (X i) := by
  filter_upwards [hl.sep_code] with i hi x y h
  by_contra hn
  simpa [h] using hi hn

lemma Labels.margin (hl : Labels L q l) : ∃ k, Margin L q l k := by
  have ht : Tendsto (fun k : ℝ => Real.exp (-k)) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun k => Real.exp (-k)) by fun_prop).tendsto 0
  have hp : 0 < -Real.log (L.av p.val) := neg_pos.mpr (Real.log_neg L.av_p_pos L.av_p_lt)
  have ha : ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ x, L.av (l x ^ q - l x) < Real.exp (-k) :=
    eventually_all.mpr fun x => ht.eventually (lt_mem_nhds (hl.fixed x))
  obtain ⟨k, hk, hlow, ha⟩ :=
    ((show ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < k from self_mem_nhdsWithin).and
      ((eventually_le_nhds hp).filter_mono nhdsWithin_le_nhds |>.and ha)).exists
  obtain ⟨c, hc⟩ := exists_score L hk
  refine ⟨k, hk, hlow, c, hc, eventually_all.mpr fun x => ?_⟩
  let y := (l x ^ q - l x) / c
  have hy : y ∈ L.O := by
    apply L.mem_O_of_lt
    rw [show y = _ from rfl, map_div₀, hc.av]
    exact (div_lt_one (Real.exp_pos _)).mpr (ha x)
  have hc0 : c ≠ 0 := fun h => (Real.exp_pos (-k)).ne (by rw [← hc.av, h, map_zero])
  filter_upwards [L.eventually_mem_S hy, L.eventually_mem_S hc.mem, L.eventually_mem_S (hl.mem x)]
    with i hy hc hx n
  have h : L.red i c ∣ X i x - X i x ^ q := by
    rw [← dvd_neg, neg_sub]
    refine ⟨L.red i y, ?_⟩
    rw [code, ← L.red_pow hx, ← L.red_sub ((L.S i).pow_mem hx _) hx,
      ← L.red_mul hc hy, show y = _ from rfl, mul_div_cancel₀ _ hc0]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ← sub_add_sub_cancel _ (X i x ^ q)]
    exact dvd_add h (dvd_trans ih (sub_dvd_pow_sub_pow ..))

variable [Bose] {I : Sector} {k A D a b t : ℝ} {s : Set ℝ}

local notation "P" => L.raster I Shape.id

omit [Bose] in
lemma radial (hs : IsBand s) : Radial a (rise a b s) :=
  (hs.window_rise a b).toRadial

omit [Finite F] in
lemma propagate
    (hq : ∃ m : ℕ, q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A)
    (hab : a ≤ b) (hd : D * (b - a) ≤ k)
    {W : World L.series} {x : W.Val (fun _ => F)}
    (hx : W.Has (P a (rise a b s)) (fun i w => X i (x i w))) :
    W.Has (P a (rise a b (Icc A D))) (fun i w => X i (x i w)) := by
  refine World.has_of_approx hx.typed fun ε hε => ?_
  let p₀ j := W.Has (P a j) (fun i w => X i (x i w))
  have hD := isBand_Icc hA D
  suffices ∃ j, Radial a j ∧ p₀ j ∧
      cost (L.μShape I .id 1) (rise a b (Icc A D)) j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    exact ⟨_, hj', by rwa [raster_defect (radial hD) hj, Asymptotic.const_le]⟩
  obtain ⟨m, hm⟩ := hq
  let s' (n : ℕ) := Icc A D ∩ ((fun r => r / (q : ℝ) ^ n) ⁻¹' s)
  obtain ⟨c, hc, hdiv⟩ := hk.dvd
  refine approx_of_countable _ (radial hD) p₀ ?_ (fun n => rise a b (s' n)) ?_ ?_ hε
  · intro _ _ hf hg pf pg
    unfold p₀; rw [← raster_sup hf hg, World.has_sup]
    exact ⟨pf, pg⟩
  · intro n
    have hs' : IsBand (s' n) :=
      hD.subset inter_subset_left (hD.measurable.inter (hs.measurable.preimage (by fun_prop)))
    have hf : Radial a (rise a b (s' n)) := radial hs'
    have he : Low a k (rise a b (s' n)) := by
      intro r hr
      by_cases hr : r ∈ s' n
      · rw [rise_of_mem _ _ hr, max_eq_right hab]
        exact (mul_le_mul_of_nonneg_right hr.1.2 (sub_nonneg.mpr hab)).trans hd
      · rw [rise_of_notMem _ _ hr, sub_self, mul_zero]
        exact hk.pos.le
    refine ⟨hf, has_low_congr hf hc he
      (has_raster_frob hf (fun r hr => (he r hr).trans hk.low) (q ^ n)
       ⟨m * n, by rw [pow_mul, hm]⟩ (hx.mono ?_))
      (hx.mono (tap_le_raster (radial hs)))
      (hdiv.mono fun _ hi w => hi _ _)⟩
    rw [Nat.cast_pow]
    have hqn : 0 < (q : ℝ) ^ n := by
      rw [hm]
      exact_mod_cast pow_pos (pow_pos p.prop.pos m) n
    refine raster_mono (hf.dilate hqn) (radial hs) fun r hr => ?_
    by_cases h : (q : ℝ) ^ n * r ∈ s' n
    · have hm : r ∈ s := by simpa only [mem_preimage, mul_div_cancel_left₀ _ hqn.ne'] using h.2
      rw [rise_of_mem _ _ h, rise_of_mem _ _ hm]
    · rw [rise_of_notMem _ _ h]
      exact (radial hs).le hr
  · intro r _ t hat ht
    have hr : r ∈ Icc A D := by
      by_contra hn
      rw [rise_of_notMem _ _ hn] at ht
      exact hat.not_gt ht
    obtain ⟨n, hn⟩ := h r hr.1
    rw [rise_of_mem _ _ hr] at ht
    exact ⟨n, ht.le.trans_eq (rise_of_mem _ _ (show r ∈ s' n from ⟨hr, hn⟩)).symm⟩

omit [Bose] in
lemma line_cost (μ : Measure ℝ) [Spectrum μ]
    (hab : a < b) (hA : 0 < A) (hD : 0 < D) :
    cost μ (line a b ((b - a) * A)) (rise a b (Icc A D)) ≤ μ.real (Ici D) * (b - a) := by
  have hs := mul_pos (sub_pos.mpr hab) hA
  let u := (Ici D).indicator (fun _ => b - a)
  have hu : (∫ r, u r ∂μ) = μ.real (Ici D) * (b - a) := by
    dsimp [u]
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul]
  have hint : Integrable u μ :=
    (integrable_indicator_iff measurableSet_Ici).mpr
      (integrableOn_const (Spectrum.tail _ hD).ne)
  have hf : Radial a (rise a b (Icc A D)) := radial (isBand_Icc hA _)
  rw [← hu]
  refine integral_le μ (cost_int μ (radial_line hs) hf) hint fun r hr => ?_
  have hle : line a b ((b - a) * A) r ≤ b :=
    max_le hab.le (sub_le_self _ (div_nonneg hs.le hr.le))
  unfold u
  by_cases h : r ∈ Ici D
  · rw [indicator_of_mem h]
    exact max_le (sub_le_sub hle (hf.le hr)) (sub_nonneg.mpr hab.le)
  rw [indicator_of_notMem h]
  apply max_le _ le_rfl
  rw [sub_nonpos]
  rcases le_total A r with hr' | hr'
  · rw [rise_of_mem _ _ (show r ∈ Icc A D from ⟨hr', (not_le.mp h).le⟩)]
    exact hle.trans (le_max_right ..)
  · apply le_trans _ (hf.le hr)
    exact max_le le_rfl (sub_le_comm.mpr ((le_div_iff₀ hr).mpr
      (mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr hab.le))))

variable [Nonempty F]
local notation "R" => Read L.series (fun _ => Env.atom I F)
local notation "T(" a ")" => (Read.tap (up a) (fun _ => id) : R)
local notation "S" => (Probe.read (P 0 (rise 0 t s)) X : R)
local notation "μ" => L.μShape I Shape.id 1

lemma read_propagate
    (hq : ∃ m : ℕ, q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) (hd : D * (b - a) ≤ k) :
    (P a (rise a b (Icc A D))).read X ≤ T(a) ⊔ S := by
  have hf : Radial 0 (rise 0 t s) := radial hs
  have hw : ∀ᶠ i in U B, (Env.atom I F).Typed I (X i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  rw [Read.le_iff]
  intro W x
  rw [World.sees_sup, World.sees_tap, World.sees_read hw, World.sees_read hw]
  rintro ⟨⟨hy, ht⟩, _, hx⟩
  have hle : P a (rise a b s) ≤ P 0 (rise 0 t s) ⊔ Probe.tap (up a) := by
    rw [raster_raise hf ha]
    refine raster_mono (radial hs) (hf.raise ha) fun r hr => ?_
    unfold rise
    split
    · exact max_le_max_left _ (hb.trans (le_max_right ..))
    · exact le_max_left ..
  exact ⟨hy, propagate hq hk hs hA h hab hd
    ((World.has_sup.mpr ⟨hx, World.has_tap.mpr ⟨hx.typed, ht.map X⟩⟩).mono hle)⟩

local notation "tail" => (Measure.real μ (Ici D))
local notation "fee" => (((Nat.card F : ℝ) - 1) * A)
local notation "C" => Asymptotic.const (U B)

lemma step (hl : Labels L q l) (hq : ∃ m : ℕ, q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) (hD : 0 < D)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) (hd : D * (b - a) ≤ k) :
    T(b).UB (T(a) ⊔ S) (C ((fee + tail) * (b - a))) := by
  have hr := mul_pos (sub_pos.mpr hab) hA
  have hv : T(b).UB ((P a (line a b ((b - a) * A))).read X) (C (fee * (b - a))) := by
    rw [mul_right_comm _ A, mul_assoc, raster_line hr]
    exact L.bose.ub_tap_read_ask (Eventually.of_forall fun _ => Env.typed_atom) hl.sep_code hr.le
  rw [add_mul, map_add]
  refine hv.trans (((Probe.read_ub (Eventually.of_forall fun _ => Env.typed_atom) _ _).mono le_rfl
    (read_propagate hq hk hs hA h ha hab.le hb hd)).weaken ?_)
  rw [raster_defect (radial_line hr) (radial (isBand_Icc hA _)), Asymptotic.const_le]
  exact line_cost _ hab hA hD

omit [Bose] in
lemma tap_nonpos (ha : a ≤ 0) (r : R) : T(a) ≤ r := by
  rw [Read.le_iff]
  intro W x hx
  exact World.sees_tap.mpr ⟨hx.assigns, hx.assigns.zero.cool (by simpa)⟩

lemma finite_bound (hl : Labels L q l) (hq : ∃ m : ℕ, q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) (hD : 0 < D) (ht : 0 < t) :
    T(t).UB S (C ((fee + tail) * t)) := by
  obtain ⟨n, hn⟩ := exists_lt_nsmul hk.pos (D * t)
  rw [nsmul_eq_mul] at hn
  have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left ((mul_pos hD ht).trans hn) hk.pos.le
  let z := t / n
  have hz : 0 < z := div_pos ht hn0
  have hz' : D * z ≤ k := by
    rw [show z = _ from rfl, ← mul_div_assoc]
    exact (div_le_iff₀' hn0).mpr hn.le
  have e : n * z = t := mul_div_cancel₀ _ hn0.ne'
  suffices ∀ m : ℕ, m * z ≤ t → T(m * z).UB S (C ((fee + tail) * (m * z))) by
    simpa only [e] using this n e.le
  intro m
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, map_zero]
    exact fun _ => Read.ub_zero (tap_nonpos le_rfl _)
  | succ m ih =>
    intro hb
    have hab : m * z < (m + 1 : ℕ) * z := by push_cast; gcongr; simp
    have hi := (ih (hab.le.trans hb)).sup_right S
    rw [sup_idem] at hi
    refine ((step hl hq hk hs hA h hD (by positivity) hab hb ?_).trans hi).weaken ?_
    · simpa [add_mul] using hz'
    · rw [← map_add, ← mul_add, sub_add_cancel]

theorem bound (hl : Labels L q l) (hq : ∃ m : ℕ, q = p.val ^ m)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) :
    T(t).UB S (C (fee * max 0 t)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_left ht, mul_zero, map_zero]
    exact Read.ub_zero (tap_nonpos ht _)
  rw [max_eq_right ht.le]
  obtain ⟨k, hk⟩ := hl.margin
  refine Read.ub_of_approx fun ε hε => ?_
  have htend : Tendsto (fun D => Measure.real μ (Ici D)) atTop (𝓝 0) := by
    have hm := tendsto_measure_iInter_atTop (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun _ _ h => Ici_subset_Ici.mpr h)
      ⟨1, (Spectrum.tail («μ» := μ) _ one_pos).ne⟩
    have e : (⋂ x : ℝ, Ici x) = ∅ := by ext; simp [exists_gt]
    rw [e, measure_empty] at hm
    simpa only [ENNReal.toReal_zero] using! (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hm
  obtain ⟨D, hD, hD'⟩ := ((eventually_gt_atTop 0).and
    (htend.eventually (ge_mem_nhds (div_pos hε ht)))).exists
  refine (finite_bound hl hq hk hs hA h hD ht).weaken ?_
  rw [← map_add, Asymptotic.const_le, add_mul]
  exact add_le_add le_rfl ((le_div_iff₀ ht).mp hD')

end OAI.NumberTheory.Beal.LocalModel.Saturation
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductLocalize
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a : ℝ} {f : ℝ → ℝ}
variable {D : Type} [Finite D]

private lemma common {α : Type*} (R : α → α → Prop) [IsTrans α R]
    (p : α → Prop) (hp : ∃ x, p x)
    (hdir : ∀ x y, p x → p y → ∃ z, p z ∧ R x z ∧ R y z)
    (x : D → α) (hx : ∀ i, p (x i)) :
    ∃ z, p z ∧ ∀ i, R (x i) z := by
  have : Nonempty {x // p x} := ⟨hp.choose, hp.choose_spec⟩
  have hd : Directed R (fun x : {x // p x} => x.val) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨z, hz, h⟩ := hdir x y hx hy
    exact ⟨⟨z, hz⟩, h⟩
  obtain ⟨z, hz⟩ := hd.finite_le (fun i => ⟨x i, hx i⟩)
  exact ⟨_, z.property, hz⟩

/-- A finite menu lattice rule. If at each radius satisfying
all demands under the target at that radius forces `good`,
the target itself is good.

Indeed join those demands for each realized signature, then meet
the resulting joins. -/
lemma lattice_rule (hf : Radial a f) (good : (ℝ → ℝ) → Prop)
    (mono : ∀ g, Radial a g → good g → (∀ r, 0 < r → g r ≤ f r) → good f)
    (inf : ∀ u v, Radial a u → Radial a v → good u → good v → good (u ⊓ v))
    (g : D → ℝ → ℝ) (hg : ∀ i, Radial a (g i))
    (h : ∀ r, 0 < r → ∀ j, Radial a j → (∀ i, g i r ≤ f r → g i ≤ j) → good j) :
    good f := by
  let sig (r : ℝ) := {i | g i r ≤ f r}
  have cover (d : Set D) (hd : d ∈ sig '' Ioi 0) :
      ∃ j, Radial a j ∧ good j ∧ ∀ r, 0 < r → sig r = d → j r ≤ f r := by
    let p j := Radial a j ∧ ∀ r, 0 < r → sig r = d → j r ≤ f r
    have hp : ∃ x, p x := ⟨_, .const _, fun _ hr _ => hf.le hr⟩
    have hdir : ∀ x y, p x → p y → ∃ z, p z ∧ x ≤ z ∧ y ≤ z := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨x ⊔ y, ⟨hx.sup hy, fun r hr e => max_le (hx' r hr e) (hy' r hr e)⟩, le_sup_left, le_sup_right⟩
    obtain ⟨j, ⟨hj, hj'⟩, hij⟩ := common (· ≤ ·) p hp hdir (fun i : d => g i)
      (fun i => ⟨hg _, fun r _ e => show i.val ∈ sig r from e.symm ▸ i.property⟩)
    obtain ⟨r, hr, rfl⟩ := hd
    exact ⟨j, hj, h r hr j hj (fun i hi => hij ⟨i, hi⟩), hj'⟩
  choose j hj hc hle using fun d : sig '' Ioi 0 => cover d d.property
  let p v := Radial a v ∧ good v
  have hp : ∃ x, p x :=
    ⟨_, hj ⟨_, 1, mem_Ioi.mpr one_pos, rfl⟩, hc _⟩
  have hdir : ∀ x y, p x → p y → ∃ z, p z ∧ x ≥ z ∧ y ≥ z := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨x ⊓ y, ⟨hx.inf hy, inf x y hx hy hx' hy'⟩, inf_le_left, inf_le_right⟩
  obtain ⟨z, ⟨hz, hz'⟩, hzj⟩ := common (· ≥ ·) p hp hdir j (fun d => ⟨hj d, hc d⟩)
  exact mono z hz hz' fun r hr => (hzj ⟨_, r, hr, rfl⟩ r).trans (hle _ r hr rfl)

variable [Bose]

/-- To prove an additive property of a value satisfying profile `f`,
it suffices to check on scaled values that are ready (before scaling)
at a single radius. -/
theorem localize (hf : Radial a f) (d : D → Demand)
    (W : World L.series) (I : Sector) (S : Shape) :
    ∀ᶠ b in atBot,
      ∀ (p : Val W S → Prop),
      (∀ x y, p x → p y → p (x + y)) →
      (∀ r, 0 ≤ r → ∀ c k, Score L c k → ∀ x, Ready W I S f d b r k x →
        p (fun i w => sc L S c i (x i w))) →
      ∀ x, W.Has (L.raster I S a f) x → p x := by
  -- Choose a score shift making every score positive.
  have : ∀ᶠ k in (atTop : Filter ℝ), ∀ j, 0 < (d j).score + k := by
    rw [eventually_all]
    exact fun j => (eventually_gt_atTop (-(d j).score)).mono fun _ h => by linarith
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop 0).and this).exists
  obtain ⟨c, hc⟩ := exists_score L hk
  -- Choose a single query dominating all positive-score demands.
  obtain ⟨h, hh⟩ := Finite.exists_le (fun j => (d j).height)
  have : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, 0 < (d j).score → s ≤ (d j).score := by
    rw [eventually_all]
    exact fun j => eventually_imp_distrib_left.mpr fun h => ge_mem_nhds h
  obtain ⟨s, hs, hs'⟩ :=
    ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
      (this.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [eventual_transfer_le (I := I) (S := S) (h := h) hf hc hk hs]
    with b hb p add test x hx
  obtain ⟨y, hy, hy'⟩ := World.has_transfer.mp (hx.mono hb)
  -- The residual satisfies every demand eligible at zero.
  let scale (z : Val W S) : Val W S := fun i w => sc L S c i (z i w)
  have hr : p (x - scale y) := by
    rw [raster_line hs] at hy'
    have rd : Ready W I S f d b 0 0 (x - scale y) := by
      intro j e
      have hj : 0 < (d j).score := by simpa [Demand.eligible] using e
      rw [add_zero]
      exact ⟨hj, hy'.mono (q_mono (hh _) hs.le (hs' _ hj))⟩
    simpa [sc] using! test 0 le_rfl 1 0 score_one _ rd
  -- For y itself, use the lattice rule and the tests at all positive radii.
  let good g := ∀ z, W.Has (L.raster I S b g) z → p (scale z)
  suffices good (bend b k f) by
    simpa using add _ _ hr (this y hy)
  have hf' : Radial b (bend b k f) := radial_bend_pos hf hk
  refine lattice_rule hf' good ?_ ?_
    (fun j => line b (d j).height ((d j).score + k)) (fun j => radial_line (hk' j)) ?_
  · exact fun _ hg h hle z hz => h z (hz.mono (raster_mono hg hf' hle))
  · intro u v hu hv u' v' z hz
    rw [← raster_inf hu hv, World.has_inf] at hz
    obtain ⟨w, uw, vw⟩ := hz
    have he : scale (z - w) + scale w = scale z := by
      funext i x
      simp [scale]
    exact he ▸ add _ _ (v' _ vw) (u' _ uw)
  · intro r hr g hg h z hz
    apply test r hr.le c k hc z
    intro j hj
    refine ⟨hk' j, ?_⟩
    rw [← raster_line (hk' j)]
    apply hz.mono
    apply raster_mono (radial_line (hk' j)) hg
    intro x _
    apply h j _ x
    unfold line bend
    apply max_le_max_left
    unfold Demand.eligible at hj
    rw [add_div, ← sub_sub]
    exact sub_le_sub_right (sub_le_comm.mpr ((le_div_iff₀' hr).mpr hj.le)) _

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductSeparation
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

open scoped Pointwise
variable {I J K : Sector} {f g h : ℝ → ℝ} {r t u v : ℝ}

private lemma intersection
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hi : r * K.lo ≤ u * I.hi + v * J.hi)
    (lo : u * I.lo + v * J.lo ≤ r * K.hi) :
    ∃ x ∈ I, ∃ y ∈ J, ∃ z ∈ K, u * x + v * y = r * z := by
  have hes : (((fun x => u * x) '' Icc I.lo I.hi + (fun x => v * x) '' Icc J.lo J.hi) ∩
      ((fun x => r * x) '' Icc K.lo K.hi)).Nonempty := by
    have hI := mul_le_mul_of_nonneg_left I.lt.le hu
    have hJ := mul_le_mul_of_nonneg_left J.lt.le hv
    have hK := mul_le_mul_of_nonneg_left K.lt.le hr
    rw [image_mul_left_Icc hu I.lt.le, image_mul_left_Icc hv J.lt.le, image_mul_left_Icc hr K.lt.le,
      Icc_add_Icc hI hJ, Icc_inter_Icc, nonempty_Icc]
    exact max_le (le_min (add_le_add hI hJ) lo) (le_min hi hK)
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, z, hz, e⟩ := hes
  exact ⟨_, hx, _, hy, _, hz, e.symm⟩

/-- Separation for a single pair of radii. -/
lemma separate (he : EnergyLe I J K f g h)
    (hr : 0 < r) (ht : t < h r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ p : Pair I J K, p.reaches r t ∧ p.left.eligible f u ∧ p.right.eligible g v := by
  by_contra hn
  let ok (S : Plane) (c a b : ℝ) :=
    (∀ x ∈ I, temp x S ≤ a) ∧ (∀ x ∈ J, temp x S ≤ b) ∧ (∀ x ∈ K, c ≤ temp x S)
  have hfail (S c a b) (h : ok S c a b) :
      r * (c - t) ≤ u * (a - f u) + v * (b - g v) := by
    by_contra! hx
    obtain ⟨d, hd, hd'⟩ := exists_between (lt_sub_iff_add_lt.mpr hx)
    obtain ⟨e, he, he'⟩ := exists_between (lt_sub_comm.mp hd')
    exact hn ⟨⟨S, ⟨a, d⟩, ⟨b, e⟩, c, h.1, h.2.1, h.2.2⟩, lt_sub_iff_add_lt'.mp he', hd, he⟩
  have test (S c a b) (h : ok S c a b) :
      r * c ≤ u * a + v * b := by
    by_contra! hx
    obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hx) (r * t - u * f u - v * g v)

    rw [nsmul_eq_mul] at hn
    have hm {x y : ℝ} (le : x ≤ y) := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)
    have hscale : ok ((n : ℝ) • S) (n * c) (n * a) (n * b) := by
      simp only [ok, temp_smul]
      exact ⟨fun x hx => hm (h.1 x hx), fun x hx => hm (h.2.1 x hx), fun x hx => hm (h.2.2 x hx)⟩
    linarith only [hn, hfail _ _ _ _ hscale]
  have hup (c) : ok (up c) c c c := by simp [ok]
  have hadd : u + v = r := by
    linarith only [test _ _ _ _ (hup 1), test _ _ _ _ (hup (-1))]
  let S : Plane := PiLp.single 2 0 1
  have hS (x) : temp x S = x := by simp [S, temp]
  have hpos : ok S K.lo I.hi J.hi := by
    simp only [ok, hS]
    exact ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.1⟩
  have hneg : ok (-S) (-K.hi) (-I.lo) (-J.lo) := by
    simp only [ok, temp_neg, hS, neg_le_neg_iff]
    exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.2⟩
  obtain ⟨x, hx, y, hy, z, hz, e⟩ := intersection hu hv hr.le (test _ _ _ _ hpos)
    (by linarith only [test _ _ _ _ hneg])
  linarith only [mul_lt_mul_of_pos_left ht hr, he x hx y hy z hz _ _ _ hu hv hr hadd e,
    hfail _ _ _ _ (hup 0)]

lemma Demand.eventual (d : Demand) (hf : LowerSemicontinuous f)
    (h : d.eligible f u) :
    ∀ᶠ x in 𝓝 u, 0 ≤ x → d.eligible f x := by
  have ht : Continuous (fun y : ℝ => u * (d.height - y)) := by fun_prop
  obtain ⟨y, hy, hy'⟩ := ((show ∀ᶠ y in 𝓝[<] (f u), y < f u from self_mem_nhdsWithin).and
    (((ht.tendsto _).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists
  have ht : Continuous (fun x : ℝ => x * (d.height - y)) := by fun_prop
  filter_upwards [hf u y hy, (ht.tendsto _).eventually (gt_mem_nhds hy')] with x hx hx' h0
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.le _) h0) hx'

lemma low_eligible {a b w : ℝ} (hf : Radial w f) (ha : a ≤ w)
    (hu : 0 ≤ u) (hb : -u < b) :
    Demand.eligible ⟨a - 1, b⟩ f u := by
  change u * _ < b
  refine lt_of_le_of_lt ?_ hb
  rcases hu.eq_or_lt with rfl | hu
  · simp
  rw [← mul_neg_one]
  exact mul_le_mul_of_nonneg_left (by dsimp <;> linarith [hf.le hu]) hu.le

lemma finite_menu (he : EnergyLe I J K f g h)
    (hf : Radial u f) (hg : Radial v g)
    (hf' : LowerSemicontinuous f) (hg' : LowerSemicontinuous g)
    (hr : 0 < r) (ht : t < h r) :
    ∃ (s : Set ℝ) (D : Set (Pair I J K)), IsBand s ∧ s ∈ 𝓝 r ∧ D.Finite ∧
      (∀ p ∈ D, ∀ x ∈ s, p.reaches x t) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → ∃ p ∈ D, p.left.eligible f x ∧ p.right.eligible g y) := by
  let V (p : Pair I J K) := interior
      {x : ℝ × ℝ | 0 ≤ x.1 → 0 ≤ x.2 → p.left.eligible f x.1 ∧ p.right.eligible g x.2}
  let B := {p : Pair I J K | p.reaches r t}

  let a := min u v
  obtain ⟨M, hM⟩ := exists_gt (1 - r * (a - 1 - t))
  have hcov : Icc 0 M ×ˢ Icc 0 M ⊆ ⋃ p ∈ B, V p := by
    intro x hx
    obtain ⟨p, hp, h₁, h₂⟩ := separate he hr ht hx.1.1 hx.2.1
    refine mem_iUnion₂.mpr ⟨p, hp, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(continuous_fst.tendsto x).eventually (Demand.eventual _ hf' h₁),
      (continuous_snd.tendsto x).eventually (Demand.eventual _ hg' h₂)]
    exact fun _ h k hx hy => ⟨h hx, k hy⟩
  obtain ⟨D, hDB, hD, hcov⟩ := (isCompact_Icc.prod isCompact_Icc).elim_finite_subcover_image
    (fun _ _ => isOpen_interior) hcov
  let p := Pair.vertical I J K (a - 1) (-M) 1
  let q := Pair.vertical I J K (a - 1) 1 (-M)
  let E := insert p (insert q D)
  have hE : E.Finite := (hD.insert _).insert _
  have hEB : E ⊆ B :=
    insert_subset (show -M + 1 < r * (a - 1 - t) by linarith only [hM])
      (insert_subset (show 1 + -M < r * (a - 1 - t) by linarith only [hM]) hDB)
  have hreach : ∀ᶠ x in 𝓝 r, ∀ p ∈ E, p.reaches x t := by
    rw [hE.eventually_all]
    exact fun p hp => (tendsto_id.mul_const (p.height - t)).eventually (lt_mem_nhds (hEB hp))
  obtain ⟨l, d, hld, hs, hreach⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (inter_mem (Ioi_mem_nhds hr) hreach)
  have hl : 0 < l := (hreach (left_mem_Icc.mpr (hld.1.trans hld.2))).1
  refine ⟨_, _, isBand_Icc hl d, hs, hE, fun _ hp _ hx => (hreach hx).2 _ hp, ?_⟩
  intro x y hx hy
  rcases lt_or_ge M x with h | hx'
  · exact ⟨p, Or.inl rfl,
      low_eligible hf (min_le_left ..) hx (neg_lt_neg h),
      low_eligible hg (min_le_right ..) hy (neg_nonpos.mpr hy |>.trans_lt one_pos)⟩
  rcases lt_or_ge M y with h | hy'
  · exact ⟨q, Or.inr (Or.inl rfl),
      low_eligible hf (min_le_left ..) hx (neg_nonpos.mpr hx |>.trans_lt one_pos),
      low_eligible hg (min_le_right ..) hy (neg_lt_neg h)⟩
  obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp (hcov (a := (x, y)) ⟨⟨hx, hx'⟩, hy, hy'⟩)
  exact ⟨z, Or.inr (Or.inr hz), interior_subset h hx hy⟩

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ProductBinary
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable [Bose] {T V : Shape} {D : Cut} {W : World L.series}
variable {a b u v t : ℝ} {f g h : ℝ → ℝ} {s : Set ℝ}

variable (β : Shape.Bilin S T V)
variable {x : Val W S} {y : Val W T}

lemma input (hI : I ≤ J) {j : Plane} (ht : 0 ≤ t)
    (hu : ∀ r ∈ I, temp r j ≤ u)
    (hx : W.Has (q L I S b u t) x) :
    W.Has (L.query J S (up b) j t) x := by
  refine ((World.has_res hI).mp (hx.mono ?_)).2
  rw [L.bose.res_query ht hI]
  exact L.bose.query_mono ht le_rfl (by simpa)

lemma output (hs : IsBand s)
    {j : Plane} (hu : ∀ r ∈ D.J, u ≤ temp r j)
    (ht : 0 < t) {c : B} {k : ℝ} (hc : Score L c k)
    (he : ∀ r ∈ s, t - k ≤ r * (u - v))
    (hx : W.Has (L.query D.I S (up b) j t) x) :
    W.Has (L.layer D S b (rise b v s)) (scale c x) := by
  refine (World.has_pull (f := sc L S c) (a := up b) |>.mp (hx.mono ?_)).2
  have h := (hs.window_rise b v).toRadial
  rw [layer_pull h le_rfl hc, layer, Probe.focus_le_iff D.le (L.bose.tap_le_query ht.le),
    L.bose.res_query ht.le D.le]
  apply le_trans (b := q L D.J S b u t) _ (L.bose.query_mono ht.le le_rfl (by simpa))
  rw [← raster_line ht]
  apply raster_mono (radial_bend h le_rfl hc.nonneg) (radial_line ht)
  intro r hr
  have hlo := sub_le_self b (div_nonneg hc.nonneg hr.le)
  unfold bend line
  by_cases hrs : r ∈ s
  · rw [rise_of_mem _ _ hrs, ← max_sub_sub_right, ← max_assoc, max_eq_left hlo]
    apply max_le_max_left
    have := (div_le_iff₀' hr).mpr (he r hrs)
    rw [sub_div] at this
    linarith only [this]
  rw [rise_of_notMem _ _ hrs, max_eq_left hlo]
  exact le_max_left ..

/-- One term of the localized product. -/
lemma term (hI : I ≤ D.I) (hJ : J ≤ D.I)
    (hs : IsBand s) (z : Pair I J D.J) (hz : ∀ r ∈ s, z.reaches r t)
    {c d : B} (hc : Score L c u) (hd : Score L d v)
    (hx : 0 < z.left.score + u ∧
      W.Has (q L I S b z.left.height (z.left.score + u)) x)
    (hy : 0 < z.right.score + v ∧
      W.Has (q L J T b z.right.height (z.right.score + v)) y) :
    W.Has (L.layer D V b (rise b t s)) (product β (scale c x) (scale d y)) := by
  have h := L.bose.has_query_bilin β hx.1.le hy.1.le
    (input hI hx.1.le z.temp_left hx.2)
    (input hJ hy.1.le z.temp_right hy.2)
  refine (output hs z.temp_lower (add_pos hx.1 hy.1) (hc.mul hd) ?_ h).congr ?_
  · intro r hr
    rw [add_add_add_comm, add_sub_cancel_right]
    exact (hz r hr).le
  · filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd
    funext w
    dsimp only [scale, sc, product]
    rw [β.scale_l, β.scale_r, L.red_mul hc hd, V.scale_mul_apply]

lemma local_term (hI : I ≤ D.I) (hJ : J ≤ D.I) (hf : Radial u f) (hg : Radial v g)
    (hx : W.Has (L.raster I S u f) x) (hy : W.Has (L.raster J T v g) y)
    (hs : IsBand s) {M : Set (Pair I J D.J)} (hM : M.Finite)
    (h : ∀ z ∈ M, ∀ r ∈ s, z.reaches r t)
    (hcov : ∀ x y, 0 ≤ x → 0 ≤ y → ∃ z ∈ M, z.left.eligible f x ∧ z.right.eligible g y) :
    ∀ᶠ b in atBot, W.Has (L.layer D V b (rise b t s)) (product β x y) := by
  have : Finite M := hM
  filter_upwards [localize hf (fun z : M => z.val.left) W I S,
    localize hg (fun z : M => z.val.right) W J T] with b h₁ h₂
  let P := L.layer D V b (rise b t s)
  refine h₁ (fun x => W.Has P (product β x y)) ?_ ?_ x hx
  · intro x z hx hz
    exact (hx.add hz).congr (Eventually.of_forall fun i => funext fun w => by simp [product])
  intro r hr c k hc x hx
  refine h₂ (fun y => W.Has P (product β (scale c x) y)) ?_ ?_ y hy
  · intro y z hy hz
    exact (hy.add hz).congr (Eventually.of_forall fun i => funext fun w => by simp [product])
  intro s hs' d l hd y hy
  obtain ⟨z, hz, h₁, h₂⟩ := hcov r s hr hs'
  exact term β hI hJ hs z (h z hz) hc hd (hx ⟨z, hz⟩ h₁) (hy ⟨z, hz⟩ h₂)

lemma tap_le (hf : Radial u f) (hu : a ≤ u) :
    Probe.tap (up a) ≤ L.raster I S u f :=
  (Probe.tap_mono (up_le hu)).trans (tap_le_raster hf)

lemma product_lsc (hf : Radial u f) (hg : Radial v g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v) (hI : I ≤ D.I) (hJ : J ≤ D.I)
    (he : EnergyLe I J D.J f g h)
    (hf' : LowerSemicontinuous f) (hg' : LowerSemicontinuous g)
    (hx : W.Has (L.raster I S u f) x) (hy : W.Has (L.raster J T v g) y) :
    W.Has (L.layer D V a h) (product β x y) := by
  have ht : W.Has (Probe.tap (up a) : L.Screen D.I V) (product β x y) := by
    obtain ⟨h₁, h₂⟩ := World.has_tap.mp (hx.mono (tap_le hf hu))
    obtain ⟨k₁, k₂⟩ := World.has_tap.mp (hy.mono (tap_le hg hv))
    exact World.has_tap.mpr ⟨(h₁.mono hI).map₂ (k₁.mono hJ) (fun _ x y => β.f x y),
      h₂.map₂ k₂ (fun _ x y => β.f x y)⟩
  refine World.has_of_approx ht.typed ?_
  intro ε hε
  let μ := L.μShape D.J V 1
  let p j := W.Has (L.layer D V a j) (product β x y)
  suffices ∃ j, Radial a j ∧ p j ∧ cost μ h j ≤ ε by
    obtain ⟨j, hj, hj', hne⟩ := this
    refine ⟨_, hj', ?_⟩
    rw [layer_defect hh hj, Asymptotic.const_le]
    exact hne
  refine approx_of_local μ hh p ?_ ?_ ?_ hε
  · unfold p; rw [layer_const]; exact ht
  · intro _ _ hi hj pi pj
    unfold p; rw [← layer_sup hi hj, World.has_sup]
    exact ⟨pi, pj⟩
  · intro r hr t _ ht'
    obtain ⟨s, M, hs, hs', hM, hz, hcov⟩ := finite_menu he hf hg hf' hg' hr ht'
    obtain ⟨b, hb, hb'⟩ := ((eventually_le_atBot a).and
      (local_term β hI hJ hf hg hx hy hs hM hz hcov)).exists
    have h := (hs.window_rise b t).toRadial
    refine ⟨_, h.raise hb, ?_, ?_⟩
    · unfold p; rw [← layer_raise h hb, World.has_sup]
      exact ⟨hb', ht⟩
    · filter_upwards [hs'] with x hx
      rw [rise_of_mem _ _ hx]
      exact (le_max_right ..).trans (le_max_right ..)

/-- Bilinear profile rule for measurable inputs. -/
theorem read_product_le (hf : Radial u f) (hg : Radial v g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v) (hI : I ≤ D.I) (hJ : J ≤ D.I)
    (he : EnergyLe I J D.J f g h)
    {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} {x : ∀ i, X i → S.X (L.R i)} {y : ∀ i, X i → T.X (L.R i)}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i))
    (hy : ∀ᶠ i in U B, (A i).Typed J (y i))
    (hz : ∀ᶠ i in U B, (A i).Typed D.I (fun w => β.f (x i w) (y i w))) :
    ((L.layer D V a h).read (fun i w => β.f (x i w) (y i w)) : Read L.series A) ≤
      (L.raster I S u f).read x ⊔ (L.raster J T v g).read y := by
  rw [Read.le_iff_ub_zero]
  refine Read.ub_of_approx fun ε hε => ?_
  obtain ⟨f', h₁, k₁, l₁, n₁⟩ := exists_lsc (L.μShape I S 1) hf (half_pos hε)
  obtain ⟨g', h₂, k₂, l₂, n₂⟩ := exists_lsc (L.μShape J T 1) hg (half_pos hε)
  have ub := (Probe.read_ub hx (L.raster I S u f') (L.raster I S u f)).sup
    (Probe.read_ub hy (L.raster J T v g') (L.raster J T v g))
  refine (ub.mono ?_ le_rfl).weaken ?_
  · rw [Read.le_iff]
    intro W x
    rw [World.sees_sup, World.sees_read hx, World.sees_read hy, World.sees_read hz]
    rintro ⟨⟨a, hx⟩, _, hy⟩
    exact ⟨a, product_lsc β h₁ h₂ hh hu hv hI hJ (he.mono l₁ l₂ (fun _ _ => le_rfl)) k₁ k₂ hx hy⟩
  · rw [raster_defect h₁ hf, raster_defect h₂ hg, zero_add, ← map_add, Asymptotic.const_le]
    exact (add_le_add n₁ n₂).trans_eq (add_halves _)

end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterInterpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
open G

variable [Bose]

lemma interp_layer {D : Cut} {a b m : ℝ} {f g h : ℝ → ℝ} {t : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} {x : ∀ i, X i → S.X (L.R i)}
    (hx : ∀ᶠ i in U B, (A i).Typed D.I (x i)) :
    Read.Interp t ((L.layer D S a f).read x : Read L.series A)
      ((L.layer D S b g).read x) ((L.layer D S m h).read x) := by
  let p (P : L.Screen D.I S) :=
    Read.Interp t ((L.layer D S a f).read x : Read L.series A)
      ((L.layer D S b g).read x) (P.read x)
  have psup {P R} (hp : p P) (hr : p R) : p (P ⊔ R) := by
    unfold p at *
    rw [Probe.read_sup hx]
    simpa only [sup_idem] using hp.sup hr
  -- Suffices that two balanced shifts fit under the endpoints.
  have fit {n j} (hj : Radial n j) (d : ℝ)
      (h₀ : ∀ r, 0 < r → j r ≤ f r + t * d)
      (h₁ : ∀ r, 0 < r → j r ≤ g r + (t - 1) * d) :
      p (L.layer D S n j) := by
    have e : (0 : Plane) = (1 - t) • up (-(t * d)) + t • up (-((t - 1) * d)) := by
      rw [← up_mul, ← up_mul, ← up_add, show (1 - t) * (-(t * d)) + t * (-((t - 1) * d)) = 0 by ring, up_zero]
    have h := Read.interp_read_shift hx (L.layer D S n j) e
    rw [Probe.shift_zero, layer_shift hj, layer_shift hj] at h
    exact h.mono
      (Probe.read_mono hx (layer_mono (hj.shift _) hf fun r hr => sub_le_iff_le_add.mpr (h₀ r hr)))
      (Probe.read_mono hx (layer_mono (hj.shift _) hg fun r hr => sub_le_iff_le_add.mpr (h₁ r hr)))
      le_rfl
  -- This gives the tap, since m is also bounded by the combination.
  have tap : p (Probe.tap (up m)) := by
    obtain ⟨r, ea, eb, em, hr⟩ := (hf.near.and (hg.near.and (hh.near.and self_mem_nhdsWithin))).exists
    have hm := hle r hr
    rw [ea, eb, em] at hm
    rw [← layer_const (L := L) (D := D) (S := S)]
    exact fit (.const _) (b - a) (fun r hr => by linarith only [hf.le hr, hm])
      (fun r hr => by linarith only [hg.le hr, hm])
  -- Place a profile under the endpoints for any prescribed shift difference.
  let j (d r : ℝ) := min (h r) (min (f r + t * d) (g r + (t - 1) * d))
  let j' d r := max m (j d r)
  have hj (d : ℝ) : Radial m (j' d) ∧ p (L.layer D S m (j' d)) := by
    have hj : Radial (min m (min (a + t * d) (b + (t - 1) * d))) (j d) :=
      hh.inf₂ ((hf.shift _).inf₂ (hg.shift _))
    refine ⟨hj.raise (min_le_left ..), ?_⟩
    unfold j'
    rw [← layer_raise hj (min_le_left ..)]
    exact psup (fit hj d
      (fun _ _ => (min_le_right ..).trans (min_le_left ..))
      (fun _ _ => (min_le_right ..).trans (min_le_right ..))) tap
  -- Rationals suffice to cover the desired profile.
  have hcov (r) (hr : 0 < r) (y) (_ : m < y) (hy : y < h r) :
      ∃ d : ℚ, y ≤ j' d r := by
    have hs : IsOpen {d | y < j' d r} := isOpen_lt continuous_const (by unfold j' j; fun_prop)
    obtain ⟨d, hd⟩ := Rat.denseRange_cast.exists_mem_open hs
      ⟨g r - f r, lt_max_of_lt_right <| lt_min hy (lt_min
        (by linarith only [hy, hle r hr]) (by linarith only [hy, hle r hr]))⟩
    exact ⟨d, le_of_lt hd⟩

  apply Read.interp_of_approx
  intro ε hε
  obtain ⟨j, hj, hp, he⟩ := approx_of_countable (L.μShape D.J S 1) hh
    (fun j => p (L.layer D S m j))
    (by
      intro f g hf hg p₁ p₂
      rw [← layer_sup hf hg]
      exact psup p₁ p₂)
    (fun d : ℚ => j' d) (fun d => hj d) hcov hε
  have he' : 0 ≤ Asymptotic.const (U B) ε := Asymptotic.const_nonneg.mpr hε.le
  refine ⟨_, _, _, hp, (Read.ub_refl _).weaken he', (Read.ub_refl _).weaken he',
    (Probe.read_ub hx ..).weaken ?_⟩
  rwa [layer_defect hh hj, Asymptotic.const_le]

end OAI.NumberTheory.Beal.LocalModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ZoomBasic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

lemma radial (hf : Radial a f) (i : Z.I) : Radial a (phys Z i f) :=
  hf.dilate (Z.b_pos i)

lemma win :
    Z.win I S a f = Probe.pack Z.u (fun i => frame Z i I S a f) :=
  Z.win_def ..

lemma view {D : Cut} :
    Z.view D S a f =
      Probe.pack Z.u (fun i => (Z.lab i).layer D S a (phys Z i f)) := by
  rw [ScaledModel.view, win, ← Probe.pack_focus _ _ _ D.le]

variable [Bose]

lemma ae_ν (i : Z.I) {p : ℝ → Prop} (h : ∀ᵐ r ∂logHaar, p r) :
    ∀ᵐ r ∂ν Z i I S, p r :=
  Measure.ae_sum_iff.mpr fun _ => ae_mono ((Z.lab i).bose.μ_le_logHaar _ _) h

lemma map (i : Z.I) :
    Measure.map (fun r => Z.b i * r) ((Z.lab i).μShape I S 1) = ν Z i I S := by
  unfold ν μShape
  rw [Measure.map_sum (by fun_prop)]
  congr 1; ext1
  rw [←(Z.lab i).bose.μ_mul _ _ (Z.b_pos i), div_mul_eq_mul_div, one_mul]

lemma integral_phys (i : Z.I) (f : ℝ → ℝ) :
    (∫ r, phys Z i f r ∂(Z.lab i).μShape I S 1) = ∫ r, f r ∂ν Z i I S := by
  rw [← map, (mul_me (Z.b_pos i)).integral_map]

lemma defect (i : Z.I) (hf : Radial a f) (hg : Radial a g) :
    (frame Z i I S a f).defect (frame Z i I S a g) =
      Asymptotic.const _ (cost (ν Z i I S) f g) := by
  unfold frame
  rw [raster_defect (radial Z hf i) (radial Z hg i)]
  exact congrArg _ (integral_phys Z i (fun r => max (f r - g r) 0))

lemma integrable_ν (hf : Integrable f logHaar) (i : Z.I) :
    Integrable f (ν Z i I S) := by
  unfold ν μShape
  let := Fintype.ofFinite S.D
  rw [Measure.sum_fintype]
  exact integrable_finsetSum_measure.mpr fun _ _ =>
    hf.mono_measure ((Z.lab i).bose.μ_le_logHaar _ _)

lemma tendsto_ν (I : Sector) (S : Shape) (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ r, f r ∂ν Z i I S) Z.u
      (𝓝 (Nat.card S.D * I.mass * ∫ r, f r ∂logHaar)) := by
  unfold ν μShape
  let := Fintype.ofFinite S.D
  simp_rw [Measure.sum_fintype, integral_finsetSum_measure
    (fun _ _ => hf.mono_measure ((Z.lab _).bose.μ_le_logHaar _ _))]
  rw [mul_assoc, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine tendsto_finsetSum _ fun d _ => ?_
  exact Bose.tends_μ _ _ (Z.tendsto_b.atTop_div_const (by exact_mod_cast S.pos d)) hf

lemma win_const : Z.win I S a (fun _ => a) = Probe.tap (up a) := by
  rw [win]
  simp only [frame, raster_const, Probe.pack_tap]

lemma win_mono_ae (hf : Radial a f) (hg : Radial b g)
    (hab : a ≤ b) (h : ∀ᵐ r ∂logHaar, f r ≤ g r) :
    Z.win I S a f ≤ Z.win I S b g := by
  rw [win, win]
  refine Probe.pack_mono (.of_forall fun i => raster_mono_ae (radial Z hf i) (radial Z hg i) hab ?_)
  have hi := ae_ν (I := I) (S := S) Z i h
  rw [← map] at hi
  exact ae_of_ae_map (by fun_prop) hi

lemma win_sup (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊔ Z.win I S a g = Z.win I S a (fun r => max (f r) (g r)) := by
  rw [win, win, win, ← Probe.pack_sup]
  exact Probe.pack_congr (.of_forall fun i => raster_sup (radial Z hf i) (radial Z hg i))

lemma win_inf (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊓ Z.win I S a g = Z.win I S a (fun r => min (f r) (g r)) := by
  rw [win, win, win, ← Probe.pack_inf]
  exact Probe.pack_congr (.of_forall fun i => raster_inf (radial Z hf i) (radial Z hg i))

lemma win_raise (hf : Radial a f) (hab : a ≤ b) :
    Z.win I S a f ⊔ Probe.tap (up b) = Z.win I S b (fun r => max b (f r)) := by
  rw [← win_const Z, win, win, win, ← Probe.pack_sup]
  refine Probe.pack_congr (.of_forall fun i => ?_)
  unfold frame
  rw [raster_const, raster_raise (radial Z hf i) hab]

lemma win_res (hf : Radial a f) (h : J ≤ I) :
    (Z.win I S a f).res J = Z.win J S a f := by
  rw [win, win, ← Probe.pack_res _ _ h]
  exact Probe.pack_congr (.of_forall fun i => (Z.lab i).raster_laws.res (radial Z hf i) h)

lemma win_shift (hf : Radial a f) (t : ℝ) :
    (Z.win I S a f).shift (up t) = Z.win I S (a + t) (fun r => f r + t) := by
  rw [win, win, ← Probe.pack_shift]
  exact Probe.pack_congr (.of_forall fun i => (Z.lab i).raster_laws.shift (radial Z hf i) _)

lemma tap_le_win (hf : Radial a f) : Probe.tap (up a) ≤ Z.win I S a f := by
  rw [← win_const Z]
  exact win_mono_ae Z (.const _) hf le_rfl (logHaar_ae_pos.mono fun _ hr => hf.le hr)

lemma view_shift {D : Cut} (hf : Radial a f) (t : ℝ) :
    (Z.view D S a f).shift (up t) = Z.view D S (a + t) (fun r => f r + t) := by
  rw [view, view, ← Probe.pack_shift]
  exact Probe.pack_congr (.of_forall fun i => layer_shift (radial Z hf i) _)

lemma win_cap_μ (hf : Radial a f) :
    (Z.win I S a f).cap (up a) =
      Asymptotic.mk Z.U (fun j => ∫ r, f r - a ∂ν Z j.1 I S) := by
  rw [← Probe.defect_tap_right (tap_le_win Z hf), ← win_const Z, win, win, Probe.defect_pack]
  simp_rw [defect Z _ hf (Radial.const _), cost_base _ hf, ← Asymptotic.mk_const]
  rw [Asymptotic.pack_mk]

lemma win_len_sub (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => f r - g r) logHaar) :
    (Z.win I S a f).len - (Z.win I S a g).len =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - g r ∂logHaar) := by
  have eq : (Z.win I S a f).cap (up a) - (Z.win I S a g).cap (up a) =
      (Z.win I S a f).len - (Z.win I S a g).len := sub_sub_sub_cancel_right ..
  rw [← eq, win_cap_μ Z hf, win_cap_μ Z hg, ← Asymptotic.mk_sub, Asymptotic.mk_eq_const]
  apply ((tendsto_ν Z I S hi).comp Z.tendsto_fst).congr
  intro j
  rw [Function.comp_apply, ← integral_sub (integrable_base _ hf) (integrable_base _ hg)]
  simp

lemma win_hinge {s : ℝ} (hs : 0 < s) :
    Z.win I S a (fun r => max a (b - s / r)) =
      Probe.pack Z.u (fun i => (Z.lab i).query I S (up a) (up b) (s / Z.b i)) := by
  simp_rw [Z.win_def, ← div_div]
  exact Probe.pack_congr (.of_forall fun i => raster_line (div_pos hs (Z.b_pos i)))

end OAI.NumberTheory.Beal.ScaledModel.Zooming
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ZoomScale
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

lemma phys_dilate (i : Z.I) (d : ℝ) :
    phys Z i (fun r => f (d * r)) = fun r => phys Z i f (d * r) := by
  funext
  unfold phys
  rw [mul_left_comm]

lemma pull (T : Shape) (g : ∀ j, T.X (Z.R j) →+ S.X (Z.R j)) :
    (Z.win I S a f).pull (up a) g =
      Probe.pack Z.u (fun i => (frame Z i I S a f).pull (up a) (fun j => g (i, j))) := by
  rw [win, Probe.pack_pull]

variable [Bose] {T V : Shape} {m n : ℕ}

lemma win_pull_unary_le (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) :
    (Z.win I T a f).pull (up a) (fun _ => g.f) ≤
      Z.win I S a (fun r => f ((n : ℝ) / m * r)) := by
  rw [pull, win]
  refine Probe.pack_mono (.of_forall fun i => ?_)
  unfold frame
  rw [phys_dilate]
  exact H.raster_pull_unary_le hm hn (radial Z hf i) g

lemma win_pull_unary (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) (hg : g.Reflects) :
    (Z.win I T a f).pull (up a) (fun _ => g.f) =
      Z.win I S a (fun r => f ((n : ℝ) / m * r)) := by
  rw [pull, win]
  refine Probe.pack_congr (.of_forall fun i => ?_)
  unfold frame
  rw [phys_dilate]
  exact H.raster_pull_unary hm hn (radial Z hf i) g hg

lemma win_pull_bilin_le (hf : Radial a f) (g : Shape.Bilin S T V)
    (c : ∀ j, S.X (Z.R j)) :
    (Z.win I V a f).pull (up a) (fun j => g.f (c j)) ≤ Z.win I T a f := by
  rw [pull, win]
  exact Probe.pack_mono (.of_forall fun i => H.raster_pull_bilin_le (radial Z hf i) g _)

/-- Continuity of tilt: the test function `1/r`, restricted away from zero,
is log-integrable, so we can directly use convergence of measures to
bound the defect. -/
lemma pack_bend_le (hf : Radial a f) {k l : Z.I → ℝ}
    (hk : ∀ᶠ i in Z.u, 0 ≤ k i) (hl : ∀ᶠ i in Z.u, 0 ≤ l i)
    {d : ℝ} (ht : Tendsto k Z.u (𝓝 d)) (ht' : Tendsto l Z.u (𝓝 d)) :
    Probe.pack Z.u (fun i => frame Z i I S a (bend a (k i) f)) ≤
      Probe.pack Z.u (fun i => frame Z i I S a (bend a (l i) f)) := by
  obtain ⟨m, hm, hfm⟩ := hf.lower
  let g := (Ici m).indicator (fun r => r⁻¹)
  have hg : Integrable g logHaar :=
    (integrable_indicator_iff measurableSet_Ici).mpr (logHaar_integrableOn_Ici_inv hm)
  let e := fun i => |l i - k i| * ∫ r, g r ∂ν Z i I S
  have he : Tendsto e Z.u (𝓝 0) := by
    simpa using (ht'.sub ht).abs.mul (tendsto_ν Z I S hg)
  rw [← Probe.defect_le_zero, Probe.defect_pack]
  have eq : Asymptotic.pack Z.u (LocalModel.U Z.B) (fun i => Asymptotic.const _ (e i)) = 0 := by
    rw [Asymptotic.pack_const, Asymptotic.mk_eq_const.mpr he, map_zero, map_zero]
  rw [← eq]
  apply Asymptotic.pack_mono
  filter_upwards [hk, hl] with i hk hl
  have h₁ := radial_bend hf le_rfl hk
  have h₂ := radial_bend hf le_rfl hl
  unfold e
  rw [defect Z i h₁ h₂, Asymptotic.const_le, ← integral_const_mul]
  apply integral_le _ (cost_int _ h₁ h₂) ((integrable_ν Z hg i).const_mul _)
  intro r hr
  unfold g bend
  by_cases h : r ∈ Ici m
  · rw [indicator_of_mem h, ←div_eq_mul_inv]
    have nn : 0 ≤ |l i - k i| / r := by positivity
    apply max_le ((max_sub_max_le_max ..).trans _) nn
    rw [sub_self, sub_sub_sub_cancel_left, ← sub_div]
    exact max_le nn (div_le_div_of_nonneg_right (le_abs_self _) hr.le)
  · rw [indicator_of_notMem h, mul_zero, hfm r hr (not_le.mp h),
      max_eq_left (sub_le_self _ (div_nonneg hk hr.le))]
    exact max_le (sub_nonpos.mpr (le_max_left ..)) le_rfl

lemma frame_pull (hf : Radial a f) {i : Z.I} {c : Z.B} {k : ℝ}
    (hc : Score (Z.lab i) c k)
    {x : ∀ j, Z.R (i, j)} (hx : ∀ᶠ j in LocalModel.U Z.B, (Z.lab i).red j c = x j) :
    (frame Z i I S a f).pull (up a) (fun j => S.scale (x j)) =
      frame Z i I S a (bend a (Z.b i * k) f) := by
  have he : phys Z i (bend a (Z.b i * k) f) = bend a k (phys Z i f) := by
    funext r
    unfold phys bend
    rw [mul_div_mul_left _ _ (Z.b_pos i).ne']
  unfold frame
  rw [he, ← raster_pull (radial Z hf i) le_rfl hc]
  apply probe_ext
  intro W y
  rw [World.has_pull, World.has_pull, and_congr_right_iff]
  intro _
  exact ⟨fun h => h.congr (hx.mono fun j hj => by rw [sc, hj]),
    fun h => h.congr (hx.mono fun j hj => by rw [sc, hj])⟩

lemma win_pull_scale (hf : Radial a f) {c d} (hc : Z.Val c d) :
    (Z.win I S a f).pull (up a) (fun j => S.scale (c j)) =
      Z.win I S a (fun r => max a (f r - d / r)) := by
  have hd : ∀ᶠ _ in Z.u.toFilter, 0 ≤ d := Eventually.of_forall fun _ => hc.nonneg
  obtain ⟨x, hx, hc, ht⟩ := hc
  let k := fun i => -Real.log ((Z.lab i).av (x i))
  have hk : ∀ᶠ i in Z.u, Score (Z.lab i) (x i) (k i) := by
    filter_upwards [hx] with i hi
    exact ⟨hi.1, by rw [show -k i = _ from neg_neg _, Real.exp_log ((Z.lab i).av.pos hi.2)]⟩
  have hl : ∀ᶠ i in Z.u, 0 ≤ Z.b i * k i :=
    hk.mono fun i hi => mul_nonneg (Z.b_pos i).le hi.nonneg
  rw [pull, win]
  refine Eq.trans ?_ (le_antisymm
    (pack_bend_le Z hf hl hd ht tendsto_const_nhds)
    (pack_bend_le Z hf hd hl tendsto_const_nhds ht))
  apply Probe.pack_congr
  filter_upwards [hk, Z.eventually_iff.mp hc] with i hk hi using frame_pull Z hf hk hi

end OAI.NumberTheory.Beal.ScaledModel.Zooming
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ZoomApply
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

variable {D : Cut} {h : ℝ → ℝ} {T V : Shape}
variable {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {x : ∀ j, X j → S.X (Z.R j)}

lemma read_win (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j)) :
    ((Z.win I S a f).read x : Read Z.series A) =
      Read.pack Z.u (fun i => ((frame Z i I S a f).read (fun j => x (i, j)) :
        Read _ (fun j => A (i, j)))) := by
  rw [win, Read.pack_read _ (Z.eventually_iff.mp hx)]

lemma read_view (hx : ∀ᶠ j in Z.U, (A j).Typed D.I (x j)) :
    ((Z.view D S a f).read x : Read Z.series A) =
      Read.pack Z.u (fun i => (((Z.lab i).layer D S a (phys Z i f)).read (fun j => x (i, j)) :
        Read _ (fun j => A (i, j)))) := by
  rw [view, Read.pack_read _ (Z.eventually_iff.mp hx)]

variable [Bose]

lemma interp_view {m t : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    (hx : ∀ᶠ j in Z.U, (A j).Typed D.I (x j)) :
    Read.Interp t ((Z.view D S a f).read x : Read Z.series A)
      ((Z.view D S b g).read x) ((Z.view D S m h).read x) := by
  rw [read_view Z hx, read_view Z hx, read_view Z hx]
  exact Read.interp_pack ((Z.eventually_iff.mp hx).mono fun i hi =>
    interp_layer (radial Z hf i) (radial Z hg i) (radial Z hh i)
      (fun _ hr => hle _ (mul_pos (Z.b_pos i) hr)) hi)

/-!
To transport a rule `Has input → Has output` (or binary variant),
pack a Reading inequality, then infer the rule in the zoomed world
by assigning letters with the input sector types. To assign these
letters, first translate to make freely available floor taps on the
inputs be at nonnegative temperature.
-/

variable {W : World Z.series}

lemma assign (hf : Radial a f) (ha : 0 ≤ a) {x : W.Val (fun j => S.X (Z.R j))}
    (hx : W.Has (Z.win I S a f) x) :
    W.Assigns (fun _ => Env.atom I _) x := by
  rw [World.assigns_atom, ← World.has_tap, ← up_zero]
  exact hx.mono ((Probe.tap_mono (up_le ha)).trans (tap_le_win Z hf))

section
variable {u v' : ℝ} (hf : Radial u f) (hg : Radial v' g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v') (hI : I ≤ D.I) (hJ : J ≤ D.I) (he : EnergyLe I J D.J f g h)
    (β : Shape.Bilin S T V)
include hf hg hh hu hv hI hJ he

lemma read_bilin {y : ∀ j, X j → T.X (Z.R j)}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j))
    (hy : ∀ᶠ j in Z.U, (A j).Typed J (y j))
    (hz : ∀ᶠ j in Z.U, (A j).Typed D.I (fun w => β.f (x j w) (y j w))) :
    ((Z.view D V a h).read (fun j w => β.f (x j w) (y j w)) : Read Z.series A) ≤
      (Z.win I S u f).read x ⊔ (Z.win J T v' g).read y := by
  rw [read_view Z hz, read_win Z hx, read_win Z hy, ← Read.pack_sup]
  apply Read.pack_mono
  rw [Z.eventually_iff] at hx hy hz
  filter_upwards [hx, hy, hz] with i hx hy hz
  exact H.read_product_le β (radial Z hf i) (radial Z hg i) (radial Z hh i) hu hv hI hJ
    (he.dilate (Z.b_pos i)) hx hy hz

lemma has_bilin (ha : 0 ≤ a)
    {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S u f) x) (hy : W.Has (Z.win J T v' g) y) :
    W.Has (Z.view D V a h) (fun j ω => β.f (x j ω) (y j ω)) := by
  let A j := (Env.atom I (S.X (Z.R j))).prod (Env.atom J (T.X (Z.R j)))
  have h₁ : ∀ᶠ j in Z.U, (A j).Typed I Prod.fst :=
    Eventually.of_forall fun _ _ _ h => h.1 le_rfl
  have h₂ : ∀ᶠ j in Z.U, (A j).Typed J Prod.snd :=
    Eventually.of_forall fun _ _ _ h => h.2 le_rfl
  have h₃ : ∀ᶠ j in Z.U, (A j).Typed D.I (fun w => β.f w.1 w.2) :=
    Eventually.of_forall fun _ _ _ h => by dsimp only; rw [h.1 hI, h.2 hJ]
  have ht : W.Assigns A (fun j ω => (x j ω, y j ω)) :=
    World.assigns_prod.mpr ⟨assign Z hf (ha.trans hu) hx, assign Z hg (ha.trans hv) hy⟩
  have hr := Read.le_iff.mp (read_bilin Z hf hg hh hu hv hI hJ he β h₁ h₂ h₃)
    W (fun j ω => (x j ω, y j ω))
  rw [World.sees_sup, World.sees_read h₁, World.sees_read h₂, World.sees_read h₃] at hr
  exact (hr ⟨⟨ht, hx⟩, ht, hy⟩).2

lemma has_view_bilin_mixed
    {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S u f) x) (hy : W.Has (Z.win J T v' g) y) :
    W.Has (Z.view D V a h) (fun j ω => β.f (x j ω) (y j ω)) := by
  rw [← World.has_shift (a := up (-a))] at hx hy ⊢
  rw [win_shift Z hf] at hx
  rw [win_shift Z hg] at hy
  rw [view_shift Z hh]
  exact has_bilin Z (hf.shift _) (hg.shift _) (hh.shift _)
    (by gcongr) (by gcongr) hI hJ (he.add (.const _)) β (by simp) hx hy
end

omit [Bose] in
lemma low_phys (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * Real.log v.resPrime.val) (i : Z.I) :
    ∀ r, 0 < r → r * (phys Z i f r - a) ≤ -Real.log ((Z.lab i).av v.resPrime.val) := by
  intro r hr
  apply le_of_mul_le_mul_left _ (Z.b_pos i)
  unfold phys
  rw [← mul_assoc]
  refine (he _ (mul_pos (Z.b_pos i) hr)).trans ?_
  rw [← map_natCast Z.emb, Z.av_emb, Real.log_rpow, v.abv_resPrime]
  · rw [Real.log_inv, mul_neg (Z.t i), neg_neg, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast v.resPrime.prop.one_lt.le))
    rcases lt_or_ge 0 κ with h|h
    · exact (Z.bt_eq h i).ge
    · exact h.trans (mul_pos (Z.b_pos i) (Z.t_pos i)).le
  · exact v.abv.pos (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero)

section
variable (hf : Radial a f) (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * Real.log v.resPrime.val)
    (q : ℕ) (hq : ∃ n : ℕ, q = v.resPrime.val ^ n)
include hf he hq

lemma read_frob
    {x : ∀ j, X j → Z.R j}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j)) :
    ((Z.win I .id a f).read (fun j w => x j w ^ q) : Read Z.series A) ≤
      (Z.win I .id a (fun r => f (q * r))).read x := by
  have hy : ∀ᶠ j in Z.U, (A j).Typed I (fun w => x j w ^ q) :=
    hx.mono fun _ hi => hi.post _
  rw [read_win (S := Shape.id) Z hx, read_win (S := Shape.id) Z hy]
  apply Read.pack_mono
  rw [Z.eventually_iff] at hx hy
  filter_upwards [hx, hy] with i hx hy
  unfold frame
  rw [phys_dilate, Read.le_iff]
  intro W x
  rw [World.sees_read hx, World.sees_read hy]
  rintro ⟨ha, hx⟩
  exact ⟨ha, H.has_raster_frob (radial Z hf i) (low_phys Z he i) q hq hx⟩

omit hf he [Bose] in
lemma pow_pos_real : (0 : ℝ) < q := by
  obtain ⟨n, rfl⟩ := hq
  exact_mod_cast pow_pos v.resPrime.prop.pos n

-- q852 port: OpenAI's ProbeCalculus.Definitions hides these bodies from importers (module system); this proof relies on that
seal OAI.NumberTheory.Beal.ProbeCalculus.Probe OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice OAI.NumberTheory.Beal.ProbeCalculus.Probe.len OAI.NumberTheory.Beal.ProbeCalculus.Probe.pi OAI.NumberTheory.Beal.ProbeCalculus.Probe.prod OAI.NumberTheory.Beal.ProbeCalculus.Probe.pull OAI.NumberTheory.Beal.ProbeCalculus.Probe.read OAI.NumberTheory.Beal.ProbeCalculus.Probe.res OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq OAI.NumberTheory.Beal.ProbeCalculus.Probe.tapSeq OAI.NumberTheory.Beal.ProbeCalculus.Probe.transfer OAI.NumberTheory.Beal.ProbeCalculus.Read OAI.NumberTheory.Beal.ProbeCalculus.Read.comap OAI.NumberTheory.Beal.ProbeCalculus.Read.cost OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup OAI.NumberTheory.Beal.ProbeCalculus.Read.Interp OAI.NumberTheory.Beal.ProbeCalculus.Read.raise OAI.NumberTheory.Beal.ProbeCalculus.Read.tapSeq OAI.NumberTheory.Beal.ProbeCalculus.Read.UB OAI.NumberTheory.Beal.ProbeCalculus.Samples OAI.NumberTheory.Beal.ProbeCalculus.World OAI.NumberTheory.Beal.ProbeCalculus.World.Assigns OAI.NumberTheory.Beal.ProbeCalculus.World.AtSeq OAI.NumberTheory.Beal.ProbeCalculus.World.Has OAI.NumberTheory.Beal.ProbeCalculus.World.Sees OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq OAI.NumberTheory.Beal.ProbeCalculus.World.Typed in
lemma has_frob (ha : 0 ≤ a)
    {x : W.Val Z.R} (hx : W.Has (Z.win I .id a (fun r => f (q * r))) x) :
    W.Has (Z.win I .id a f) (fun j ω => x j ω ^ q) := by
  have h₁ : ∀ᶠ j in Z.U, (Env.atom I (Z.R j)).Typed I id :=
    Eventually.of_forall fun _ => Env.typed_atom
  have h₂ : ∀ᶠ j in Z.U, (Env.atom I (Z.R j)).Typed I (fun w => id w ^ q) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have hr := Read.le_iff.mp (read_frob Z hf he q hq h₁) W x
  rw [World.sees_read h₁, World.sees_read h₂] at hr
  exact (hr ⟨assign Z (hf.dilate (pow_pos_real q hq)) ha hx, hx⟩).2

lemma has_win_frob
    {x : W.Val Z.R} (hx : W.Has (Z.win I .id a (fun r => f (q * r))) x) :
    W.Has (Z.win I .id a f) (fun j ω => x j ω ^ q) := by
  rw [← World.has_shift (a := up (-a))] at hx ⊢
  rw [win_shift Z (hf.dilate (pow_pos_real q hq))] at hx
  rw [win_shift Z hf]
  exact has_frob Z (hf.shift _) (by simpa [sub_eq_add_neg] using he) q hq (by simp) hx

end

end OAI.NumberTheory.Beal.ScaledModel.Zooming
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_ZoomSaturation
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}
open Saturation

variable {F : Type} [Finite F] [Nonempty F] {s : Set ℝ} {q : ℕ} {t : ℝ}

lemma exists_covers (hs : IsBand s) (hq : (1 : ℝ) < q) (hc : Covers q s) :
    ∃ A > 0, ∀ i : Z.I, Cover q ((fun r => Z.b i * r) ⁻¹' s) (A / Z.b i) := by
  obtain ⟨A, hA, h⟩ := hc.finite_tail hq hs
  refine ⟨A, hA, fun i r hr => ?_⟩
  obtain ⟨_, hn⟩ := h (Z.b i * r)
  obtain ⟨n, _, hn⟩ := hn _ ⟨(div_le_iff₀' (Z.b_pos i)).mp hr, le_rfl⟩
  exact ⟨n, mem_preimage.mpr (by rwa [← mul_div_assoc])⟩

variable [Bose]
variable (hs : IsBand s) (hq : ∃ n : ℕ, 0 < n ∧ q = v.resPrime.val ^ n)
    (hc : Covers q s) (l : Z.I → F → Z.B)
    (hl : ∀ᶠ i in Z.u, Labels (Z.lab i) q (l i))
include hs hq hc hl

theorem read_sat :
    (Read.tap (up t) (fun _ => id) : Read Z.series (fun _ => Env.atom I F)) ≤
      (Z.win I .id 0 (rise 0 t s)).read (fun j x => Z.red j (l j.1 x)) := by
  have hq' : (1 : ℝ) < q := by
    obtain ⟨n, hn, rfl⟩ := hq
    exact_mod_cast one_lt_pow₀ v.resPrime.prop.one_lt hn.ne'
  obtain ⟨A, hA, h⟩ := exists_covers Z hs hq' hc
  let e := fun i => ((Nat.card F : ℝ) - 1) * (A / Z.b i) * max 0 t
  have he : Tendsto e Z.u (𝓝 0) := by
    have h₀ := tendsto_const_nhds.div_atTop Z.tendsto_b (a := A)
    simpa using (h₀.const_mul ((Nat.card F : ℝ) - 1)).mul_const (max 0 t)
  have eq : Asymptotic.pack Z.u (LocalModel.U Z.B) (fun i => Asymptotic.const _ (e i)) = 0 := by
    rw [Asymptotic.pack_const, Asymptotic.mk_eq_const.mpr he, map_zero, map_zero]
  let R := fun i => (Read.tap (up t) (fun _ => id) :
    Read (Z.lab i).series (fun _ => Env.atom I F))
  have hr : Read.pack Z.u R = Read.tap (up t) (fun _ => id) :=
    Read.pack_tap _ _ (fun _ _ => id)
  rw [read_win Z (Eventually.of_forall fun _ => Env.typed_atom), ← hr, Read.le_iff_ub_zero, ← eq]
  apply Read.ub_pack
  filter_upwards [hl] with i hi
  have hh := bound (I := I) (t := t) hi (hq.imp fun _ hn => hn.2)
    (hs.dilate (Z.b_pos i)) (div_pos hA (Z.b_pos i)) (h i)
  exact hh

theorem at_of_win
    {W : World Z.series} {x : W.Val (fun _ => F)}
    (hx : W.Has (Z.win I .id 0 (rise 0 t s))
      (fun j ω => Z.red j (l j.1 (x j ω)))) :
    W.At (up t) x := by
  obtain ⟨hy, hz⟩ := World.assigns_atom.mp (assign Z (hs.window_rise _ _).toRadial le_rfl hx)
  have hi : ∀ᶠ j in Z.U, ∀ w w', Z.red j (l j.1 (x j w)) = Z.red j (l j.1 (x j w')) →
      x j w = x j w' :=
    Z.eventually_iff.mpr (hl.mono fun _ h => h.inj.mono fun _ hi _ _ e => hi e)
  have hw := Read.le_iff.mp (read_sat (I := I) (t := t) Z hs hq hc l hl) W x
  rw [World.sees_tap, World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
    World.assigns_atom] at hw
  exact (hw ⟨⟨hy.of_factors hi, hz.of_factors hi⟩, hx⟩).2

end OAI.NumberTheory.Beal.ScaledModel.Zooming
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Existence
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ScaledModel.Zooming

theorem profiles_q852_oai [Bose] : Profiles where
  laws Z := {
    win_const := win_const Z
    win_mono_ae := win_mono_ae Z
    win_sup := win_sup Z
    win_inf := win_inf Z
    win_raise := win_raise Z
    win_res := win_res Z
    win_shift := win_shift Z
    win_len_sub := win_len_sub Z
    win_cap_μ := win_cap_μ Z
    win_hinge := win_hinge Z
    win_pull_scale := win_pull_scale Z
    win_pull_unary_le := win_pull_unary_le Z
    win_pull_unary := win_pull_unary Z
    win_pull_bilin_le := win_pull_bilin_le Z
    has_view_bilin_mixed hf hg hh hu hv hi hj he β _ _ _ hx hy :=
      has_view_bilin_mixed Z hf hg hh hu hv hi hj he β hx hy
    has_win_frob hf he q hq _ _ hx := has_win_frob Z hf he q hq hx
    at_of_win hs hq hc l hl _ _ _ hx := at_of_win Z hs hq hc l
      (hl.mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩) hx
    interp_view hf hg hh _ he _ _ _ _ _ hx := interp_view Z hf hg hh he hx
  }

end OAI.NumberTheory.Beal
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.profiles_q852_oai := @OAI.NumberTheory.Beal.profiles_q852_oai
