-- Prove2me | solution 1 for OAI.Computability.BorderVNP.ProvedStretch.paidIdentityStretch_charP
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-06T21:37:06.055572+00:00
-- url     : https://prove2.me/submissions/a620e10e-acf1-4dbc-8d91-15897fbd1d20
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.AlgebraMap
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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000
import Theorems.hex_98.hex_76.Thm_OAI_Computability_BorderVNP_ProvedStretch_paidIdentityStretch_prime
section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing
namespace PaidIdentity

open MvPolynomial
open scoped Classical BigOperators

variable {D m : ℕ} {K : Type*} [Field K]

/-- A local table address, comprising a term, a site, and the visible bit words. -/
abbrev Entry (e : PaidIdentity K D m) :=
  Σ a : Fin e.count, Σ v : (e.net a).Site,
    (∀ c : {c : (e.net a).Edge // (e.net a).src c = v ∨ (e.net a).dst c = v},
      Fin ((e.net a).width c.val) → Bool) ×
    (∀ _ : {p : Fin D × Bool // (e.net a).attach p = v}, Fin m → Bool)

/-- Look up the old field entry at a local address. -/
def entry (e : PaidIdentity K D m) (i : e.Entry) : K :=
  e.table i.1 i.2.1 i.2.2.1 i.2.2.2

/-- Substitute indeterminates for all local table entries. -/
private noncomputable def symbols (e : PaidIdentity K D m) (a : Fin e.count) :
    (e.net a).Tables (MvPolynomial e.Entry ℤ) :=
  fun v y x => X ⟨a, v, y, x⟩

private theorem eval_symbols (e : PaidIdentity K D m) {L : Type*} [Field L]
    (y : e.Entry → L) (a : Fin e.count) (x : Ports (fun _ : Fin D × Bool => m)) :
    eval₂Hom (Int.castRingHom L) y ((e.net a).value (e.symbols a) x) =
      (e.net a).value (fun v c p => y ⟨a, v, c, p⟩) x := by
  simp only [Network.value, Network.read, symbols, map_sum, map_prod, eval₂Hom_X']

/-- Any tuple preserving the integral relations of the table entries gives an
exact shortening with the same placements, widths and selector cost. -/
noncomputable def specialize {L : Type*} [Field L] (e : PaidIdentity K D m) (y : e.Entry → L)
    (h : ∀ q : MvPolynomial e.Entry ℤ,
      eval₂Hom (Int.castRingHom K) e.entry q = 0 → eval₂Hom (Int.castRingHom L) y q = 0) :
    PaidIdentity L D m where
  count := e.count
  net := e.net
  table a v c p := y ⟨a, v, c, p⟩
  placed := e.placed
  cap := e.cap
  cost_le := e.cost_le
  strict := e.strict
  identity x := by
    let b : ℤ := if ∀ i : Fin D, x (i, false) = x (i, true) then 1 else 0
    have hbK : (Int.castRingHom K) b = antipodalTensor K D m x := by
      simp [b, antipodalTensor, apply_ite]
    have hbL : (Int.castRingHom L) b = antipodalTensor L D m x := by
      simp [b, antipodalTensor, apply_ite]
    let q := C b - ∑ a, (e.net a).value (e.symbols a) x
    have hq : eval₂Hom (Int.castRingHom K) e.entry q = 0 := by
      rw [show q = _ from rfl, map_sub, eval₂Hom_C, map_sum, hbK]
      simp_rw [e.eval_symbols]
      exact sub_eq_zero.mpr (e.identity x)
    have hr := h q hq
    rw [show q = _ from rfl, map_sub, eval₂Hom_C, map_sum, hbL] at hr
    simp_rw [e.eval_symbols] at hr
    exact sub_eq_zero.mp hr

/-- The ideal of integral polynomial relations satisfied by the table entries. -/
noncomputable def relations (e : PaidIdentity K D m) : Ideal (MvPolynomial e.Entry ℤ) :=
  RingHom.ker (eval₂Hom (Int.castRingHom K) e.entry)

/-- A paid identity over a field of positive characteristic `p` descends to the
algebraic closure of the prime field `ZMod p`, keeping its networks, placements
and cost cap.  The ideal of integral relations satisfied by the table entries is
mapped to `ZMod p`; it stays proper because it is contained in the kernel of the
specialisation to the original field `K`, so the Nullstellensatz over
`AlgebraicClosure (ZMod p)` supplies a point satisfying every integral relation. -/
noncomputable def descendPrime (p : ℕ) [Fact p.Prime] (e : PaidIdentity K D m) [CharP K p] :
    PaidIdentity (AlgebraicClosure (ZMod p)) D m := by
  classical
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  let I : Ideal (MvPolynomial e.Entry ℤ) := e.relations
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let F : MvPolynomial e.Entry ℤ →+* MvPolynomial e.Entry (ZMod p) := MvPolynomial.map f
  let IQ : Ideal (MvPolynomial e.Entry (ZMod p)) := Ideal.map F I
  let ψ : MvPolynomial e.Entry (ZMod p) →+* K := eval₂Hom (algebraMap (ZMod p) K) e.entry
  have hIQ_le : IQ ≤ RingHom.ker ψ := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    change ψ (MvPolynomial.map f q) = 0
    rw [show ψ (MvPolynomial.map f q) =
        eval₂Hom ((algebraMap (ZMod p) K).comp f) e.entry q by
      simp [ψ, eval₂Hom_map_hom]]
    rw [show (algebraMap (ZMod p) K).comp f = Int.castRingHom K from Subsingleton.elim _ _]
    exact hq
  have hIQ_ne_top : IQ ≠ ⊤ := by
    intro htop
    have : (⊤ : Ideal (MvPolynomial e.Entry (ZMod p))) ≤ RingHom.ker ψ := htop ▸ hIQ_le
    have h1 : (1 : MvPolynomial e.Entry (ZMod p)) ∈ RingHom.ker ψ := this Submodule.mem_top
    change ψ 1 = 0 at h1
    simp [ψ] at h1
  have hnonempty : (zeroLocus (AlgebraicClosure (ZMod p)) IQ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have htop : vanishingIdeal (ZMod p) (zeroLocus (AlgebraicClosure (ZMod p)) IQ) = ⊤ := by
      rw [h, vanishingIdeal_empty]
    rw [vanishingIdeal_zeroLocus_eq_radical] at htop
    exact hIQ_ne_top (Ideal.radical_eq_top.mp htop)
  let y : e.Entry → AlgebraicClosure (ZMod p) := Classical.choose hnonempty
  have hy : y ∈ zeroLocus (AlgebraicClosure (ZMod p)) IQ := Classical.choose_spec hnonempty
  refine e.specialize y ?_
  intro q hq
  have hqIQ : MvPolynomial.map f q ∈ IQ := Ideal.mem_map_of_mem F hq
  have hzero : aeval y (MvPolynomial.map f q) = 0 := hy _ hqIQ
  rw [aeval_eq_eval₂Hom] at hzero
  rw [eval₂Hom_map_hom] at hzero
  rw [show (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp f =
    Int.castRingHom (AlgebraicClosure (ZMod p)) from Subsingleton.elim _ _] at hzero
  exact hzero

end PaidIdentity
end Crossing

end BorderVNP
end Computability
end OAI

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R S T σ : Type*} {n : ℕ}

private theorem Ref.subst_inl_comp (r : Ref R σ n) (f : R → S) (g : S → T) :
    (r.subst Sum.inl f).subst Sum.inl g = r.subst Sum.inl (g ∘ f) := by cases r <;> rfl

private theorem Program.subst_inl_comp (p : Program R σ n) (f : R → S) (g : S → T) :
    (p.subst Sum.inl f).subst Sum.inl g = p.subst Sum.inl (g ∘ f) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp only [Program.subst, ih, Ref.subst_inl_comp]

theorem Circuit.mapConstants_comp (c : Circuit R σ n) (f : R → S) (g : S → T) :
    (c.mapConstants f).mapConstants g = c.mapConstants (g ∘ f) := by
  simp only [Circuit.mapConstants, Circuit.subst, Ref.subst_inl_comp, Program.subst_inl_comp]

private theorem Ref.subst_inl_self (r : Ref R σ n) (f : R → R)
    (hf : ∀ x ∈ r.scalarLabels, f x = x) : r.subst Sum.inl f = r := by
  cases r with
  | const x => simp [Ref.subst, hf x (by simp [Ref.scalarLabels])]
  | var | gate => rfl

private theorem Program.subst_inl_self (p : Program R σ n) (f : R → R)
    (hf : ∀ x ∈ p.scalarLabels, f x = x) : p.subst Sum.inl f = p := by
  induction p with
  | nil => rfl
  | snoc p op a b ih =>
    rw [Program.subst, ih (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx])),
      a.subst_inl_self f (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx])),
      b.subst_inl_self f (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx]))]

theorem Circuit.mapConstants_self (c : Circuit R σ n) (f : R → R)
    (hf : ∀ x ∈ c.scalarLabels, f x = x) : c.mapConstants f = c := by
  simp only [Circuit.mapConstants, Circuit.subst,
    c.program.subst_inl_self f (fun x hx ↦ hf x (by simp [Circuit.scalarLabels, hx])),
    c.output.subst_inl_self f (fun x hx ↦ hf x (by simp [Circuit.scalarLabels, hx]))]

end VPVNP

namespace BorderVNP

open MvPolynomial VPVNP

variable {ι K E σ : Type*} [Field K] [Field E] [Algebra K E]

/-- Taking a linear functional of a polynomial value at ground-field coordinates
is the same as applying the functional to each coefficient before evaluation. -/
private theorem eval_coefficientFunctional (f : E →ₗ[K] K) (p : MvPolynomial ι E)
    (y : ι → K) :
    eval y (∑ d ∈ p.support, monomial d (f (p.coeff d))) =
      f (eval (algebraMap K E ∘ y) p) := by
  classical
  rw [eval_eq (algebraMap K E ∘ y) p]
  simp only [map_sum, eval_monomial, Finsupp.prod, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro d _
  let a := ∏ i ∈ d.support, y i ^ d i
  have ha : algebraMap K E a = ∏ i ∈ d.support, (algebraMap K E (y i)) ^ d i := by
    simp [a]
  rw [← ha, mul_comm (p.coeff d), ← Algebra.smul_def, f.map_smul, smul_eq_mul, mul_comm]

/-- A ground-field point in the polynomial-vanishing closure of a set stays
in the closure after scalar extension. -/
theorem map_mem_imageClosure {S : Set (ι → K)} {T : Set (ι → E)} {x : ι → K}
    (hST : ∀ y ∈ S, algebraMap K E ∘ y ∈ T) (hx : x ∈ imageClosure S) :
    algebraMap K E ∘ x ∈ imageClosure T := by
  intro p hp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  rw [← eval_coefficientFunctional]
  apply hx
  intro y hy
  rw [eval_coefficientFunctional, hp _ (hST y hy), map_zero]

theorem borderSize_spec (d : ℕ) (p : MvPolynomial σ K) :
    BorderApprox d (borderSize d p) p := by
  classical
  exact Nat.find_spec (show ∃ s, BorderApprox d s p from ⟨_, borderApprox_circuitSize d p⟩)

theorem borderSize_le_iff {d s : ℕ} {p : MvPolynomial σ K} :
    borderSize d p ≤ s ↔ BorderApprox d s p := by
  classical
  have hex : ∃ t, BorderApprox d t p := ⟨_, borderApprox_circuitSize d p⟩
  constructor
  · intro h
    obtain ⟨m, hm, hb⟩ := (Nat.find_le_iff hex s).mp h
    exact geometricApprox_mono hb hm
  · intro h
    exact (Nat.find_le_iff hex s).mpr ⟨s, le_rfl, h⟩

theorem coeffVector_map {d : ℕ} (f : K →+* E) (p : MvPolynomial σ K) :
    coeffVector d (map f p) = f ∘ coeffVector d p := by
  funext i
  simp [coeffVector, coeff_map]

private theorem specialization {k e a σ : Type*} [Field k] [Field a] {d m : ℕ}
    (g : VPVNP.Circuit (MvPolynomial e k) σ m) (t : MvPolynomial (DegreeMonomial σ d) k)
    (f : MvPolynomial e k →+* a) :
    eval₂ (f.comp C) (coeffVector d (g.mapConstants f).polynomial) t =
      f (eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t) := by
  rw [hom_eval₂, VPVNP.Circuit.map_polynomial]
  congr 1

/-- An equation holding on the degree component of every size-bounded circuit over an
infinite base field holds over an arbitrary extension field, at the same gate count. -/
theorem circuitImage_equation_baseChange [Infinite K] {d s : ℕ}
    (t : MvPolynomial (DegreeMonomial σ d) K)
    (ht : ∀ x ∈ circuitImage K σ d s, eval x t = 0) :
    ∀ x ∈ circuitImage E σ d s, eval x (map (algebraMap K E) t) = 0 := by
  rintro _ ⟨m, hm, c, rfl⟩
  let g := c.mapConstants (X : E → MvPolynomial E K)
  let u := eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t
  have hu : u = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, ← specialization g t (eval a)]
    have ha : (eval a).comp C = RingHom.id K := by ext x; simp
    simpa only [ha, eval₂_id] using ht _ ⟨m, hm, g.mapConstants (eval a), rfl⟩
  let f := (aeval (id : E → E) : MvPolynomial E K →ₐ[K] E).toRingHom
  have hc : g.mapConstants f = c := by
    rw [VPVNP.Circuit.mapConstants_comp]
    apply VPVNP.Circuit.mapConstants_self
    intro x _
    simp [f]
  have hf : f.comp C = algebraMap K E := by ext a; simp [f]
  rw [eval_map, ← hf, ← hc, specialization]
  change f u = 0
  rw [hu, map_zero]

/-- Degree-component border membership over an infinite field descends from the extended
circuit image. This direction extends the equations by specializing generic scalar inputs. -/
theorem geometricApprox_of_baseChange [Infinite K] {d s : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s (map (algebraMap K E) p)) : geometricApprox d s p := by
  intro t ht
  have he := h (map (algebraMap K E) t) (circuitImage_equation_baseChange t ht)
  rw [coeffVector_map, ← map_eval] at he
  exact (algebraMap K E).injective (he.trans (map_zero _).symm)

/-- Ground points have the same degree-component image-closure membership over any extension
of an infinite field. Both the equations and the circuit scalar labels may be extended. -/
theorem geometricApprox_map_iff [Infinite K] (d s : ℕ) (p : MvPolynomial σ K) :
    geometricApprox d s (map (algebraMap K E) p) ↔ geometricApprox d s p := by
  refine ⟨geometricApprox_of_baseChange, fun h => ?_⟩
  unfold geometricApprox
  rw [coeffVector_map]
  apply map_mem_imageClosure _ h
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants (algebraMap K E), by rw [c.map_polynomial, coeffVector_map]⟩

/-- For any base field, comparing geometric approximations passes to an embedding of its
algebraic closure into an algebraic closure of the extension. -/
theorem borderApprox_map_iff (d s : ℕ) (p : MvPolynomial σ K) :
    BorderApprox d s (map (algebraMap K E) p) ↔ BorderApprox d s p := by
  let : Algebra K (AlgebraicClosure E) :=
    ((algebraMap E (AlgebraicClosure E)).comp (algebraMap K E)).toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure E) := i.toRingHom.toAlgebra
  have hcomp : (algebraMap (AlgebraicClosure K) (AlgebraicClosure E)).comp
      (algebraMap K (AlgebraicClosure K)) =
      (algebraMap E (AlgebraicClosure E)).comp (algebraMap K E) := by
    ext x
    exact i.commutes x
  simpa only [BorderApprox, map_map, hcomp] using
    (geometricApprox_map_iff (E := AlgebraicClosure E) d s (map (algebraMap K (AlgebraicClosure K)) p))

/-- The geometric border size of a polynomial is invariant under extension of the scalar
field. -/
theorem borderSize_map (d : ℕ) (p : MvPolynomial σ K) :
    borderSize d (map (algebraMap K E) p) = borderSize d p := by
  apply Nat.le_antisymm
  · exact borderSize_le_iff.mpr ((borderApprox_map_iff _ _ _).mpr (borderSize_spec _ _))
  · exact borderSize_le_iff.mpr ((borderApprox_map_iff _ _ _).mp (borderSize_spec _ _))

/-- The geometric border size of an integer polynomial depends on the characteristic
alone. In positive characteristic it is the value over the prime field, and in characteristic
zero it is the value over the rationals. -/
theorem borderSize_intCast_eq {K F σ : Type*} [Field K] [Field F] (q d : ℕ)
    [CharP K q] [CharP F q] (p : MvPolynomial σ ℤ) :
    borderSize d (map (Int.castRingHom K) p) = borderSize d (map (Int.castRingHom F) p) := by
  have through (k : Type) [Field k] [Algebra k K] [Algebra k F] :
      borderSize d (map (Int.castRingHom K) p) = borderSize d (map (Int.castRingHom F) p) := by
    have hK : (algebraMap k K).comp (Int.castRingHom k) = Int.castRingHom K := Subsingleton.elim ..
    have hF : (algebraMap k F).comp (Int.castRingHom k) = Int.castRingHom F := Subsingleton.elim ..
    simpa only [map_map, hK, hF] using (borderSize_map (E := K) d (map (Int.castRingHom k) p)).trans
      (borderSize_map (E := F) d (map (Int.castRingHom k) p)).symm
  rcases CharP.char_is_prime_or_zero K q with hp | rfl
  · let : Fact q.Prime := ⟨hp⟩
    let := ZMod.algebra K q
    let := ZMod.algebra F q
    exact through (ZMod q)
  · let := CharP.charP_to_charZero K
    let := CharP.charP_to_charZero F
    exact through ℚ

end BorderVNP
end Computability
end OAI

open OAI.Computability.BorderVNP OAI.Computability.BorderVNP.Crossing
  OAI.Computability.BorderVNP.ProvedStretch Filter MvPolynomial

theorem solution (K : Type) [Field K] (q : ℕ) [CharP K q] (hq : q ≠ 0) :
    ∀ D ≥ 2, ∀ m > 0, Nonempty (PaidIdentity K D m) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
        borderSize n (map (Int.castRingHom K) (Pstar n)) := by
  intro D hD m hm hpaid
  rcases CharP.char_is_prime_or_zero K q with hp | hq0
  · haveI : Fact q.Prime := ⟨hp⟩
    obtain ⟨G⟩ := hpaid
    let G' : PaidIdentity (AlgebraicClosure (ZMod q)) D m := G.descendPrime q
    obtain ⟨ε, hε, hbound⟩ := paidIdentityStretch_prime q D hD m hm ⟨G'⟩
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hbound] with n hn
    rw [borderSize_intCast_eq (K := K) (F := AlgebraicClosure (ZMod q)) q n (Pstar n)]
    exact hn
  · exact absurd hq0 hq
