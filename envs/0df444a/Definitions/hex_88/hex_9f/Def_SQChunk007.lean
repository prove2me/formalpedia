-- Prove2me | Definitions.hex_88.hex_9f.Def_SQChunk007
-- name    : SQChunk007
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:07:09.159409+00:00
-- url     : https://prove2.me/theorems/889f1da3-b94a-53cc-8055-df3b7fd8b882
-- title:
--   Square exponentiation chunk 07
-- statement:
--   Chunk 07 of the modular Lean proof of the square-exponentiation spectral problem, in topo order after SQChunk006.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_07.metadata.json.

import Definitions.hex_f8.hex_fa.Def_SQChunk004
import Definitions.hex_ad.hex_5b.Def_SQChunk005
import Definitions.hex_a1.hex_57.Def_SQChunk006
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nullstellensatz

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Geometry.Cuts -/
universe u

/-!
# Localizing a normalized affine parameter line

A point of a larger subring selects the prime on the normalization.
If the inverse of an element of the larger ring belongs to the
localization, clearing its denominator and evaluating at the point
shows that its numerator is also invertible there.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  (B D : Subalgebra K E) [IsFractionRing B E] [IsDedekindDomain B]

theorem local_branch (fg : B.FG) (h : B ≤ D) (δ : D →ₐ[K] K)
    (t : B) (hne : t ≠ 0) (hz : δ (Subalgebra.inclusion h t) = 0) :
    ∃ b : Branch K E (t : E), ∃ l : D ≤ b.ring, ∀ x : D, b.res ⟨x.val, l x.property⟩ = δ x := by
  let f := Subalgebra.inclusion h
  let ψ := δ.comp f
  let P := RingHom.ker ψ
  have : P.IsPrime := RingHom.ker_isPrime _
  have hP : P ≠ ⊥ := by
    intro hh
    have ht : t ∈ P := hz
    rw [hh] at ht
    exact hne ht
  let A := Localization.subalgebra.ofField E P.primeCompl P.primeCompl_le_nonZeroDivisors
  let O := A.restrictScalars K
  have : IsFractionRing O E := inferInstanceAs (IsFractionRing A E)
  have : IsDiscreteValuationRing O := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP A
  have lift : B ≤ O := fun x hx => A.algebraMap_mem (⟨x, hx⟩ : B)
  let g := Subalgebra.inclusion lift
  have units : ∀ x : P.primeCompl, IsUnit (ψ x.val) := fun x => isUnit_iff_ne_zero.mpr x.property
  let φ : O →ₐ[K] K := (IsLocalization.liftAlgHom units : A →ₐ[K] K)
  have restrict (x : B) : φ (g x) = ψ x := IsLocalization.lift_eq (S := A) units x
  have ne (b : B) (hb : ψ b ≠ 0) : (b : E) ≠ 0 := by
    intro he
    exact hb (by rw [show b = 0 from Subtype.ext he, map_zero])
  have inv (b : B) (hb : ψ b ≠ 0) : (b : E)⁻¹ ∈ O :=
    ⟨1, b, hb, by simp⟩
  have fraction (x : E) (hx : x ∈ O) : ∃ a b : B, ψ b ≠ 0 ∧ x = (a : E) / (b : E) := by
    obtain ⟨a, b, hb, he⟩ := hx
    exact ⟨a, b, hb, he.trans (div_eq_mul_inv ..).symm⟩
  have gen : ∃ S : Subalgebra K E, S.FG ∧ S ≤ O ∧
      ∀ x : O, ∃ a b : S, (b : E)⁻¹ ∈ O ∧ (x : E) = (a : E) / (b : E) := by
    refine ⟨B, fg, lift, fun x => ?_⟩
    obtain ⟨a, b, hb, he⟩ := fraction x.val x.property
    exact ⟨a, b, inv b hb, he⟩
  have le : D ≤ O := by
    intro x hx
    by_cases he : x = 0
    · rw [he]; exact O.zero_mem
    rcases mem_or_inv O x with hin | hin
    · exact hin
    obtain ⟨a, b, hb, hfrac⟩ := fraction _ hin
    have heq : x * (a : E) = b := by
      rw [← (eq_div_iff (ne b hb)).mp hfrac, ← mul_assoc, mul_inv_cancel₀ he, one_mul]
    have eq : (⟨x, hx⟩ : D) * f a = f b := Subtype.ext heq
    have hg : ψ a ≠ 0 := by
      intro hn
      apply hb
      change δ (f b) = 0
      rw [← eq, map_mul, show δ (f a) = 0 from hn, mul_zero]
    rw [(eq_div_iff (ne a hg)).mpr heq, div_eq_mul_inv]
    exact O.mul_mem (lift b.property) (inv a hg)
  have he (x : D) : φ ⟨x.val, le x.property⟩ = δ x := by
    obtain ⟨a, b, hb, hx⟩ := fraction _ (le x.property)
    have eq := (eq_div_iff (ne b hb)).mp hx
    have hx₁ : (⟨x.val, le x.property⟩ : O) * g b = g a := Subtype.ext eq
    have hx₂ : x * f b = f a := Subtype.ext eq
    apply mul_right_cancel₀ hb
    calc
      _ = ψ a := by rw [← restrict, ← map_mul, hx₁, restrict]
      _ = _ := by change δ (f a) = δ x * δ (f b); rw [← map_mul, hx₂]
  have ht : g t ≠ 0 := fun he => hne (Subtype.ext (congrArg (fun x : O => x.val) he))
  exact ⟨discreteBranch O φ (g t) ht ((restrict t).trans hz) gen, le, he⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section
/-! # Extending rational points to the integral closure -/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

private theorem extend_integral {K R S : Type*} [Field K] [IsAlgClosed K]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] [FaithfulSMul R S] [Algebra.IsIntegral R S]
    (δ : R →ₐ[K] K) : ∃ φ : S →ₐ[K] K, ∀ x, φ (algebraMap R S x) = δ x := by
  have : (RingHom.ker δ).IsMaximal := RingHom.ker_isMaximal_of_surjective δ
    (fun a => ⟨algebraMap K R a, δ.commutes a⟩)
  obtain ⟨I, hI, ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) (RingHom.ker δ)
  let q := Ideal.Quotient.mkₐ K I
  have h (x : R) : algebraMap K (S ⧸ I) (δ x) = q (algebraMap R S x) := by
    rw [← q.commutes, IsScalarTower.algebraMap_apply K R S]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    change _ ∈ Ideal.under R I
    rw [← (Ideal.liesOver_iff _ _).mp ho]
    simp
  have : Algebra.IsIntegral K (S ⧸ I) := ⟨by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact IsIntegral.map_of_comp_eq δ.toRingHom q.toRingHom (RingHom.ext h)
      (Algebra.IsIntegral.isIntegral x)⟩
  let f : (S ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  exact ⟨f.comp q, fun x => by rw [AlgHom.comp_apply, ← h, f.commutes]; rfl⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- Every rational point of the subalgebra extends over its integral closure. -/
theorem extend_point {K E : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed K]
    (R : Subalgebra K E) (δ : R →ₐ[K] K) :
    ∃ φ : ((integralClosure R E).restrictScalars K) →ₐ[K] K,
      ∀ (x : R) (hx : (x : E) ∈ integralClosure R E), φ ⟨x.val, hx⟩ = δ x := by
  obtain ⟨φ, hφ⟩ := extend_integral (S := integralClosure R E) δ
  exact ⟨φ, fun x _ => hφ x⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section
/-! # A branch of the deformation curve at the prescribed point -/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

/-- Normalize over the parameter, then choose the prime below a point
on the integral closure of the affine algebra. This works even when
the original point is singular. -/
theorem exists_branch {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero K] [IsAlgClosed K]
    (R : Subalgebra K E) [IsFractionRing R E] (fg : R.FG) (δ : R →ₐ[K] K)
    (t : R) (ht : t ≠ 0) (hδ : δ t = 0)
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin K {(t : E)}) E) :
    ∃ b : Branch K E (t : E), ∃ h : R ≤ b.ring, ∀ a : R, b.res ⟨a.val, h a.property⟩ = δ a := by
  let D := (integralClosure R E).restrictScalars K
  have hR : R ≤ D := fun x hx => isIntegral_algebraMap (R := R) (A := E) (x := ⟨x, hx⟩)
  obtain ⟨B, hB, inc, mem, frac, ded⟩ := curve R fg t alg
  obtain ⟨φ, hφ⟩ := extend_point R δ
  let x : B := ⟨t.val, mem⟩
  have hx : x ≠ 0 := fun hn => ht (Subtype.ext (congrArg (fun x : B => x.val) hn))
  have hz : φ (Subalgebra.inclusion inc x) = 0 := (hφ t _).trans hδ
  obtain ⟨b, hb, h⟩ := local_branch B D hB inc φ x hx hz
  exact ⟨b, hR.trans hb, fun a => (h ⟨a.val, hR a.property⟩).trans (hφ a _)⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-! # Isolation at a rational point of affine space -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial

variable {K : Type*} {σ : Type} [Field K]

abbrev maxPoint (x : σ → K) : Ideal (MvPolynomial σ K) := RingHom.ker (eval x)

def Isolated (x : σ → K) (I : Ideal (MvPolynomial σ K)) : Prop := maxPoint x ∈ I.minimalPrimes

def comb [CharZero K] {B : Type} [Fintype B] (y : B → MvPolynomial σ K) (a : B → ℚ) :=
  ∑ i, C (a i : K) * y i

def offset {Z W : Type} (β : Z → K) (i : Z) : MvPolynomial (Z ⊕ W) K := X (.inl i) - C (β i)

def diagonalIdeal {J Z : Type} {W : J → Type} (I : ∀ j, Ideal (MvPolynomial (Z ⊕ W j) K)) :
    Ideal (MvPolynomial (Z ⊕ (Σ j, W j)) K) :=
  ⨆ j, (I j).map (rename (Sum.map id (Sigma.mk j)))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-! # Rational cuts avoiding finitely many minimal primes -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {B σ : Type} [Fintype B]
    (y : B → MvPolynomial σ K)

theorem comb_mem (a : B → ℚ) : comb y a ∈ Ideal.span (Set.range y) := by
  exact Submodule.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

private def bad (P : Ideal (MvPolynomial σ K)) : Submodule ℚ (B → ℚ) where
  carrier := {a | comb y a ∈ P}
  zero_mem' := by simp [comb]
  add_mem' := by
    intro a b ha hb
    change comb y (a + b) ∈ P
    simpa only [comb, Pi.add_apply, Rat.cast_add, map_add, add_mul, Finset.sum_add_distrib] using P.add_mem ha hb
  smul_mem' := by
    intro c a ha
    change comb y (c • a) ∈ P
    simpa only [comb, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, map_mul, mul_assoc, Finset.mul_sum]
      using P.mul_mem_left (C (c : K)) ha

private theorem coeff_one (i : B) : comb y (fun j => if j = i then 1 else 0) = y i := by
  unfold comb
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem avoid [Finite σ] {I m : Ideal (MvPolynomial σ K)}
    (h : m ∈ (I ⊔ Ideal.span (Set.range y)).minimalPrimes) :
    ∃ a, ∀ P ∈ I.minimalPrimes, P < m → comb y a ∉ P := by
  let t := {P | P ∈ I.minimalPrimes ∧ P < m}
  have : Finite ↥t := (I.finite_minimalPrimes_of_isNoetherianRing.subset (fun _ h => h.1)).to_subtype
  have hb (P : t) : bad y P.val ≠ ⊤ := by
    intro e
    have hs : Ideal.span (Set.range y) ≤ P.val := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [← coeff_one y i]
      change (fun j => if j = i then 1 else 0) ∈ bad y P.val
      rw [e]; exact Submodule.mem_top
    exact P.2.2.not_ge (h.2 ⟨P.2.1.1.1, sup_le P.2.1.1.2 hs⟩ P.2.2.le)
  have : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun P : t => bad y P.val) hb
  exact ⟨a, fun P hp hm => ha ⟨P, hp, hm⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-!
# Isolating a point by rational combinations of given equations

One cut removes all positive-dimensional components through the
chosen point. The length of every chain remaining below it drops
by at least one. Applied to the zero ideal this gives a square
system of equations.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {σ B : Type} [Fintype σ] [Fintype B]
    (x : σ → K) (y : B → MvPolynomial σ K)
local notation "m" => maxPoint x
local notation "Y" => Ideal.span (Set.range y)

private theorem span_cons {A R : Type*} [CommRing R] {d : ℕ} (f : A → R) (a : A) (b : Fin d → A) :
    Ideal.span (Set.range (f ∘ Fin.cons a b)) = Ideal.span {f a} ⊔ Ideal.span (Set.range (f ∘ b)) := by
  rw [Set.range_comp, Set.range_comp, Fin.range_cons, Set.image_insert_eq, Ideal.span_insert]

theorem cut {I : Ideal (MvPolynomial σ K)} (h : Isolated x (I ⊔ Y)) {d : ℕ}
    (hd : ∀ p, I ≤ p → ¬Chain p m (d + 1)) :
    ∃ A : Fin d → B → ℚ, Isolated x (I ⊔ Ideal.span (Set.range (fun t => comb y (A t)))) := by
  induction d generalizing I with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [Set.range_eq_empty, Ideal.span_empty, sup_bot_eq]
    refine ⟨⟨h.1.1, le_sup_left.trans h.1.2⟩, ?_⟩
    intro p hp hm
    by_contra hn
    exact hd p hp.2 (.cons hp.1 (lt_of_le_not_ge hm hn) (.nil h.1.1 le_rfl))
  | succ d ih =>
    obtain ⟨a, ha⟩ := avoid y h
    let J := I ⊔ Ideal.span {comb y a}
    have he : J ⊔ Y = I ⊔ Y := by
      rw [show J = _ from rfl, sup_assoc, sup_eq_right.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr (comb_mem y a))]
    have short (p : Ideal (MvPolynomial σ K)) (hp : J ≤ p) (hc : Chain p m (d + 1)) : False := by
      have := hc.prime
      obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hp : I ≤ p)
      have hlt : q < p := lt_of_le_of_ne hle fun eq =>
        ha q hq (hle.trans_lt hc.lt) (by
          rw [eq]
          exact (le_sup_right.trans hp : Ideal.span {comb y a} ≤ p) (Ideal.subset_span rfl))
      exact hd q hq.1.2 (.cons hq.1.1 hlt hc)
    obtain ⟨A, hA⟩ := ih (he.symm ▸ h) short
    refine ⟨Fin.cons a A, ?_⟩
    change Isolated x (I ⊔ Ideal.span (Set.range (comb y ∘ Fin.cons a A)))
    rw [span_cons, ← sup_assoc]
    exact hA

omit [CharZero K] in
theorem point_height_le : (m).height ≤ Fintype.card σ := by
  have : (m).IsPrime := RingHom.ker_isPrime _
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := m)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card] at h
  exact_mod_cast h

theorem square_system (h : Isolated x Y) :
    ∃ A : σ → B → ℚ, Isolated x (Ideal.span (Set.range (fun j => comb y (A j)))) := by
  have short (p : Ideal (MvPolynomial σ K)) (_ : ⊥ ≤ p) (hc : Chain p m (Fintype.card σ + 1)) : False := by
    have ht := hc.length_le.trans (point_height_le x)
    exact Nat.not_succ_le_self _ (ENat.natCast_le_natCast.mp ht)
  obtain ⟨A, hA⟩ := cut x y (I := ⊥) (by rwa [bot_sup_eq]) short
  let e := Fintype.equivFin σ
  refine ⟨A ∘ e, ?_⟩
  rw [bot_sup_eq] at hA
  change Isolated x (Ideal.span (Set.range ((fun j => comb y (A j)) ∘ e)))
  rwa [Set.range_comp, e.surjective.range_eq, Set.image_univ]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-! # Transferring isolation to extended coefficients and to separate coordinates -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial

variable {K : Type*} {σ : Type} [Field K]

/-- Every ideal fixing all coordinates contains the evaluation kernel. -/
theorem point_le (x : σ → K) (P : Ideal (MvPolynomial σ K))
    (h : ∀ i, X i - C (x i) ∈ P) : maxPoint x ≤ P := by
  let q := Ideal.Quotient.mk P
  have e : q = (q.comp C).comp (eval x) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp only [RingHom.comp_apply, eval_X]
      exact Ideal.Quotient.eq.mpr (h i)
  intro p hp
  change eval x p = 0 at hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [e, RingHom.comp_apply, hp, map_zero]

/-- An isolated rational point remains isolated under a field extension. -/
theorem Isolated.map {L : Type*} [Field L] {x : σ → K} {I : Ideal (MvPolynomial σ K)}
    (h : Isolated x I) (f : K →+* L) : Isolated (f ∘ x) (I.map (MvPolynomial.map f)) := by
  refine ⟨⟨RingHom.ker_isPrime _, Ideal.map_le_iff_le_comap.mpr ?_⟩, ?_⟩
  · intro p hp
    change eval (f ∘ x) (MvPolynomial.map f p) = 0
    have hx : eval x p = 0 := h.1.2 hp
    rw [← map_eval, hx, map_zero]
  · intro P hP hle
    have : P.IsPrime := hP.1
    have hp : maxPoint x ≤ P.comap (MvPolynomial.map f) := by
      apply h.2 ⟨Ideal.comap_isPrime _ _, Ideal.map_le_iff_le_comap.mp hP.2⟩
      intro p hm
      have hz : eval (f ∘ x) (MvPolynomial.map f p) = 0 := hle hm
      change eval x p = 0
      apply f.injective
      rw [map_eval, hz, map_zero]
    apply point_le
    intro i
    have hm : X i - C (x i) ∈ maxPoint x := by simp [maxPoint]
    have hz : MvPolynomial.map f (X i - C (x i)) ∈ P := hp hm
    simpa using hz

variable {J Z : Type} {W : J → Type}

/-- Equality of a repeated coordinate with its value in the reference block. -/
def difference (j₀ : J) (p : {j // j ≠ j₀} × Z) : MvPolynomial (Σ j, Z ⊕ W j) K :=
  X ⟨p.1.1, Sum.inl p.2⟩ - X ⟨j₀, Sum.inl p.2⟩

/-- Replace a shared block of coordinates by separate copies, imposing equality to one copy. -/
theorem Isolated.separate {β : Z → K} {w : ∀ j, W j → K}
    {I : ∀ j, Ideal (MvPolynomial (Z ⊕ W j) K)}
    (h : Isolated (Sum.elim β (fun x => w x.1 x.2)) (diagonalIdeal I)) (j₀ : J) :
    Isolated (fun x : (Σ j, Z ⊕ W j) => Sum.elim β (w x.1) x.2)
      ((⨆ j, (I j).map (rename (@Sigma.mk J (fun k => Z ⊕ W k) j))) ⊔
        Ideal.span (Set.range (difference j₀))) := by
  let x : Z ⊕ (Σ j, W j) → K := Sum.elim β (fun a => w a.1 a.2)
  let y : (Σ j, Z ⊕ W j) → K := fun a => Sum.elim β (w a.1) a.2
  let s : Z ⊕ (Σ j, W j) → (Σ j, Z ⊕ W j) :=
    Sum.elim (fun z => ⟨j₀, .inl z⟩) (fun a => ⟨a.1, .inr a.2⟩)
  have he : y ∘ s = x := by funext a; cases a <;> rfl
  refine ⟨⟨RingHom.ker_isPrime _, sup_le (iSup_le fun j => ?_) (Ideal.span_le.mpr ?_)⟩, ?_⟩
  · apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    have hblock : (I j).map (rename (Sum.map id (Sigma.mk j))) ≤ diagonalIdeal I :=
      le_iSup (fun k => (I k).map (rename (Sum.map id (Sigma.mk k)))) j
    have hz : eval x (rename (Sum.map id (Sigma.mk j)) p) = 0 :=
      h.1.2 (hblock (Ideal.mem_map_of_mem _ hp))
    have hem : y ∘ Sigma.mk j = x ∘ Sum.map id (Sigma.mk j) := by
      funext a; cases a <;> rfl
    change eval y (rename (Sigma.mk j) p) = 0
    rwa [eval_rename, hem, ← eval_rename]
  · rintro _ ⟨a, rfl⟩
    change eval y (difference j₀ a) = 0
    simp [difference, y]
  · intro P hP hle
    have : P.IsPrime := hP.1
    have hd (j : J) (z : Z) :
        X ⟨j, Sum.inl z⟩ - X ⟨j₀, Sum.inl z⟩ ∈ P := by
      by_cases hj : j = j₀
      · subst j; simp
      · exact (le_sup_right.trans hP.2) (Ideal.subset_span ⟨(⟨j, hj⟩, z), rfl⟩)
    have hs : diagonalIdeal I ≤ P.comap (rename s) := by
      refine iSup_le fun j => Ideal.map_le_iff_le_comap.mpr ?_
      intro p hp
      let q := Ideal.Quotient.mk P
      have heq : (q.comp (rename s).toRingHom).comp
          (rename (Sum.map id (Sigma.mk j))).toRingHom =
          q.comp (rename (Sigma.mk j)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · rintro (z | v)
          · simpa [s] using (Ideal.Quotient.eq.mpr (hd j z)).symm
          · simp [s]
      have hj : (I j).map (rename (@Sigma.mk J (fun k => Z ⊕ W k) j)) ≤ P :=
        (iSup_le_iff.mp (le_sup_left.trans hP.2)) j
      change rename s (rename (Sum.map id (Sigma.mk j)) p) ∈ P
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact (RingHom.congr_fun heq p).trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (hj (Ideal.mem_map_of_mem _ hp)))
    have hm : maxPoint x ≤ P.comap (rename s) := by
      apply h.2 ⟨Ideal.comap_isPrime _ _, hs⟩
      intro p hp
      have hz : eval y (rename s p) = 0 := hle hp
      rwa [eval_rename, he] at hz
    have hh (i : Z ⊕ (Σ j, W j)) : X (s i) - C (x i) ∈ P := by
      have hz : rename s (X i - C (x i)) ∈ P := hm (by simp [maxPoint])
      simpa using hz
    apply point_le
    rintro ⟨j, z | v⟩
    · simpa [s, x] using P.add_mem (hd j z) (hh (.inl z))
    · exact hh (.inr ⟨j, v⟩)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-! # Height of a rational point by successively evaluating its coordinates -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial Finset
open scoped Classical

variable {K : Type*} [Field K] {σ : Type} (x : σ → K)

private def fixAt (s : Finset σ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun j => if j ∈ s then C (x j) else X j)

private theorem fix_insert (s : Finset σ) (i : σ) (hi : i ∉ s) :
    RingHom.ker (fixAt x s) < RingHom.ker (fixAt x (insert i s)) := by
  let a := fixAt x s
  let b := fixAt x (insert i s)
  have he : b.comp a = b := by
    apply algHom_ext
    intro j
    by_cases h : j ∈ s <;> simp [a, b, fixAt, h]
  refine lt_of_le_of_ne ?_ ?_
  · intro z hz
    change a z = 0 at hz
    change b z = 0
    rw [← he, AlgHom.comp_apply, hz, map_zero]
  · intro h
    have hz : X i - C (x i) ∈ RingHom.ker b := by simp [b, fixAt]
    rw [show RingHom.ker b = RingHom.ker a from h.symm] at hz
    have ha : X i - C (x i) = (0 : MvPolynomial σ K) := by simpa [a, fixAt, hi] using hz
    have := congrArg (eval (fun _ => x i + 1)) ha
    simp at this

theorem height_maxPoint [Fintype σ] : (Fintype.card σ : ℕ∞) ≤ (maxPoint x).height := by
  have bound (s : Finset σ) : (s.card : ℕ∞) ≤ (RingHom.ker (fixAt x s)).height := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have lt := fix_insert x s i hi
      let _ := RingHom.ker_isPrime (fixAt x s)
      let _ := RingHom.ker_isPrime (fixAt x (insert i s))
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact (add_le_add_left ih _).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)
  have eq : (aeval x).comp (fixAt x univ) = aeval x := by
    apply algHom_ext
    intro i
    simp [fixAt]
  refine (bound univ).trans (Ideal.height_mono ?_)
  intro z hz
  change fixAt x univ z = 0 at hz
  change aeval x z = 0
  rw [← eq, AlgHom.comp_apply, hz, map_zero]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-!
# Perturbing a square system at an isolated point

Add one variable and subtract a multiple of it from each equation.
No minimal prime through the given point can contain the new variable.
Otherwise isolation in the original fiber forces that prime to equal
the maximal ideal, whose height exceeds the number of equations.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical
variable {K : Type*} [Field K] {σ : Type} (G : σ → MvPolynomial σ K) (c : σ → K)

def perturb (i : σ) : MvPolynomial (Option σ) K :=
  rename some (G i) - X none * C (c i)

def fixedZero (x : σ → K) (i : Option σ) := i.elim 0 x

theorem perturb_prime [Fintype σ] {x : σ → K} (hx : Isolated x (Ideal.span (Set.range G))) :
    ∃ P : Ideal (MvPolynomial (Option σ) K), P.IsPrime ∧ P ≤ maxPoint (fixedZero x) ∧
      (∀ i, perturb G c i ∈ P) ∧ X none ∉ P := by
  let z := fixedZero x
  let M := maxPoint z
  let I := Ideal.span (Set.range (perturb G c))
  have h : I ≤ M := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hg : eval x (G i) = 0 := hx.1.2 (Ideal.subset_span ⟨i, rfl⟩)
    change eval z (perturb G c i) = 0
    simp [perturb, eval_rename, z, fixedZero, Function.comp_def, hg]
  have : M.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hP, hm⟩ := Ideal.exists_minimalPrimes_le h
  have : P.IsPrime := hP.1.1
  have hs i : perturb G c i ∈ P := hP.1.2 (Ideal.subset_span ⟨i, rfl⟩)
  refine ⟨P, hP.1.1, hm, hs, fun ht => ?_⟩
  let Q := P.comap (rename some)
  have he : Ideal.span (Set.range G) ≤ Q := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change rename some (G i) ∈ P
    simpa [perturb] using P.add_mem (hs i) (P.mul_mem_right (C (c i)) ht)
  have hle : Q ≤ maxPoint x := by
    intro q hq
    have hh : eval z (rename some q) = 0 := hm hq
    rw [eval_rename] at hh
    exact hh
  have inv := hx.2 ⟨Ideal.comap_isPrime _ _, he⟩ hle
  have eq : M ≤ P := by
    apply point_le
    rintro (_|i)
    · simpa [z, fixedZero] using ht
    · have hp : rename some (X i - C (x i)) ∈ P := inv (by simp [maxPoint])
      simpa [z, fixedZero] using hp
  have lower := (height_maxPoint z).trans (Ideal.height_mono eq)
  have upper := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range _) hP
  have small : (Set.range (perturb G c)).ncard ≤ Fintype.card σ := by
    simpa using Set.ncard_image_le (f := perturb G c) (s := Set.univ)
  have le : Fintype.card (Option σ) ≤ Fintype.card σ := by
    exact_mod_cast (lower.trans upper).trans (show (_ : ℕ∞) ≤ Fintype.card σ by exact_mod_cast small)
  rw [Fintype.card_option] at le
  omega

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-! # The function field of a component of the perturbed system -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical
variable {K E : Type u} [Field K] [Field E] [Algebra K E] {σ : Type}

theorem transcendental_of_residue (R : Subalgebra K E) (f : R →ₐ[K] K)
    (t : R) (hn : t ≠ 0) (hz : f t = 0) : Transcendental K (t : E) := by
  intro h
  let p := minpoly K (t : E)
  have ht : Polynomial.aeval t p = 0 := by
    apply Subtype.ext
    change R.val (Polynomial.aeval t p) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact minpoly.aeval _ _
  have hp := congrArg f ht
  rw [← Polynomial.aeval_algHom_apply, hz, map_zero] at hp
  have he : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa using hp
  exact minpoly.coeff_zero_ne_zero h.isIntegral (fun h => hn (Subtype.ext h)) he

structure Deformation (G : σ → MvPolynomial σ K) (c x : σ → K) where
  E : Type u
  [field : Field E]
  [alg : Algebra K E]
  ring : Subalgebra K E
  [fraction : IsFractionRing ring E]
  fg : ring.FG
  res : ring →ₐ[K] K
  t : ring
  nonzero : t ≠ 0
  zero : res t = 0
  y : σ → ring
  point : ∀ i, res (y i) = x i
  ray : ∀ i, aeval (fun j => (y j : E)) (G i) = (t : E) * algebraMap K E (c i)
  generates : IntermediateField.adjoin K (insert (t : E) (Set.range (fun i => (y i : E)))) = ⊤

attribute [instance] Deformation.field Deformation.alg Deformation.fraction

private theorem generates {ι : Type} (f : MvPolynomial ι K →ₐ[K] E) [IsFractionRing f.range E] :
    IntermediateField.adjoin K (Set.range (f ∘ X)) = ⊤ := by
  have h : f.range ≤ (IntermediateField.adjoin K (Set.range (f ∘ X))).toSubalgebra := by
    have := IntermediateField.algebra_adjoin_le_adjoin K (Set.range (f ∘ X))
    rwa [Algebra.adjoin_range_eq_range_aeval, ← aeval_unique f] at this
  apply top_unique
  intro z _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective f.range z
  exact IntermediateField.div_mem _ (h a.property) (h b.property)

private theorem generated {ι : Type} [Finite ι] (f : MvPolynomial ι K →ₐ[K] E) : f.range.FG := by
  let s := Set.range (f ∘ X)
  have hs : s.Finite := Set.finite_range _
  refine ⟨hs.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, show s = Set.range (f ∘ X) from rfl,
    Algebra.adjoin_range_eq_range_aeval, ← aeval_unique f]

theorem exists_deformation [Fintype σ] (G : σ → MvPolynomial σ K) (c x : σ → K)
    (h : Isolated x (Ideal.span (Set.range G))) : Nonempty (Deformation G c x) := by
  classical
  obtain ⟨P, hP, hm, hs, ht⟩ := perturb_prime G c h
  have : P.IsPrime := hP
  let A := MvPolynomial (Option σ) K ⧸ P
  let E := FractionRing A
  let f := (IsScalarTower.toAlgHom K A E).comp (Ideal.Quotient.mkₐ K P)
  have ker (z : MvPolynomial (Option σ) K) : f z = 0 ↔ z ∈ P := by
    change algebraMap A E (Ideal.Quotient.mk P z) = 0 ↔ _
    rw [← map_zero (algebraMap A E), (IsFractionRing.injective A E).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have hf : IsFractionRing f.range E := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K P a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective K P b
    exact ⟨f.rangeRestrict a, f.rangeRestrict b, rfl⟩
  let _ := hf
  let z := fixedZero x
  have he : RingHom.ker f.rangeRestrict.toRingHom ≤ RingHom.ker (aeval z).toRingHom := by
    intro g hg
    exact hm ((ker g).mp (congrArg Subtype.val hg))
  let δ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective (aeval z) he
  let y (i : Option σ) := f.rangeRestrict (X i)
  have hd i : δ (y i) = z i := by simp [δ, y]
  refine ⟨{ E := E
            ring := f.range
            fg := generated f
            res := δ
            t := y none
            nonzero := fun he => ht ((ker _).mp (congrArg Subtype.val he))
            zero := hd none
            y := y ∘ some
            point := fun i => hd (some i)
            ray := ?_
            generates := ?_ }⟩
  · intro i
    have hi := (ker _).mpr (hs i)
    rw [aeval_unique f, perturb, map_sub, map_mul, aeval_X, aeval_C, aeval_rename, sub_eq_zero] at hi
    exact hi
  · have eq : Set.range (f ∘ X) = insert (y none : E) (Set.range (fun i => (y (some i) : E))) := by
      ext t
      constructor
      · rintro ⟨_|i, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨i, rfl⟩
      · rintro (rfl|⟨i, rfl⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some i, rfl⟩
    exact eq ▸ generates f

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-!
# Isolation from finite witness fibers and a unique common output

Each coordinate has finitely many possible values. Its split
annihilating polynomial belongs to every prime over the equations.
At the specified point only one linear factor can vanish.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical
variable {K : Type*} [Field K]

private theorem isolate_coordinates [IsAlgClosed K] {σ : Type} [Finite σ]
    {I : Ideal (MvPolynomial σ K)} {x : σ → K} (hx : I ≤ maxPoint x)
    (h : ∀ i, ∃ s : Finset K, ∀ y : σ → K, I ≤ maxPoint y → y i ∈ s) :
    Isolated x I := by
  refine ⟨⟨RingHom.ker_isPrime _, hx⟩, fun P hP hle => point_le x P fun i => ?_⟩
  have : P.IsPrime := hP.1
  obtain ⟨s, hs⟩ := h i
  have hp : ∏ a ∈ s, (X i - C a) ∈ P := by
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) P]
    intro y hy
    have ht : I ≤ maxPoint y := fun p hm => hy p (hP.2 hm)
    rw [map_prod]
    exact Finset.prod_eq_zero (hs y ht) (by simp)
  obtain ⟨a, _, ha⟩ := Ideal.IsPrime.prod_mem_iff.mp hp
  have he : x i = a := by simpa [maxPoint, sub_eq_zero] using hle ha
  rwa [he]

variable {J Z : Type} {W : J → Type}
    (I : ∀ j, Ideal (MvPolynomial (Z ⊕ W j) K))

private theorem diagonal_eval (y : Z ⊕ (Σ j, W j) → K) :
    diagonalIdeal I ≤ maxPoint y ↔ ∀ j, I j ≤
      maxPoint (Sum.elim (y ∘ Sum.inl) (fun a => y (.inr ⟨j, a⟩))) := by
  have he (j : J) : (maxPoint y).comap (rename (Sum.map id (Sigma.mk j))) =
      maxPoint (Sum.elim (y ∘ Sum.inl) (fun a => y (.inr ⟨j, a⟩))) := by
    have e : y ∘ Sum.map id (Sigma.mk j) = Sum.elim (y ∘ Sum.inl) (fun a => y (.inr ⟨j, a⟩)) := by
      funext i; cases i <;> rfl
    ext p
    change eval y (rename _ p) = 0 ↔ eval _ p = 0
    rw [eval_rename, e]
  simp only [diagonalIdeal, iSup_le_iff, Ideal.map_le_iff_le_comap, he]

theorem isolate_family [IsAlgClosed K] [Fintype J] [Fintype Z] [∀ j, Fintype (W j)]
    (β : Z → K) (w : ∀ j, W j → K) (hw : ∀ j, I j ≤ maxPoint (Sum.elim β (w j)))
    (hf : ∀ j, Set.Finite {y : W j → K | I j ≤ maxPoint (Sum.elim β y)})
    (hu : ∀ z, (∀ j, ∃ y : W j → K, I j ≤ maxPoint (Sum.elim z y)) → z = β) :
    Isolated (Sum.elim β (fun x => w x.1 x.2)) (diagonalIdeal I) ∧
      ∀ j, Isolated (Sum.elim β (w j)) (I j ⊔ Ideal.span (Set.range (offset β))) := by
  have witness (j : J) (a : W j) :
      ∃ s : Finset K, ∀ y, I j ≤ maxPoint (Sum.elim β y) → y a ∈ s :=
    ⟨(hf j).toFinset.image (fun y => y a), fun y hy =>
      Finset.mem_image.mpr ⟨y, (hf j).mem_toFinset.mpr hy, rfl⟩⟩
  constructor
  · have out (y : Z ⊕ (Σ j, W j) → K) (hy : diagonalIdeal I ≤ maxPoint y) :
        y ∘ Sum.inl = β :=
      hu _ (fun j => ⟨_, (diagonal_eval I y).mp hy j⟩)
    let x : Z ⊕ (Σ j, W j) → K := Sum.elim β (fun x => w x.1 x.2)
    have he : diagonalIdeal I ≤ maxPoint x := (diagonal_eval I x).mpr hw
    refine isolate_coordinates he ?_
    rintro (i | ⟨j, a⟩)
    · exact ⟨{β i}, fun y hy => Finset.mem_singleton.mpr (congrFun (out y hy) i)⟩
    · obtain ⟨s, hs⟩ := witness j a
      refine ⟨s, fun y hy => hs (fun b => y (.inr ⟨j, b⟩)) ?_⟩
      rw [← out y hy]
      exact (diagonal_eval I y).mp hy j
  · intro j
    let A := I j ⊔ Ideal.span (Set.range (offset β))
    have hit : A ≤ maxPoint (Sum.elim β (w j)) := by
      refine sup_le (hw j) (Ideal.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      simp [maxPoint, offset]
    have out (y : Z ⊕ W j → K) (hy : A ≤ maxPoint y) (i : Z) : y (.inl i) = β i := by
      have he := (le_sup_right.trans hy) (Ideal.subset_span ⟨i, rfl⟩)
      simpa [maxPoint, offset, sub_eq_zero] using he
    apply isolate_coordinates hit
    rintro (i|a)
    · exact ⟨{β i}, fun y hy => Finset.mem_singleton.mpr (out y hy i)⟩
    · obtain ⟨s, hs⟩ := witness j a
      refine ⟨s, fun y hy => hs (y ∘ Sum.inr) ?_⟩
      have he : Sum.elim β (y ∘ Sum.inr) = y := by
        funext b
        cases b with
        | inl i => exact (out y hy i).symm
        | inr v => rfl
      rw [he]
      exact le_sup_left.trans hy

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Model -/
/-!
# Public seeds and division-free arithmetic verification

Each seed chooses a straight-line program followed by scalar equality
tests. Its cost counts all binary arithmetic instructions and all tests.
This is a subclass of the equality-test trees in Section 8.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Filter Finset
open scoped Classical

abbrev Index (n : ℕ) := Fin 3 × Rectangle.Pos n n
abbrev Poly (F : Type*) [Field F] (n : ℕ) := MvPolynomial (Index n) F

def inputs (F : Type*) [Field F] (n : ℕ) : Set (Poly F n) :=
  Set.range MvPolynomial.C ∪ Set.range MvPolynomial.X

variable {F : Type*} [Field F] {n : ℕ}

def Correct (x : Index n → F) : Prop :=
  ∀ i j : Fin n, ∑ k, x (0, i, k) * x (1, k, j) = x (2, i, j)

structure Test (F : Type*) [Field F] (n : ℕ) where
  count : ℕ
  left : Fin count → Poly F n
  right : Fin count → Poly F n

def Test.accept (T : Test F n) (x : Index n → F) : Prop :=
  ∀ i, MvPolynomial.eval x (T.left i) = MvPolynomial.eval x (T.right i)

def Test.cost (T : Test F n) (c : ℝ) : Prop :=
  ∃ (m : ℕ) (V : Set (Poly F n)), Integral.Build (inputs F n) m V ∧
    (∀ i, T.left i ∈ V ∧ T.right i ∈ V) ∧ (m : ℝ) + T.count ≤ c

def Uniform (F : Type*) [Field F] (n : ℕ) (s c p : ℝ) : Prop :=
  ∃ (L : ℕ) (A : Fin L → Test F n), 0 < L ∧ (L : ℝ) ≤ s ∧ (∀ i, (A i).cost c) ∧
    (∀ x, Correct x → ∀ i, (A i).accept x) ∧
    ∀ x, ¬ Correct x → (#{i | (A i).accept x} : ℝ) ≤ p * L

def Support (F : Type*) [Field F] (ρ v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ p > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Uniform F n ((n : ℝ) ^ (ρ + ε)) ((n : ℝ) ^ (v + ε)) p

def Entropy (F : Type*) [Field F] (η v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (L : ℕ) (A : Fin L → Test F n) (w : Fin L → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ -(∑ i, w i * Real.log (w i)) ≤ (η + ε) * Real.log n ∧
      (∀ i, (A i).cost ((n : ℝ) ^ (v + ε))) ∧
      ∀ x, (∑ i, if (A i).accept x ↔ Correct x then w i else 0) ≥ 2 / 3

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Gaps -/
/-!
# Restricting a public seed to finitely many outcomes

A retained set of mass greater than two thirds still strictly
separates every correct input from every incorrect one. The weights
need not be normalized again.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open Finset
open scoped Classical
variable {ι X : Type*}

def Accurate (w : ι → ℝ) (accept : ι → X → Prop) (good : X → Prop) : Prop :=
  ∀ x, 2 / 3 ≤ ∑' i, if (accept i x ↔ good x) then w i else 0

def Gap (w : ι → ℝ) (accept : ι → X → Prop) (good : X → Prop) (S : Finset ι) : Prop :=
  ∀ x y, good x → ¬good y →
    (∑ i ∈ S, if accept i y then w i else 0) < ∑ i ∈ S, if accept i x then w i else 0

variable {w : ι → ℝ} {accept : ι → X → Prop} {good : X → Prop}
  (hw : ∀ i, 0 ≤ w i) (hs : HasSum w 1) (ha : Accurate w accept good)

include hw hs ha in
private theorem mistake (S : Finset ι) (x : X) :
    (∑ i ∈ S, if (accept i x ↔ good x) then 0 else w i) ≤ 1 / 3 := by
  let f i := if (accept i x ↔ good x) then w i else 0
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun i => by unfold f; split <;> simp [hw])
    (fun i => by unfold f; split <;> simp [hw]) hs.summable
  have he (i) : w i - f i = if (accept i x ↔ good x) then 0 else w i := by
    unfold f; split <;> simp_all
  have ht := hs.sub hf.hasSum
  simp_rw [he] at ht
  refine (sum_le_hasSum S (fun i _ => by split <;> simp [hw]) ht).trans ?_
  have hh : 2 / 3 ≤ ∑' i, f i := ha x
  linarith

include hw hs ha in
theorem retained_gap (S : Finset ι) {x y : X} (hx : good x) (hy : ¬good y) :
    (∑ i ∈ S, w i) - 2 / 3 ≤
      (∑ i ∈ S, if accept i x then w i else 0) - (∑ i ∈ S, if accept i y then w i else 0) := by
  have h := mistake hw hs ha S x
  have k := mistake hw hs ha S y
  simp only [hx, iff_true] at h
  simp only [hy, iff_false, ite_not] at k
  have he : (∑ i ∈ S, if accept i x then w i else 0) +
      (∑ i ∈ S, if accept i x then 0 else w i) = ∑ i ∈ S, w i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by split <;> simp_all)
  linarith

include hw hs ha in
theorem mass_gap (S : Finset ι) (hm : 2 / 3 < ∑ i ∈ S, w i) : Gap w accept good S :=
  fun _ _ hx hy => sub_pos.mp ((sub_pos.mpr hm).trans_le (retained_gap hw hs ha S hx hy))

include hw hs ha in
theorem finite_gap [Fintype ι] : Gap w accept good univ := by
  apply mass_gap hw hs ha
  have hm := hs.tsum_eq
  rw [tsum_fintype] at hm
  rw [hm]
  norm_num

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-!
# Acceptance by a finite family of paths

A path is a conjunction on scalar coordinates. Both intermediate
registers and post-seed witnesses are existentially quantified.
A verifier is their finite disjunction. Its cost bounds the longest
path, even if a different path accepts each input.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

inductive Operand (F : Type*) (n t : ℕ)
  | scalar (a : F)
  | input (i : Index n)
  | aux (j : Fin t)

inductive Op
  | add | sub | mul

inductive Instruction (F : Type*) (n t : ℕ)
  | eq (a b : Operand F n t)
  | ne (a b : Operand F n t)
  | op (f : Op) (a b c : Operand F n t)
  | div (a b c : Operand F n t)

structure Path (F : Type*) (n : ℕ) where
  vars : ℕ
  code : List (Instruction F n vars)

abbrev Verifier (F : Type*) (n : ℕ) := List (Path F n)

variable {F : Type*} {n t : ℕ}

def Operand.eval (x : Index n → F) (w : Fin t → F) : Operand F n t → F
  | .scalar a => a
  | .input i => x i
  | .aux j => w j

def Op.eval [Ring F] (f : Op) (a b : F) : F :=
  match f with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

variable [Field F]

def Instruction.holds (x : Index n → F) (w : Fin t → F) : Instruction F n t → Prop
  | .eq a b => a.eval x w = b.eval x w
  | .ne a b => a.eval x w ≠ b.eval x w
  | .op f a b c => f.eval (a.eval x w) (b.eval x w) = c.eval x w
  | .div a b c => b.eval x w ≠ 0 ∧ a.eval x w / b.eval x w = c.eval x w

def Path.accept (p : Path F n) (x : Index n → F) : Prop :=
  ∃ w, ∀ i ∈ p.code, i.holds x w

def Verifier.accept (A : Verifier F n) (x : Index n → F) : Prop :=
  ∃ p ∈ A, p.accept x

def Verifier.cost (A : Verifier F n) (c : ℝ) : Prop :=
  ∀ p ∈ A, (p.code.length : ℝ) ≤ c

private def Operand.names : Operand F n t → Finset (Index n)
  | .input i => {i}
  | _ => ∅

omit [Field F] in
private theorem Operand.read (a : Operand F n t) :
    a.names.card ≤ 1 ∧ ∀ x y w, (∀ i ∈ a.names, x i = y i) → a.eval x w = a.eval y w := by
  cases a <;> simp [names, eval]

private theorem Instruction.read (a : Instruction F n t) :
    ∃ W : Finset (Index n), W.card ≤ 3 ∧
      ∀ x y w, (∀ i ∈ W, x i = y i) → a.holds x w → a.holds y w := by
  have pick (a b c : Operand F n t) :
      ∃ W : Finset (Index n), W.card ≤ 3 ∧ ∀ x y w, (∀ i ∈ W, x i = y i) →
        a.eval x w = a.eval y w ∧ b.eval x w = b.eval y w ∧ c.eval x w = c.eval y w := by
    refine ⟨a.names ∪ b.names ∪ c.names, ?_, fun x y w h => ?_⟩
    · exact (Finset.card_union_le ..).trans (Nat.add_le_add
        ((Finset.card_union_le ..).trans (Nat.add_le_add a.read.1 b.read.1)) c.read.1)
    · exact ⟨a.read.2 _ _ _ (fun i hi => h i (by simp [hi])),
        b.read.2 _ _ _ (fun i hi => h i (by simp [hi])),
        c.read.2 _ _ _ (fun i hi => h i (by simp [hi]))⟩
  cases a with
  | eq a b | ne a b =>
    obtain ⟨W, hW, h⟩ := pick a b b
    refine ⟨W, hW, fun x y w he => ?_⟩
    simp only [holds, (h x y w he).1, (h x y w he).2.1, imp_self]
  | op _ a b c | div a b c =>
    obtain ⟨W, hW, h⟩ := pick a b c
    refine ⟨W, hW, fun x y w he => ?_⟩
    simp only [holds, (h x y w he).1, (h x y w he).2.1, (h x y w he).2.2, imp_self]

private theorem read_code (p : List (Instruction F n t)) :
    ∃ W : Finset (Index n), W.card ≤ 3 * p.length ∧ ∀ x y w, (∀ i ∈ W, x i = y i) →
      ∀ i ∈ p, i.holds x w → i.holds y w := by
  induction p with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons a p ih =>
    obtain ⟨A, hA, ha⟩ := a.read
    obtain ⟨B, hB, hb⟩ := ih
    refine ⟨A ∪ B, (Finset.card_union_le ..).trans (by simp only [List.length_cons]; omega), ?_⟩
    intro x y w h i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ha _ _ _ (fun j hj => h j (Finset.mem_union_left _ hj))
    · exact hb _ _ _ (fun j hj => h j (Finset.mem_union_right _ hj)) _ hi

/-- One accepting assignment continues to work on any change outside
the coordinates read by its path. -/
theorem Verifier.read (A : Verifier F n) {c : ℝ} (hc : A.cost c) {x} (hx : A.accept x) :
    ∃ W : Finset (Index n), (W.card : ℝ) ≤ 3 * c ∧ ∀ y, (∀ i ∈ W, x i = y i) → A.accept y := by
  obtain ⟨p, hp, w, hw⟩ := hx
  obtain ⟨W, hW, h⟩ := read_code p.code
  refine ⟨W, ?_, fun y he => ⟨p, hp, w, fun i hi => h x y w he i hi (hw i hi)⟩⟩
  exact (show (W.card : ℝ) ≤ 3 * p.code.length by exact_mod_cast hW).trans
    (mul_le_mul_of_nonneg_left (hc p hp) (by norm_num))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-!
# Finite arithmetic trees with equality branches

The initial auxiliary coordinates are existential witnesses. Each
arithmetic operation appends a register. Division branches on a
zero denominator and appends a register only on success.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open scoped Classical

inductive Tree (F : Type*) (n : ℕ) : ℕ → Type _
  | yes {t} : Tree F n t
  | no {t} : Tree F n t
  | test {t} (a b : Operand F n t) (equal unequal : Tree F n t) : Tree F n t
  | op {t} (f : Op) (a b : Operand F n t) (next : Tree F n (t + 1)) : Tree F n t
  | divide {t} (a b : Operand F n t) (next : Tree F n (t + 1)) (failure : Tree F n t) : Tree F n t

variable {F : Type*} {n t : ℕ}

def Operand.raise : Operand F n t → Operand F n (t + 1)
  | .scalar a => .scalar a
  | .input i => .input i
  | .aux j => .aux j.castSucc

@[simp] theorem Operand.eval_raise (a : Operand F n t) (x : Index n → F) (w : Fin (t + 1) → F) :
    a.raise.eval x w = a.eval x (Fin.init w) := by
  cases a <;> rfl

def Tree.depth {t : ℕ} : Tree F n t → ℕ
  | .yes | .no => 0
  | .test _ _ u v => max u.depth v.depth + 1
  | .op _ _ _ u => u.depth + 1
  | .divide _ _ u v => max u.depth v.depth + 1

variable [Field F]

def Tree.run {t : ℕ} : Tree F n t → (Index n → F) → (Fin t → F) → Prop
  | .yes, _, _ => True
  | .no, _, _ => False
  | .test a b u v, x, w => if a.eval x w = b.eval x w then u.run x w else v.run x w
  | .op f a b u, x, w => u.run x (Fin.snoc w (f.eval (a.eval x w) (b.eval x w)))
  | .divide a b u v, x, w => if b.eval x w = 0 then v.run x w
      else u.run x (Fin.snoc w (a.eval x w / b.eval x w))

def Tree.accept (u : Tree F n t) (x : Index n → F) := ∃ w, u.run x w

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.TreePossible -/
/-!
# Verification by arithmetic and equality-test trees

Each seed has its own finite tree and number of witness coordinates.
The witness is chosen after the seed is known. The size bound counts
the maximum number of arithmetic operations and tests on a path.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Filter
variable (F : Type*) [Field F]

def TreeSupportPossible (ρ v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (t : ι → ℕ) (A : ∀ i, Tree F n (t i)),
      (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ (ρ + ε) ∧ (∀ i, 0 ≤ w i) ∧ HasSum w 1 ∧
      (∀ i, ((A i).depth : ℝ) ≤ (n : ℝ) ^ (v + ε)) ∧ Accurate w (fun i => (A i).accept) Correct

def TreeEntropyPossible (η v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (ι : Type) (_ : Countable ι) (w : ι → ℝ) (t : ι → ℕ) (A : ∀ i, Tree F n (t i)),
      (∃ E, HasSum (fun i => -w i * Real.log (w i)) E ∧ E ≤ (η + ε) * Real.log n) ∧
      (∀ i, 0 ≤ w i) ∧ HasSum w 1 ∧ (∀ i, ((A i).depth : ℝ) ≤ (n : ℝ) ^ (v + ε)) ∧
      Accurate w (fun i => (A i).accept) Correct

def treeSupportExponent (ρ : ℝ) := sInf {v : ℝ | TreeSupportPossible F ρ v}
def treeEntropyExponent (η : ℝ) := sInf {v : ℝ | TreeEntropyPossible F η v}

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Rectangle.Weights -/
/-! # Weighted products and the size of their support -/

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
variable {F : Type*} [Field F] {i j k : ℕ}

def WeightedRankLE (w : Fin i → Fin j → Fin k → F) (r : ℕ) : Prop :=
  ∃ (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F) (c : Fin r → Pos i j → F),
    ∀ x y z, ∑ l : Fin r, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then w x.1 y.2 x.2 else 0

open Classical in
noncomputable def supportSize (w : Fin i → Fin j → Fin k → F) : ℕ :=
  ∑ c, ∑ a, ∑ b, if w a c b = 0 then 0 else 1

/-- Density times the ordinary asymptotic rank bounds the cost of
any exact decomposition, including a sparsely supported one. -/
def DensityBound (F : Type*) [Field F] : Prop :=
  ∀ i j k r : ℕ, 0 < i → 0 < j → 0 < k → ∀ w : Fin i → Fin j → Fin k → F,
    WeightedRankLE w r →
    supportSize w * Real.exp (exponent F (Real.log i) (Real.log j) (Real.log k)) ≤
      (i : ℝ) * j * k * r

end OAI.LinearAlgebra.MatrixExponent.Rectangle

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Descent -/
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

/-- A degree-`d` extension increases the cost of descending a rank witness
by at most a factor of `d²`. Only the two input legs are expanded in a basis.
A linear functional sending one to one recovers the output coefficients,
even in characteristics dividing `d`. -/
theorem descendWeighted {F : Type*} {L : Type*} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    {i j k r : ℕ} {W : Fin i → Fin j → Fin k → F}
    (h : WeightedRankLE (fun x y z => algebraMap F L (W x y z)) r) :
    WeightedRankLE W (r * Module.finrank F L ^ 2) := by
  classical
  obtain ⟨a, b, c, habc⟩ := h
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : L) ≠ 0)
  let d := Module.finrank F L
  let B := Module.finBasis F L
  have expand (u v w : L) :
      ∑ l : Fin d, ∑ m : Fin d, B.repr u l * B.repr v m * π (B l * B m * w) =
        π (u * v * w) := by
    conv_rhs =>
      rw [← B.sum_repr u, Finset.sum_mul, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    conv_rhs =>
      rw [← B.sum_repr v, Finset.mul_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [pow_two]
  let e : Fin r × Fin d × Fin d ≃ Fin (r * (d * d)) :=
    ((Equiv.refl (Fin r)).prodCongr finProdFinEquiv).trans finProdFinEquiv
  refine ⟨fun l x => B.repr (a (e.symm l).1 x) (e.symm l).2.1,
    fun l y => B.repr (b (e.symm l).1 y) (e.symm l).2.2,
    fun l z => π (B (e.symm l).2.1 * B (e.symm l).2.2 * c (e.symm l).1 z), ?_⟩
  intro x y z
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, expand, ← map_sum, habc]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one, hπ]

theorem descendRank {F : Type*} {L : Type*} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    {i j k r : ℕ} (h : RankLE L i j k r) : RankLE F i j k (r * Module.finrank F L ^ 2) := by
  have h' : WeightedRankLE (fun (_ : Fin i) (_ : Fin j) (_ : Fin k) => algebraMap F L 1) r := by
    simpa only [map_one, WeightedRankLE, RankLE] using h
  exact descendWeighted (F := F) (W := fun _ _ _ => 1) h'

end OAI.LinearAlgebra.MatrixExponent.Rectangle

namespace OAI.LinearAlgebra.MatrixExponent

theorem descendRank {F : Type*} {L : Type*} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    {n r : ℕ} (h : RankLE L n r) : RankLE F n (r * Module.finrank F L ^ 2) :=
  Rectangle.descendRank h

end OAI.LinearAlgebra.MatrixExponent


