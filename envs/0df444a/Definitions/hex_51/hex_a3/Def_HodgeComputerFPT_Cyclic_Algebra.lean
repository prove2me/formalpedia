-- Prove2me | Definitions.hex_51.hex_a3.Def_HodgeComputerFPT_Cyclic_Algebra
-- name    : HodgeComputerFPT_Cyclic_Algebra
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:56:31.251017+00:00
-- url     : https://prove2.me/theorems/51a374f5-3e6a-585a-becf-aea6d4bd491b
-- title:
--   # Part 1: Explicit Rank-3 Free Cubic Extension `CubicExt A h` (`u³ = -h`) -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_Algebra` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u v

/-! ## Part 1: Explicit Rank-3 Free Cubic Extension `CubicExt A h` (`u³ = -h`) -/

/-- Explicit rank-3 free cubic cover `A[u]/(u³ + h)` represented as triples `(p0, p1, p2)`
standing for `p0 + p1 * u + p2 * u²`, avoiding quotient boilerplate. -/
@[ext]
structure CubicExt {A : Type u} (h : A) where
  p0 : A
  p1 : A
  p2 : A

namespace CubicExt

section RingStruct

variable {A : Type u} [CommRing A] {h : A}

instance : Zero (CubicExt h) := ⟨⟨0, 0, 0⟩⟩
instance : One (CubicExt h) := ⟨⟨1, 0, 0⟩⟩
instance : Add (CubicExt h) := ⟨fun x y => ⟨x.p0 + y.p0, x.p1 + y.p1, x.p2 + y.p2⟩⟩
instance : Neg (CubicExt h) := ⟨fun x => ⟨-x.p0, -x.p1, -x.p2⟩⟩
instance : Sub (CubicExt h) := ⟨fun x y => ⟨x.p0 - y.p0, x.p1 - y.p1, x.p2 - y.p2⟩⟩
instance : Mul (CubicExt h) :=
  ⟨fun x y =>
    ⟨x.p0 * y.p0 - h * (x.p1 * y.p2 + x.p2 * y.p1),
     x.p0 * y.p1 + x.p1 * y.p0 - h * (x.p2 * y.p2),
     x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0⟩⟩

@[simp] lemma zero_p0 : (0 : CubicExt h).p0 = 0 := rfl
@[simp] lemma zero_p1 : (0 : CubicExt h).p1 = 0 := rfl
@[simp] lemma zero_p2 : (0 : CubicExt h).p2 = 0 := rfl
@[simp] lemma one_p0 : (1 : CubicExt h).p0 = 1 := rfl
@[simp] lemma one_p1 : (1 : CubicExt h).p1 = 0 := rfl
@[simp] lemma one_p2 : (1 : CubicExt h).p2 = 0 := rfl
@[simp] lemma add_p0 (x y : CubicExt h) : (x + y).p0 = x.p0 + y.p0 := rfl
@[simp] lemma add_p1 (x y : CubicExt h) : (x + y).p1 = x.p1 + y.p1 := rfl
@[simp] lemma add_p2 (x y : CubicExt h) : (x + y).p2 = x.p2 + y.p2 := rfl
@[simp] lemma neg_p0 (x : CubicExt h) : (-x).p0 = -x.p0 := rfl
@[simp] lemma neg_p1 (x : CubicExt h) : (-x).p1 = -x.p1 := rfl
@[simp] lemma neg_p2 (x : CubicExt h) : (-x).p2 = -x.p2 := rfl
@[simp] lemma sub_p0 (x y : CubicExt h) : (x - y).p0 = x.p0 - y.p0 := rfl
@[simp] lemma sub_p1 (x y : CubicExt h) : (x - y).p1 = x.p1 - y.p1 := rfl
@[simp] lemma sub_p2 (x y : CubicExt h) : (x - y).p2 = x.p2 - y.p2 := rfl
@[simp] lemma mul_p0 (x y : CubicExt h) :
    (x * y).p0 = x.p0 * y.p0 - h * (x.p1 * y.p2 + x.p2 * y.p1) := rfl
@[simp] lemma mul_p1 (x y : CubicExt h) :
    (x * y).p1 = x.p0 * y.p1 + x.p1 * y.p0 - h * (x.p2 * y.p2) := rfl
@[simp] lemma mul_p2 (x y : CubicExt h) :
    (x * y).p2 = x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0 := rfl

instance : CommRing (CubicExt h) where
  add_assoc a b c := by ext <;> simp only [add_p0, add_p1, add_p2] <;> ring
  zero_add a := by ext <;> simp only [add_p0, add_p1, add_p2, zero_p0, zero_p1, zero_p2] <;> ring
  add_zero a := by ext <;> simp only [add_p0, add_p1, add_p2, zero_p0, zero_p1, zero_p2] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by
    ext <;> simp only [sub_p0, sub_p1, sub_p2, add_p0, add_p1, add_p2, neg_p0, neg_p1, neg_p2] <;> ring
  neg_add_cancel a := by
    ext <;> simp only [add_p0, add_p1, add_p2, neg_p0, neg_p1, neg_p2, zero_p0, zero_p1, zero_p2] <;> ring
  add_comm a b := by ext <;> simp only [add_p0, add_p1, add_p2] <;> ring
  left_distrib a b c := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2, add_p0, add_p1, add_p2] <;> ring
  right_distrib a b c := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2, add_p0, add_p1, add_p2] <;> ring
  zero_mul a := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2, zero_p0, zero_p1, zero_p2] <;> ring
  mul_zero a := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2, zero_p0, zero_p1, zero_p2] <;> ring
  mul_assoc a b c := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2] <;> ring
  one_mul a := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2, one_p0, one_p1, one_p2] <;> ring
  mul_one a := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2, one_p0, one_p1, one_p2] <;> ring
  mul_comm a b := by
    ext <;> simp only [mul_p0, mul_p1, mul_p2] <;> ring

@[simp] lemma natCast_p0 (n : ℕ) : (n : CubicExt h).p0 = n := by
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] lemma natCast_p1 (n : ℕ) : (n : CubicExt h).p1 = 0 := by
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] lemma natCast_p2 (n : ℕ) : (n : CubicExt h).p2 = 0 := by
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] lemma ofNat_p0 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : CubicExt h).p0 = OfNat.ofNat n := by
  rw [← Nat.cast_ofNat, natCast_p0, Nat.cast_ofNat]

@[simp] lemma ofNat_p1 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : CubicExt h).p1 = 0 := by
  rw [← Nat.cast_ofNat, natCast_p1]

@[simp] lemma ofNat_p2 (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : CubicExt h).p2 = 0 := by
  rw [← Nat.cast_ofNat, natCast_p2]

/-- Canonical inclusion `A →+* CubicExt h`. -/
def ofBaseRingHom : A →+* CubicExt h where
  toFun a := ⟨a, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance : Algebra A (CubicExt h) :=
  (ofBaseRingHom (h := h)).toAlgebra

@[simp] lemma algebraMap_apply (a : A) :
    (algebraMap A (CubicExt h) a) = ⟨a, 0, 0⟩ := rfl

@[simp] lemma smul_p0 (a : A) (x : CubicExt h) : (a • x).p0 = a * x.p0 := by
  change (⟨a, 0, 0⟩ * x : CubicExt h).p0 = _; simp

@[simp] lemma smul_p1 (a : A) (x : CubicExt h) : (a • x).p1 = a * x.p1 := by
  change (⟨a, 0, 0⟩ * x : CubicExt h).p1 = _; simp

@[simp] lemma smul_p2 (a : A) (x : CubicExt h) : (a • x).p2 = a * x.p2 := by
  change (⟨a, 0, 0⟩ * x : CubicExt h).p2 = _; simp

/-- The generator `u = (0, 1, 0)` satisfying `u³ + h = 0`. -/
def uElem : CubicExt h := ⟨0, 1, 0⟩

@[simp] lemma uElem_p0 : (uElem (h := h)).p0 = 0 := rfl
@[simp] lemma uElem_p1 : (uElem (h := h)).p1 = 1 := rfl
@[simp] lemma uElem_p2 : (uElem (h := h)).p2 = 0 := rfl

end RingStruct

section AlgebraStruct

variable {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A] {h : A}

instance instAlgebraK : Algebra K (CubicExt h) :=
  ((algebraMap A (CubicExt h)).comp (algebraMap K A)).toAlgebra

instance instIsScalarTower : IsScalarTower K A (CubicExt h) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

@[simp] lemma smulK_p0 (k : K) (x : CubicExt h) : (k • x).p0 = k • x.p0 := by
  rw [← algebraMap_smul A k x, smul_p0, Algebra.smul_def]

@[simp] lemma smulK_p1 (k : K) (x : CubicExt h) : (k • x).p1 = k • x.p1 := by
  rw [← algebraMap_smul A k x, smul_p1, Algebra.smul_def]

@[simp] lemma smulK_p2 (k : K) (x : CubicExt h) : (k • x).p2 = k • x.p2 := by
  rw [← algebraMap_smul A k x, smul_p2, Algebra.smul_def]

/-- Canonical `K`-algebra inclusion `A →ₐ[K] CubicExt h`. -/
def ofBase : A →ₐ[K] CubicExt h :=
  IsScalarTower.toAlgHom K A (CubicExt h)

@[simp] lemma ofBase_apply (a : A) : ofBase (K := K) (h := h) a = ⟨a, 0, 0⟩ := rfl

/-- Universal property of `CubicExt h` as a `K`-algebra: any `φ : A →ₐ[K] R` and `r : R` with
`r³ + φ h = 0` induce a unique `K`-algebra hom `CubicExt h →ₐ[K] R` sending `u ↦ r`. -/
def lift {R : Type v} [CommRing R] [Algebra K R]
    (φ : A →ₐ[K] R) (r : R) (hr : r ^ 3 + φ h = 0) : CubicExt h →ₐ[K] R where
  toFun x := φ x.p0 + φ x.p1 * r + φ x.p2 * r ^ 2
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [add_p0, add_p1, add_p2, map_add]; ring
  map_mul' x y := by
    have hr3 : r ^ 3 = -φ h := eq_neg_of_add_eq_zero_left hr
    have hr4 : r ^ 4 = -φ h * r := by rw [pow_succ, hr3]
    simp only [mul_p0, mul_p1, mul_p2, map_sub, map_add, map_mul]
    calc
      φ x.p0 * φ y.p0 - φ h * (φ x.p1 * φ y.p2 + φ x.p2 * φ y.p1) +
        (φ x.p0 * φ y.p1 + φ x.p1 * φ y.p0 - φ h * (φ x.p2 * φ y.p2)) * r +
        (φ x.p0 * φ y.p2 + φ x.p1 * φ y.p1 + φ x.p2 * φ y.p0) * r ^ 2
      _ = φ x.p0 * φ y.p0 + (φ x.p1 * φ y.p2 + φ x.p2 * φ y.p1) * r ^ 3 +
          (φ x.p0 * φ y.p1 + φ x.p1 * φ y.p0) * r + (φ x.p2 * φ y.p2) * r ^ 4 +
          (φ x.p0 * φ y.p2 + φ x.p1 * φ y.p1 + φ x.p2 * φ y.p0) * r ^ 2 := by
        rw [hr3, hr4]; ring
      _ = (φ x.p0 + φ x.p1 * r + φ x.p2 * r ^ 2) * (φ y.p0 + φ y.p1 * r + φ y.p2 * r ^ 2) := by
        ring
  commutes' k := by simp [Algebra.algebraMap_eq_smul_one]

@[simp] lemma lift_ofBase {R : Type v} [CommRing R] [Algebra K R]
    (φ : A →ₐ[K] R) (r : R) (hr : r ^ 3 + φ h = 0) (a : A) :
    lift φ r hr (ofBase (K := K) a) = φ a := by
  simp [lift]

@[simp] lemma lift_uElem {R : Type v} [CommRing R] [Algebra K R]
    (φ : A →ₐ[K] R) (r : R) (hr : r ^ 3 + φ h = 0) :
    lift φ r hr uElem = r := by
  simp [lift]

/-- Functorial pushforward `CubicExt h →ₐ[K] CubicExt (f h)` along `f : A →ₐ[K] B`. -/
def map {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) :
    CubicExt h →ₐ[K] CubicExt (f h) where
  toFun x := ⟨f x.p0, f x.p1, f x.p2⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [map_add]
  map_mul' x y := by ext <;> simp [map_sub, map_add, map_mul]
  commutes' k := by
    ext
    · exact f.commutes k
    · exact map_zero f
    · exact map_zero f

@[simp] lemma map_p0 {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (x : CubicExt h) :
    (map f x).p0 = f x.p0 := rfl
@[simp] lemma map_p1 {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (x : CubicExt h) :
    (map f x).p1 = f x.p1 := rfl
@[simp] lemma map_p2 {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (x : CubicExt h) :
    (map f x).p2 = f x.p2 := rfl

@[simp] lemma map_ofBase {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (a : A) :
    map f (ofBase (K := K) (h := h) a) = ofBase (K := K) (f a) := by
  ext <;> simp

@[simp] lemma map_uElem {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) :
    map f (uElem (h := h)) = uElem := by
  ext <;> simp

/-- Order-3 deck automorphism `u ↦ ζ • u` on `CubicExt h` (fixing `A`). -/
def deckAut (ζ : K) (hζ : ζ ^ 3 = 1) : CubicExt h ≃ₐ[K] CubicExt h where
  toFun x := ⟨x.p0, ζ • x.p1, (ζ ^ 2) • x.p2⟩
  invFun x := ⟨x.p0, (ζ ^ 2) • x.p1, ζ • x.p2⟩
  left_inv x := by
    ext
    · rfl
    · simp only [smul_smul]; rw [show ζ ^ 2 * ζ = ζ ^ 3 by ring, hζ, one_smul]
    · simp only [smul_smul]; rw [show ζ * ζ ^ 2 = ζ ^ 3 by ring, hζ, one_smul]
  right_inv x := by
    ext
    · rfl
    · simp only [smul_smul]; rw [show ζ * ζ ^ 2 = ζ ^ 3 by ring, hζ, one_smul]
    · simp only [smul_smul]; rw [show ζ ^ 2 * ζ = ζ ^ 3 by ring, hζ, one_smul]
  map_add' x y := by ext <;> simp [smul_add]
  map_mul' x y := by
    have hζ3 : ζ ^ 3 = 1 := hζ
    have hζ4 : ζ ^ 4 = ζ := by rw [pow_succ, hζ3, one_mul]
    ext
    · simp only [mul_p0, Algebra.smul_def]
      symm
      calc
        x.p0 * y.p0 - h * (algebraMap K A ζ * x.p1 * (algebraMap K A (ζ ^ 2) * y.p2) +
            algebraMap K A (ζ ^ 2) * x.p2 * (algebraMap K A ζ * y.p1))
        _ = x.p0 * y.p0 - h * (algebraMap K A (ζ ^ 3) * (x.p1 * y.p2 + x.p2 * y.p1)) := by
          rw [show ζ ^ 3 = ζ * ζ ^ 2 by ring, map_mul]; ring
        _ = x.p0 * y.p0 - h * (x.p1 * y.p2 + x.p2 * y.p1) := by rw [hζ3, map_one, one_mul]
    · simp only [mul_p1, Algebra.smul_def]
      symm
      calc
        x.p0 * (algebraMap K A ζ * y.p1) + algebraMap K A ζ * x.p1 * y.p0 -
            h * (algebraMap K A (ζ ^ 2) * x.p2 * (algebraMap K A (ζ ^ 2) * y.p2))
        _ = algebraMap K A ζ * (x.p0 * y.p1 + x.p1 * y.p0) -
            h * (algebraMap K A (ζ ^ 4) * (x.p2 * y.p2)) := by
          rw [show ζ ^ 4 = ζ ^ 2 * ζ ^ 2 by ring, map_mul]; ring
        _ = algebraMap K A ζ * (x.p0 * y.p1 + x.p1 * y.p0 - h * (x.p2 * y.p2)) := by
          rw [hζ4]; ring
    · simp only [mul_p2, Algebra.smul_def]
      rw [show ζ ^ 2 = ζ * ζ by ring, map_mul]; ring
  commutes' k := by
    ext
    · rfl
    · exact smul_zero ζ
    · exact smul_zero (ζ ^ 2)

@[simp] lemma deckAut_p0 (ζ : K) (hζ : ζ ^ 3 = 1) (x : CubicExt h) :
    (deckAut (K := K) (h := h) ζ hζ x).p0 = x.p0 := rfl

@[simp] lemma deckAut_p1 (ζ : K) (hζ : ζ ^ 3 = 1) (x : CubicExt h) :
    (deckAut (K := K) (h := h) ζ hζ x).p1 = ζ • x.p1 := rfl

@[simp] lemma deckAut_p2 (ζ : K) (hζ : ζ ^ 3 = 1) (x : CubicExt h) :
    (deckAut (K := K) (h := h) ζ hζ x).p2 = (ζ ^ 2) • x.p2 := rfl

@[simp] lemma deckAut_ofBase (ζ : K) (hζ : ζ ^ 3 = 1) (a : A) :
    deckAut (K := K) (h := h) ζ hζ (ofBase (K := K) a) = ofBase (K := K) a := by
  ext <;> simp [deckAut]

lemma deckAut_comp_ofBase (ζ : K) (hζ : ζ ^ 3 = 1) :
    (deckAut (K := K) (h := h) ζ hζ).toAlgHom.comp (ofBase (K := K) (h := h)) =
      ofBase (K := K) (h := h) := by
  ext a <;> simp [deckAut, ofBase]

@[simp] lemma deckAut_uElem (ζ : K) (hζ : ζ ^ 3 = 1) :
    deckAut (K := K) (h := h) ζ hζ uElem = ζ • uElem := by
  ext <;> simp [deckAut]

end AlgebraStruct

end CubicExt

/-! ## Part 2: Eigenspace Subcomplexes & Bicomplex Row-Quasi-Isomorphism -/

section HomologicalAlgebra

variable {K : Type u} [Field K]

/-- Eigenspace submodule `ker (ω.f n - μ • id)` in degree `n`. -/
abbrev eigenSubmodule (C : KComplex.{u, v} K) (ω : KChainMap C C) (μ : K) (n : ℤ) :
    Submodule K (C.obj n) :=
  LinearMap.ker (ω.f n - μ • LinearMap.id)

lemma mem_eigenSubmodule_iff (C : KComplex.{u, v} K) (ω : KChainMap C C) (μ : K) (n : ℤ)
    (x : C.obj n) :
    x ∈ eigenSubmodule C ω μ n ↔ ω.f n x = μ • x := by
  simp [eigenSubmodule, sub_eq_zero]

/-- Eigenspace subcomplex `ker (ω - μ • id)` of a `KComplex K` under an endomorphism `ω`. -/
def eigenComplex (C : KComplex.{u, v} K) (ω : KChainMap C C) (μ : K) : KComplex.{u, v} K where
  obj n := eigenSubmodule C ω μ n
  addCommGroup n := inferInstance
  module n := inferInstance
  d n :=
    { toFun := fun x => ⟨C.d n x.1, by
        rw [mem_eigenSubmodule_iff, ← ω.comm_apply,
            (mem_eigenSubmodule_iff C ω μ n x.1).mp x.2, map_smul]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  d_comp_d n := LinearMap.ext fun x => Subtype.ext (C.d_d n x.1)

/-- Canonical inclusion chain map `eigenComplex C ω μ → C`. -/
def eigenIncl (C : KComplex.{u, v} K) (ω : KChainMap C C) (μ : K) :
    KChainMap (eigenComplex C ω μ) C where
  f n := (eigenSubmodule C ω μ n).subtype
  comm _ := LinearMap.ext fun _ => rfl

/-- Restriction of an `ω`-equivariant chain map `φ : C → D` to `eigenComplex`. -/
def eigenChainMap {C D : KComplex.{u, v} K} {ωC : KChainMap C C} {ωD : KChainMap D D}
    (φ : KChainMap C D) (hφ : ωD.comp φ = φ.comp ωC) (μ : K) :
    KChainMap (eigenComplex C ωC μ) (eigenComplex D ωD μ) where
  f n :=
    { toFun := fun x => ⟨φ.f n x.1, by
        rw [mem_eigenSubmodule_iff]
        have hx := (mem_eigenSubmodule_iff C ωC μ n x.1).mp x.2
        have := LinearMap.congr_fun (congrArg (fun ψ => ψ.f n) hφ) x.1
        simpa [KChainMap.comp, hx] using this⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  comm n := LinearMap.ext fun x => Subtype.ext (φ.comm_apply n x.1)

end HomologicalAlgebra

/-! ## Part 3: Interior Contraction, Cartan Formula & Affine Pole-Order Contracting Homotopy -/

section InteriorContraction

variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]

/-- Ring hom `a ↦ (a, 0)` from `A` into `DeRhamSuperDual K A`. -/
def superDualMap0 : A →+* DeRhamSuperDual K A where
  toFun a := ⟨algebraMap A (DeRhamAlg K A) a, 0⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

@[simp] lemma superDualMap0_fst (a : A) :
    (superDualMap0 (K := K) a).fst = algebraMap A (DeRhamAlg K A) a := rfl

@[simp] lemma superDualMap0_snd (a : A) :
    (superDualMap0 (K := K) a).snd = 0 := rfl

/-- `A`-algebra structure on `DeRhamSuperDual K A` via `a ↦ (a, 0)` (used for interior contraction). -/
@[instance_reducible]
def superDualAlgA0 : Algebra A (DeRhamSuperDual K A) :=
  (superDualMap0 (K := K)).toAlgebra' fun a u => by
    ext
    · exact Algebra.commutes a u.fst
    · simp only [DeRhamSuperDual.mul_snd, superDualMap0_fst, superDualMap0_snd,
        zero_mul, zero_add, mul_zero, add_zero, AlgHom.commutes]
      exact Algebra.commutes a u.snd

section SuperDualContraction

attribute [local instance] superDualAlgA0

/-- Lift of an `A`-linear functional `φ : Ω[A⁄K] →ₗ[A] A` to `DeRhamAlg K A →ₐ[A] DeRhamSuperDual K A`. -/
def contractionLift (φ : KaehlerDifferential K A →ₗ[A] A) :
    DeRhamAlg K A →ₐ[A] DeRhamSuperDual K A := by
  let ψ : KaehlerDifferential K A →ₗ[A] DeRhamSuperDual K A :=
    { toFun := fun ω => ⟨ExteriorAlgebra.ι A ω, algebraMap A (DeRhamAlg K A) (φ ω)⟩
      map_add' := fun x y => by ext <;> simp [map_add]
      map_smul' := fun a x => by
        ext
        · change ExteriorAlgebra.ι A (a • x) =
            (superDualMap0 (K := K) a).fst * ExteriorAlgebra.ι A x
          rw [superDualMap0_fst, map_smul, Algebra.smul_def]
        · change algebraMap A (DeRhamAlg K A) (φ (a • x)) =
            (superDualMap0 (K := K) a).snd * ExteriorAlgebra.ι A x +
              deRhamParity K A (superDualMap0 (K := K) a).fst *
                algebraMap A (DeRhamAlg K A) (φ x)
          rw [superDualMap0_snd, superDualMap0_fst, map_smul, smul_eq_mul, map_mul,
              zero_mul, zero_add, AlgHom.commutes] }
  refine ExteriorAlgebra.lift A ⟨ψ, fun ω => ?_⟩
  ext
  · simp [ψ]
  · change algebraMap A (DeRhamAlg K A) (φ ω) * ExteriorAlgebra.ι A ω +
        deRhamParity K A (ExteriorAlgebra.ι A ω) * algebraMap A (DeRhamAlg K A) (φ ω) = 0
    rw [deRhamParity_ι, neg_mul, Algebra.commutes (φ ω), add_neg_cancel]

/-- Interior contraction `ι_φ : ⋀• Ω[A⁄K] →ₗ[A] ⋀• Ω[A⁄K]` associated to an `A`-linear functional
`φ : Ω[A⁄K] →ₗ[A] A`. -/
def interiorContraction (φ : KaehlerDifferential K A →ₗ[A] A) :
    DeRhamAlg K A →ₗ[A] DeRhamAlg K A where
  toFun x := (contractionLift φ x).snd
  map_add' x y := by rw [map_add, DeRhamSuperDual.add_snd]
  map_smul' a x := by
    change (contractionLift φ (a • x)).snd = a • (contractionLift φ x).snd
    rw [map_smul, Algebra.smul_def]
    change (superDualMap0 (K := K) a * contractionLift φ x).snd = a • (contractionLift φ x).snd
    rw [DeRhamSuperDual.mul_snd, superDualMap0_snd, superDualMap0_fst,
        zero_mul, zero_add, AlgHom.commutes, Algebra.smul_def]

@[simp] lemma interiorContraction_algebraMap (φ : KaehlerDifferential K A →ₗ[A] A) (a : A) :
    interiorContraction φ (algebraMap A (DeRhamAlg K A) a) = 0 := by
  change (contractionLift φ (algebraMap A (DeRhamAlg K A) a)).snd = 0
  rw [AlgHom.commutes]
  exact superDualMap0_snd a

@[simp] lemma interiorContraction_ι (φ : KaehlerDifferential K A →ₗ[A] A)
    (ω : KaehlerDifferential K A) :
    interiorContraction φ (ExteriorAlgebra.ι A ω) = algebraMap A (DeRhamAlg K A) (φ ω) := by
  change (contractionLift φ (ExteriorAlgebra.ι A ω)).snd = _
  dsimp only [contractionLift]
  rw [ExteriorAlgebra.lift_ι_apply]; rfl

end SuperDualContraction

/-- Cartan Lie derivative `L_φ = ι_φ ∘ d + d ∘ ι_φ` on `DeRhamAlg K A`. -/
def lieDeriv (φ : KaehlerDifferential K A →ₗ[A] A) : DeRhamAlg K A →ₗ[K] DeRhamAlg K A :=
  (interiorContraction φ).restrictScalars K ∘ₗ deRhamTotalDiff K A +
    deRhamTotalDiff K A ∘ₗ (interiorContraction φ).restrictScalars K

lemma lieDeriv_apply (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A) :
    lieDeriv φ x =
      interiorContraction φ (deRhamTotalDiff K A x) +
        deRhamTotalDiff K A (interiorContraction φ x) := rfl

/-- Projection `Π_{φ, ω₀}` killing a 1-form `ω₀` with `φ(ω₀) = 1`:
`x ↦ x - ι(ω₀) * ι_φ(x)` on `DeRhamAlg K A`. -/
def projKer (φ : KaehlerDifferential K A →ₗ[A] A) (ω₀ : KaehlerDifferential K A) :
    DeRhamAlg K A →ₐ[A] DeRhamAlg K A :=
  ExteriorAlgebra.lift A
    ⟨{ toFun := fun ω => ExteriorAlgebra.ι A (ω - φ ω • ω₀)
       map_add' := fun u v => by simp [map_add, add_smul, sub_add_sub_comm]
       map_smul' := fun a u => by simp [map_smul, smul_sub, mul_smul] },
     fun ω => ExteriorAlgebra.ι_sq_zero _⟩

@[simp] lemma projKer_ι (φ : KaehlerDifferential K A →ₗ[A] A) (ω₀ ω : KaehlerDifferential K A) :
    projKer φ ω₀ (ExteriorAlgebra.ι A ω) = ExteriorAlgebra.ι A (ω - φ ω • ω₀) := by
  simp [projKer]

end InteriorContraction

section Poly3Basis

/-- Standard free basis `{dX₀, dX₁, dX₂}` of `Ω¹_{K[t₀,t₁,t₂]/K}`. -/
def poly3KaehlerBasis (K : Type u) [Field K] :
    Module.Basis (Fin 3) (MvPolynomial (Fin 3) K) (KaehlerDifferential K (MvPolynomial (Fin 3) K)) :=
  KaehlerDifferential.mvPolynomialBasis K (Fin 3)

lemma poly3KaehlerBasis_apply (K : Type u) [Field K] (k : Fin 3) :
    poly3KaehlerBasis K k = KaehlerDifferential.D K (MvPolynomial (Fin 3) K) (MvPolynomial.X k) :=
  KaehlerDifferential.mvPolynomialBasis_apply K (Fin 3) k

end Poly3Basis

/-! ### Part 4b: Affine Pole-Order Contracting Homotopy, `Gr_m` Acyclicity & Local `Tr_π` -/

section PoleOrderHomotopy

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
lemma zeta_cube {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  calc
    ζ ^ 3 = (ζ - 1) * (ζ ^ 2 + ζ + 1) + 1 := by ring
    _ = 1 := by rw [hζ]; ring

variable {A : Type u} [CommRing A] [Algebra K A] {h : A}

/-- Deck automorphism `ω_ζ` on `DeRhamAlg K (CubicExt h)`. -/
def deckDeRhamAlg (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    DeRhamAlg K (CubicExt h) →ₐ[K] DeRhamAlg K (CubicExt h) :=
  deRhamAlgMap (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom

/-- Deck chain automorphism `ω_ζ` on `deRhamComplex K (CubicExt h)`. -/
def deckDeRhamChain (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    KChainMap (deRhamComplex K (CubicExt h)) (deRhamComplex K (CubicExt h)) :=
  deRhamComplexMap (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)).toAlgHom

omit [CharZero K] in
lemma deckDeRhamAlg_smul (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h)
    (x : DeRhamAlg K (CubicExt h)) :
    deckDeRhamAlg ζ hζ (b • x) =
      CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b • deckDeRhamAlg ζ hζ x := by
  rw [Algebra.smul_def, map_mul, deckDeRhamAlg, deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom,
      ← Algebra.smul_def]

/-- `K`-linear eigenspace projector `e_μ = (1/3)(1 + μ² σ + μ σ²)` on `DeRhamAlg K (CubicExt h)`. -/
def deckProjAlg (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (μ : K) :
    DeRhamAlg K (CubicExt h) →ₗ[K] DeRhamAlg K (CubicExt h) where
  toFun x := (3 : K)⁻¹ • (x + μ ^ 2 • deckDeRhamAlg ζ hζ x +
    μ • deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x))
  map_add' x y := by simp only [map_add, smul_add]; abel
  map_smul' k x := by
    simp only [map_smul, RingHom.id_apply, smul_add, smul_comm k]

/-- Basis-subset projection `projSubset b T : DeRhamAlg K R →ₐ[R] DeRhamAlg K R` keeping only the
basis differentials `{b i | i ∈ T}` and killing `{b i | i ∉ T}`. -/
def projSubset {R : Type u} [CommRing R] [Algebra K R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R (KaehlerDifferential K R)) (T : Finset ι) :
    DeRhamAlg K R →ₐ[R] DeRhamAlg K R :=
  ExteriorAlgebra.lift R
    ⟨{ toFun := fun ω => ExteriorAlgebra.ι R (∑ i ∈ T, b.coord i ω • b i)
       map_add' := fun u v => by
         simp only [map_add, add_smul, Finset.sum_add_distrib]
       map_smul' := fun r u => by
         simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] },
     fun ω => ExteriorAlgebra.ι_sq_zero _⟩

/-- Twisted differential `∇_{1/3}(ω) = dω + (1/3) (h⁻¹ dh) ∧ ω` on `Ω•_{A/K}` when `IsUnit h`. -/
def twistedDiff (hu : IsUnit h) (p : ℕ) :
    deRhamModule K A p →ₗ[K] deRhamModule K A (p + 1) where
  toFun ω :=
    ⟨deRhamTotalDiff K A ω.1 +
      (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * ω.1),
     by
       refine Submodule.add_mem _ (deRhamTotalDiff_mem_exteriorPower K A ω.2) ?_
       rw [← algebraMap_smul A (3 : K)⁻¹]
       refine Submodule.smul_mem _ _ ?_
       have h1 : (↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h) ∈
           ⋀[A]^1 (KaehlerDifferential K A) :=
         Submodule.smul_mem _ _ (by simp)
       have hmul := (deRhamWedge K A 1 p ⟨_, h1⟩ ω).2
       rw [deRhamWedge_coe, Nat.add_comm 1 p] at hmul
       exact hmul⟩
  map_add' x y := Subtype.ext (by
    change deRhamTotalDiff K A (x.1 + y.1) +
        (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * (x.1 + y.1)) =
      (deRhamTotalDiff K A x.1 +
        (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * x.1)) +
      (deRhamTotalDiff K A y.1 +
        (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * y.1))
    rw [map_add, mul_add, smul_add]; abel)
  map_smul' k x := Subtype.ext (by
    change deRhamTotalDiff K A (k • x.1) +
        (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * (k • x.1)) =
      k • (deRhamTotalDiff K A x.1 +
        (3 : K)⁻¹ • (((↑hu.unit⁻¹ : A) • ExteriorAlgebra.ι A (KaehlerDifferential.D K A h)) * x.1))
    rw [map_smul, mul_smul_comm, smul_comm (3 : K)⁻¹ k, smul_add])

/-- Forward `K`-linear pullback map `Ω^p_{A/K} →ₗ[K] Ω^p_{CubicExt h / K}[1]`. -/
def smoothTrFwd (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    deRhamModule K A p →ₗ[K]
      eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) 1 (Int.ofNat p) where
  toFun α :=
    let B := CubicExt h
    let f := CubicExt.ofBase (K := K) (h := h)
    let x : (deRhamComplex K B).obj (Int.ofNat p) := deRhamMap f p α
    ⟨x, (mem_eigenSubmodule_iff (deRhamComplex K B) (deckDeRhamChain ζ hζ) 1
        (Int.ofNat p) x).mpr (by
      rw [one_smul]
      apply Subtype.ext
      change ((deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom).comp
          (deRhamAlgMap f)) α.1 = deRhamAlgMap f α.1
      rw [← deRhamAlgMap_comp, CubicExt.deckAut_comp_ofBase])⟩
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' k x := Subtype.ext (map_smul _ k x)

/-- Forward `K`-linear twisted map `α ↦ u • ofBase α` into the `ζ`-eigenspace. -/
def etaleTwistedFwd (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    deRhamModule K A p →ₗ[K]
      eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) where
  toFun α :=
    let B := CubicExt h
    let f := CubicExt.ofBase (K := K) (h := h)
    let x : (deRhamComplex K B).obj (Int.ofNat p) := CubicExt.uElem (h := h) • deRhamMap f p α
    ⟨x, (mem_eigenSubmodule_iff (deRhamComplex K B) (deckDeRhamChain ζ hζ) ζ
        (Int.ofNat p) x).mpr (by
      apply Subtype.ext
      have hfix : deckDeRhamAlg ζ hζ (deRhamMap f p α).1 = (deRhamMap f p α).1 := by
        change ((deRhamAlgMap (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom).comp
            (deRhamAlgMap f)) α.1 = deRhamAlgMap f α.1
        rw [← deRhamAlgMap_comp, CubicExt.deckAut_comp_ofBase]
      change deckDeRhamAlg ζ hζ (CubicExt.uElem (h := h) • (deRhamMap f p α).1) =
        ζ • (CubicExt.uElem (h := h) • (deRhamMap f p α).1)
      rw [deckDeRhamAlg_smul, CubicExt.deckAut_uElem, hfix, smul_assoc])⟩
  map_add' x y := Subtype.ext (by
    change CubicExt.uElem (h := h) • deRhamMap (CubicExt.ofBase (K := K) (h := h)) p (x + y) =
      CubicExt.uElem (h := h) • deRhamMap (CubicExt.ofBase (K := K) (h := h)) p x +
        CubicExt.uElem (h := h) • deRhamMap (CubicExt.ofBase (K := K) (h := h)) p y
    rw [map_add, smul_add])
  map_smul' k x := Subtype.ext (by
    change CubicExt.uElem (h := h) • deRhamMap (CubicExt.ofBase (K := K) (h := h)) p (k • x) =
      k • (CubicExt.uElem (h := h) • deRhamMap (CubicExt.ofBase (K := K) (h := h)) p x)
    rw [map_smul, smul_comm])

end PoleOrderHomotopy

/-- Bundled Part 1 & Part 3 algebraic lemmas (`CubicExt`, `interiorContraction`, `lieDeriv`, `projKer`, `poly3KaehlerBasis_D`). -/
structure CyclicAlgebraProp : Prop where
  uElem_sq : ∀ {A : Type u} [CommRing A] {h : A}, (CubicExt.uElem (h := h)) ^ 2 = ⟨0, 0, 1⟩
  uElem_cube : ∀ {A : Type u} [CommRing A] {h : A},
    (CubicExt.uElem (h := h)) ^ 3 = -algebraMap A (CubicExt h) h
  uElem_cube_add_h : ∀ {A : Type u} [CommRing A] {h : A},
    (CubicExt.uElem (h := h)) ^ 3 + algebraMap A (CubicExt h) h = 0
  mk_eq_decomp : ∀ {A : Type u} [CommRing A] {h : A} (x : CubicExt h),
    x = algebraMap A (CubicExt h) x.p0 +
        algebraMap A (CubicExt h) x.p1 * CubicExt.uElem +
        algebraMap A (CubicExt h) x.p2 * CubicExt.uElem ^ 2
  ofBase_injective : ∀ {A : Type u} [CommRing A] {h : A},
    Function.Injective (algebraMap A (CubicExt h))
  isSMulRegular_ofBase : ∀ {A : Type u} [CommRing A] {h : A} {a : A},
    IsSMulRegular A a → IsSMulRegular (CubicExt h) (algebraMap A (CubicExt h) a)
  deckAut_comp_deckAut_comp_deckAut : ∀ {K : Type u} [CommRing K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 3 = 1),
    ((CubicExt.deckAut (K := K) (h := h) ζ hζ).toAlgHom.comp
      ((CubicExt.deckAut (K := K) (h := h) ζ hζ).toAlgHom.comp
        (CubicExt.deckAut (K := K) (h := h) ζ hζ).toAlgHom)) = AlgHom.id K (CubicExt h)
  map_comp_deckAut : ∀ {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A]
    {h : A} {B : Type u} [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (ζ : K) (hζ : ζ ^ 3 = 1),
    (CubicExt.map (h := h) f).comp (CubicExt.deckAut ζ hζ).toAlgHom =
      (CubicExt.deckAut ζ hζ).toAlgHom.comp (CubicExt.map (h := h) f)
  isLocalization_map_of_isLocalization : ∀ {K : Type u} [CommRing K] {A : Type u}
    [CommRing A] [Algebra K A] {h : A} {B : Type u} [CommRing B] [Algebra K B]
    (M : Submonoid A) (f : A →ₐ[K] B),
    letI : Algebra A B := f.toRingHom.toAlgebra
    letI : Algebra (CubicExt h) (CubicExt (f h)) := (CubicExt.map (h := h) f).toRingHom.toAlgebra
    IsLocalization M B →
      IsLocalization (M.map (CubicExt.ofBase (K := K) (h := h)).toRingHom) (CubicExt (f h))
  interiorContraction_mul : ∀ {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (x y : DeRhamAlg K A),
    interiorContraction φ (x * y) =
      interiorContraction φ x * y + deRhamParity K A x * interiorContraction φ y
  interiorContraction_parity : ∀ {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A),
    interiorContraction φ (deRhamParity K A x) = -deRhamParity K A (interiorContraction φ x)
  interiorContraction_comp_self : ∀ {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (x : DeRhamAlg K A),
    interiorContraction φ (interiorContraction φ x) = 0
  interiorContraction_mem_exteriorPower_zero : ∀ {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) {x : DeRhamAlg K A},
    x ∈ ⋀[A]^0 (KaehlerDifferential K A) → interiorContraction φ x = 0
  interiorContraction_mem_exteriorPower : ∀ {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) {p : ℕ} {x : DeRhamAlg K A},
    x ∈ ⋀[A]^(p + 1) (KaehlerDifferential K A) →
      interiorContraction φ x ∈ ⋀[A]^p (KaehlerDifferential K A)
  lieDeriv_algebraMap : ∀ {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (a : A),
    lieDeriv φ (algebraMap A (DeRhamAlg K A) a) =
      algebraMap A (DeRhamAlg K A) (φ (KaehlerDifferential.D K A a))
  lieDeriv_ι_D : ∀ {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (a : A),
    lieDeriv φ (ExteriorAlgebra.ι A (KaehlerDifferential.D K A a)) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (φ (KaehlerDifferential.D K A a)))
  lieDeriv_mul : ∀ {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (x y : DeRhamAlg K A),
    lieDeriv φ (x * y) = lieDeriv φ x * y + x * lieDeriv φ y
  projKer_add_wedge_contraction : ∀ {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (ω₀ : KaehlerDifferential K A) (x : DeRhamAlg K A),
    projKer φ ω₀ x + ExteriorAlgebra.ι A ω₀ * interiorContraction φ x = x
  interiorContraction_projKer : ∀ {K : Type u} [CommRing K] {A : Type v} [CommRing A] [Algebra K A]
    (φ : KaehlerDifferential K A →ₗ[A] A) (ω₀ : KaehlerDifferential K A),
    φ ω₀ = 1 → ∀ x : DeRhamAlg K A, interiorContraction φ (projKer φ ω₀ x) = 0
  poly3KaehlerBasis_D : ∀ (K : Type u) [Field K] (p : MvPolynomial (Fin 3) K),
    KaehlerDifferential.D K (MvPolynomial (Fin 3) K) p =
      ∑ k : Fin 3, MvPolynomial.pderiv k p •
        KaehlerDifferential.D K (MvPolynomial (Fin 3) K) (MvPolynomial.X k)

/-- Bundled Part 4b deck-action, `projSubset`, and basis-injectivity lemmas (`u`-polymorphic). -/
structure CyclicDeckProp : Prop where
  zeta_ne_one : ∀ {K : Type u} [Field K] [CharZero K] {ζ : K}, ζ ^ 2 + ζ + 1 = 0 → ζ ≠ 1
  one_sub_three_mul_ne_zero : ∀ {K : Type u} [Field K] [CharZero K] (m : ℕ), (1 - 3 * (m : K)) ≠ 0
  D_ofBase_h : ∀ {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A] {h : A},
    KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) h) =
      -((3 : CubicExt h) * CubicExt.uElem ^ 2) •
        KaehlerDifferential.D K (CubicExt h) CubicExt.uElem
  exteriorPower_basis_induction : ∀ {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M]
    [Module R M] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (p : ℕ)
    (P : ExteriorAlgebra R M → Prop),
    P 0 → (∀ x y, P x → P y → P (x + y)) →
    (∀ (r : R) (x : ExteriorAlgebra R M), P x → P (r • x)) →
    (∀ (idx : Fin p → ι), P (ExteriorAlgebra.ιMulti R p (b ∘ idx))) →
    ∀ {x : ExteriorAlgebra R M}, x ∈ ⋀[R]^p M → P x
  exteriorPower_basis_add_induction : ∀ {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M]
    [Module R M] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (p : ℕ)
    (P : ExteriorAlgebra R M → Prop),
    P 0 → (∀ x y, P x → P y → P (x + y)) →
    (∀ (r : R) (idx : Fin p → ι), P (r • ExteriorAlgebra.ιMulti R p (b ∘ idx))) →
    ∀ {x : ExteriorAlgebra R M}, x ∈ ⋀[R]^p M → P x
  deckDeRhamAlg_cube : ∀ {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (x : DeRhamAlg K (CubicExt h)),
    deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ (deckDeRhamAlg ζ hζ x)) = x
  deckDeRhamChain_cube : ∀ {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0),
    (deckDeRhamChain (A := A) (h := h) ζ hζ).comp
      ((deckDeRhamChain (A := A) (h := h) ζ hζ).comp
        (deckDeRhamChain (A := A) (h := h) ζ hζ)) = KChainMap.id _
  deckDeRhamAlg_parity : ∀ {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (x : DeRhamAlg K (CubicExt h)),
    deckDeRhamAlg ζ hζ (deRhamParity K (CubicExt h) x) =
      deRhamParity K (CubicExt h) (deckDeRhamAlg ζ hζ x)
  deckDeRhamAlg_du : ∀ {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0),
    deckDeRhamAlg (h := h) ζ hζ
      (ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)) =
      ζ • ExteriorAlgebra.ι (CubicExt h) (KaehlerDifferential.D K (CubicExt h) CubicExt.uElem)
  deckDeRhamAlg_D_ofBase : ∀ {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (a : A),
    deckDeRhamAlg (h := h) ζ hζ
      (ExteriorAlgebra.ι (CubicExt h)
        (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) a))) =
      ExteriorAlgebra.ι (CubicExt h)
        (KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) a))
  deckProjAlg_smul_ofBase : ∀ {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (μ : K) (a : A)
    (x : DeRhamAlg K (CubicExt h)),
    deckProjAlg ζ hζ μ (CubicExt.ofBase (K := K) (h := h) a • x) =
      CubicExt.ofBase (K := K) (h := h) a • deckProjAlg ζ hζ μ x
  deckProjAlg_of_eq : ∀ {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) {μ : K}, μ ^ 3 = 1 →
    ∀ {x : DeRhamAlg K (CubicExt h)}, deckDeRhamAlg ζ hζ x = μ • x → deckProjAlg ζ hζ μ x = x
  deckProjAlg_eigen : ∀ {K : Type u} [Field K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) {μ : K}, μ ^ 3 = 1 →
    ∀ (x : DeRhamAlg K (CubicExt h)), deckDeRhamAlg ζ hζ (deckProjAlg ζ hζ μ x) = μ • deckProjAlg ζ hζ μ x
  deckProj_coeff_zeta : ∀ {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h),
    (3 : K)⁻¹ • (b + ζ ^ 2 • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b +
      ζ • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)
        (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b)) = ⟨0, b.p1, 0⟩
  deckProj_coeff_one : ∀ {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h),
    (3 : K)⁻¹ • (b + CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b +
      CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)
        (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b)) = ⟨b.p0, 0, 0⟩
  deckProj_coeff_zetaSq : ∀ {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h),
    (3 : K)⁻¹ • (b + ζ • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b +
      ζ ^ 2 • CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ)
        (CubicExt.deckAut (K := K) (h := h) ζ (zeta_cube hζ) b)) = ⟨0, 0, b.p2⟩
  deckProjAlg_smul_of_fix : ∀ {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h)
    {w : DeRhamAlg K (CubicExt h)}, deckDeRhamAlg ζ hζ w = w →
    deckProjAlg ζ hζ ζ (b • w) = (⟨0, b.p1, 0⟩ : CubicExt h) • w ∧
    deckProjAlg ζ hζ 1 (b • w) = (⟨b.p0, 0, 0⟩ : CubicExt h) • w
  deckProjAlg_smul_of_zeta : ∀ {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (b : CubicExt h)
    {w : DeRhamAlg K (CubicExt h)}, deckDeRhamAlg ζ hζ w = ζ • w →
    deckProjAlg ζ hζ ζ (b • w) = (⟨b.p0, 0, 0⟩ : CubicExt h) • w ∧
    deckProjAlg ζ hζ 1 (b • w) = (⟨0, 0, b.p2⟩ : CubicExt h) • w
  deRhamAlgMap_ιMulti : ∀ {K : Type u} [Field K] {R S : Type u} [CommRing R]
    [CommRing S] [Algebra K R] [Algebra K S] (g : R →ₐ[K] S) (p : ℕ)
    (v : Fin p → KaehlerDifferential K R),
    deRhamAlgMap g (ExteriorAlgebra.ιMulti R p v) = ExteriorAlgebra.ιMulti S p (fun k => kaehlerMap g (v k))
  projSubset_ι : ∀ {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R))
    (T : Finset ι) (ω : KaehlerDifferential K R),
    projSubset b T (ExteriorAlgebra.ι R ω) =
      ExteriorAlgebra.ι R (∑ i ∈ T, b.coord i ω • b i)
  projSubset_univ : ∀ {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R))
    (x : DeRhamAlg K R), projSubset b Finset.univ x = x
  projSubset_empty : ∀ {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R (KaehlerDifferential K R))
    (x : DeRhamAlg K R), ∃ r : R, projSubset b ∅ x = algebraMap R (DeRhamAlg K R) r
  projKer_comp_projSubset_insert : ∀ {K : Type u} [Field K] {R : Type u} [CommRing R]
    [Algebra K R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R (KaehlerDifferential K R)) {i : ι} {T : Finset ι}, i ∉ T →
    ∀ x : DeRhamAlg K R, projKer (b.coord i) (b i) (projSubset b (insert i T) x) = projSubset b T x
  projSubset_interiorContraction_insert : ∀ {K : Type u} [Field K] {R : Type u}
    [CommRing R] [Algebra K R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R (KaehlerDifferential K R)) {i : ι} {T : Finset ι}, i ∉ T →
    ∀ x : DeRhamAlg K R,
      projSubset b T (interiorContraction (b.coord i) (projSubset b (insert i T) x)) =
        interiorContraction (b.coord i) (projSubset b (insert i T) x)
  deRhamAlgMap_injective_of_basis : ∀ {K : Type u} [Field K] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] {ι : Type} [Fintype ι] [DecidableEq ι]
    (bR : Module.Basis ι R (KaehlerDifferential K R))
    (bS : Module.Basis ι S (KaehlerDifferential K S))
    (g : R →ₐ[K] S), Function.Injective g → (∀ i : ι, kaehlerMap g (bR i) = bS i) →
    Function.Injective (deRhamAlgMap g)

/-- Bundled Part 4d étale cyclic-cover theorems (`formallyEtale`, `etale_tr`, `twistedDiff_comp_eq_zero`, `etale_twisted`). -/
structure CyclicEtaleProp : Prop where
  formallyEtale_of_isUnit : ∀ {A : Type u} [CommRing A] {h : A},
    IsUnit (3 : A) → IsUnit h → Algebra.FormallyEtale A (CubicExt h)
  etaleTrFwd_bijective : ∀ {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (_hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ),
    Function.Bijective (smoothTrFwd (K := K) (A := A) (h := h) ζ hζ p)
  D_uElem_eq_of_isUnit : ∀ {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (hu : IsUnit h),
    KaehlerDifferential.D K (CubicExt h) (CubicExt.uElem (h := h)) =
      (3 : K)⁻¹ • (CubicExt.uElem (h := h) * CubicExt.ofBase (K := K) (h := h) (↑hu.unit⁻¹ : A)) •
        KaehlerDifferential.D K (CubicExt h) (CubicExt.ofBase (K := K) (h := h) h)
  twistedDiff_comp_eq_zero : ∀ {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (hu : IsUnit h) (p : ℕ),
    (twistedDiff (K := K) hu (p + 1)).comp (twistedDiff (K := K) hu p) = 0
  etaleTwistedFwd_bijective : ∀ {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (_hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ),
    Function.Bijective (etaleTwistedFwd (K := K) (A := A) (h := h) ζ hζ p)
  etaleTwistedFwd_comm : ∀ {K : Type u} [Field K] [CharZero K] {A : Type u} [CommRing A]
    [Algebra K A] {h : A} (hu : IsUnit h) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ),
    ((eigenComplex (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) ζ).d (Int.ofNat p)).comp
        (etaleTwistedFwd (K := K) (A := A) (h := h) ζ hζ p) =
      (etaleTwistedFwd (K := K) (A := A) (h := h) ζ hζ (p + 1)).comp (twistedDiff (K := K) hu p)

end FptCyclicHomotopy


