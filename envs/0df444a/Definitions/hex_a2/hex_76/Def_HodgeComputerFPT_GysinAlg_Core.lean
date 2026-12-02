-- Prove2me | Definitions.hex_a2.hex_76.Def_HodgeComputerFPT_GysinAlg_Core
-- name    : HodgeComputerFPT_GysinAlg_Core
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:16:20.35526+00:00
-- url     : https://prove2.me/theorems/a276248e-59fd-54f0-ab3b-673510ca9c31
-- title:
--   # Part 2: The 10 Explicit 2-Forms `a_{ijk}` and 2 Explicit 3-Forms `b_{23}, b_{04}` -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinAlg_Core` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinAlg.lean

import Definitions.hex_ac.hex_27.Def_HodgeComputerFormal_CechDeRham_OperationsAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u v

section BasicDA

variable {K : Type u} [CommRing K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- Shorthand for the 1-form `d(a) ∈ DeRhamAlg K A`. -/
def dA (a : A) : DeRhamAlg K A :=
  ExteriorAlgebra.ι A (KaehlerDifferential.D K A a)

lemma dA_mem_one (a : A) : dA (K := K) a ∈ ⋀[A]^1 (KaehlerDifferential K A) := by
  simp [dA]

lemma dA_add (a b : A) : dA (K := K) (a + b) = dA a + dA b := by
  simp [dA, map_add]

lemma dA_neg (a : A) : dA (K := K) (-a) = -dA a := by
  simp [dA, map_neg]

lemma dA_sub (a b : A) : dA (K := K) (a - b) = dA a - dA b := by
  simp [dA, map_sub]

lemma dA_zero : dA (K := K) (0 : A) = 0 := by
  simp [dA]

lemma dA_one : dA (K := K) (1 : A) = 0 := by
  simp [dA]

lemma dA_algebraMap (c : K) : dA (K := K) (algebraMap K A c) = 0 := by
  simp [dA, Derivation.map_algebraMap]

lemma dA_mul (a b : A) : dA (K := K) (a * b) = a • dA b + b • dA a := by
  simp [dA, Derivation.leibniz, map_add, map_smul]

lemma dA_pow (a : A) (n : ℕ) : dA (K := K) (a ^ n) = (n : A) • (a ^ (n - 1) • dA a) := by
  induction n with
  | zero => simp [dA_one]
  | succ k ih =>
    rw [pow_succ, dA_mul, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      rw [pow_succ]
      ring

lemma dA_inv_unit (u : Aˣ) :
    dA (K := K) (u⁻¹ : Aˣ).1 = -((u⁻¹ : Aˣ).1 ^ 2) • dA (K := K) u.1 := by
  have h1 : dA (K := K) (u.1 * (u⁻¹ : Aˣ).1) = 0 := by
    rw [Units.mul_inv, dA_one]
  rw [dA_mul] at h1
  have h2 : u.1 • dA (K := K) (u⁻¹ : Aˣ).1 = -(u⁻¹ : Aˣ).1 • dA (K := K) u.1 := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h1
  have h3 := congrArg ((u⁻¹ : Aˣ).1 • ·) h2
  rw [smul_smul, Units.inv_mul, one_smul, smul_smul] at h3
  rw [h3]
  congr 1
  rw [pow_two]; ring

lemma dA_sq (a : A) : dA (K := K) a * dA a = 0 :=
  ExteriorAlgebra.ι_sq_zero _

lemma dA_anticomm (a b : A) : dA (K := K) a * dA b = -(dA b * dA a) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

lemma deRhamTotalDiff_dA (a : A) : deRhamTotalDiff K A (dA (K := K) a) = 0 :=
  deRhamTotalDiff_ι_D K A a

lemma deRhamTotalDiff_smul (a : A) (x : DeRhamAlg K A) :
    deRhamTotalDiff K A (a • x) = dA a * x + a • deRhamTotalDiff K A x := by
  rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes,
      ← Algebra.smul_def]
  rfl

lemma deRhamTotalDiff_ι_mul (v : KaehlerDifferential K A) (y : DeRhamAlg K A) :
    deRhamTotalDiff K A (ExteriorAlgebra.ι A v * y) =
      deRhamTotalDiff K A (ExteriorAlgebra.ι A v) * y -
        ExteriorAlgebra.ι A v * deRhamTotalDiff K A y := by
  rw [deRhamTotalDiff_mul, deRhamParity_ι, neg_mul, sub_eq_add_neg]

lemma deRhamAlgMap_dA {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (a : A) :
    deRhamAlgMap φ (dA (K := K) a) = dA (K := K) (φ a) := by
  rw [dA, deRhamAlgMap_ι, kaehlerMap_D]
  rfl

lemma deRhamAlgMap_smul_A {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (a : A) (x : DeRhamAlg K A) :
    deRhamAlgMap φ (a • x) = φ a • deRhamAlgMap φ x := by
  rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def]

lemma isUnit_mul_inv {a : A} (ua : IsUnit a) : a * ua.unit⁻¹.1 = 1 :=
  ua.mul_val_inv

lemma isUnit_inv_mul {a : A} (ua : IsUnit a) : ua.unit⁻¹.1 * a = 1 :=
  ua.val_inv_mul

lemma isUnit_algMap_inv {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    {a : A} (ua : IsUnit a) :
    φ ua.unit⁻¹.1 = (ua.map φ.toRingHom).unit⁻¹.1 := by
  apply (ua.map φ.toRingHom).mul_left_cancel
  change φ a * φ ua.unit⁻¹.1 = (ua.map φ.toRingHom).unit.1 * (ua.map φ.toRingHom).unit⁻¹.1
  rw [← map_mul, isUnit_mul_inv ua, map_one, Units.mul_inv]

lemma isUnit_scale_inv {a : A} (ua : IsUnit a) (L : Aˣ) (m : ℕ) :
    ((L.isUnit.pow m).mul ua).unit⁻¹.1 = (L⁻¹ : Aˣ).1 ^ m * ua.unit⁻¹.1 := by
  apply ((L.isUnit.pow m).mul ua).mul_left_cancel
  calc
    (L.1 ^ m * a) * ((L.isUnit.pow m).mul ua).unit⁻¹.1 = 1 :=
      isUnit_mul_inv ((L.isUnit.pow m).mul ua)
    _ = (L.1 * (L⁻¹ : Aˣ).1) ^ m * (a * ua.unit⁻¹.1) := by
      rw [Units.mul_inv, isUnit_mul_inv ua, one_pow, mul_one]
    _ = (L.1 ^ m * a) * ((L⁻¹ : Aˣ).1 ^ m * ua.unit⁻¹.1) := by
      rw [mul_pow]; ring

lemma ι_anticomm (u v : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A u * ExteriorAlgebra.ι A v =
      -(ExteriorAlgebra.ι A v * ExteriorAlgebra.ι A u) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)

lemma ι_cyclic (u v w : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A u * ExteriorAlgebra.ι A v * ExteriorAlgebra.ι A w =
      ExteriorAlgebra.ι A w * ExteriorAlgebra.ι A u * ExteriorAlgebra.ι A v := by
  rw [mul_assoc, ι_anticomm v w, mul_neg, ← mul_assoc, ι_anticomm u w, neg_mul, neg_neg]

end BasicDA

section CovariantCalculus

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- Covariant Kähler 1-form of an element `x : A` of integer weight `m : ℤ` relative to a
weight-4 unit `f₄ : A`: `D_{f₄}(x) := D(x) - (m / 4) (x / f₄) D(f₄) ∈ Ω¹_{A/K}`. -/
def covDer1 (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) : KaehlerDifferential K A :=
  KaehlerDifferential.D K A x -
    ((m : K) / 4) • ((x * u4.unit⁻¹.1) • KaehlerDifferential.D K A f4)

/-- Covariant exterior 1-form in `DeRhamAlg K A`: `ι(covDer1 f₄ u₄ m x)`. -/
def covDer (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) : DeRhamAlg K A :=
  ExteriorAlgebra.ι A (covDer1 (K := K) f4 u4 m x)

lemma covDer_eq (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    covDer (K := K) f4 u4 m x =
      dA x - ((m : K) / 4) • ((x * u4.unit⁻¹.1) • dA f4) := by
  unfold covDer covDer1 dA
  rw [map_sub, ← algebraMap_smul A ((m : K) / 4), map_smul, map_smul, algebraMap_smul]

lemma covDer_mem_one (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    covDer (K := K) f4 u4 m x ∈ ⋀[A]^1 (KaehlerDifferential K A) := by
  simp [covDer]

lemma covDer_mul_self (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    covDer (K := K) f4 u4 m x * covDer (K := K) f4 u4 m x = 0 :=
  ExteriorAlgebra.ι_sq_zero _

lemma covDer_anticomm (f4 : A) (u4 : IsUnit f4) (m n : ℤ) (x y : A) :
    covDer (K := K) f4 u4 m x * covDer (K := K) f4 u4 n y =
      -(covDer (K := K) f4 u4 n y * covDer (K := K) f4 u4 m x) :=
  ι_anticomm _ _

lemma covDer_anticomm_dA (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x y : A) :
    covDer (K := K) f4 u4 m x * dA (K := K) y = -(dA (K := K) y * covDer (K := K) f4 u4 m x) :=
  ι_anticomm _ _

lemma covDer_cyclic (f4 : A) (u4 : IsUnit f4) (a b c : ℤ) (x y z : A) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c z =
      covDer (K := K) f4 u4 c z * covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y :=
  ι_cyclic _ _ _

lemma covDer_add (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x y : A) :
    covDer (K := K) f4 u4 m (x + y) = covDer f4 u4 m x + covDer f4 u4 m y := by
  simp only [covDer_eq, dA_add, add_mul, add_smul, smul_add]
  abel

lemma covDer_neg (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    covDer (K := K) f4 u4 m (-x) = -covDer f4 u4 m x := by
  simp only [covDer_eq, dA_neg, neg_mul, neg_smul, smul_neg]
  abel

lemma covDer_zero (f4 : A) (u4 : IsUnit f4) (m : ℤ) :
    covDer (K := K) f4 u4 m 0 = 0 := by
  simp [covDer_eq, dA_zero]

lemma covDer_one (f4 : A) (u4 : IsUnit f4) :
    covDer (K := K) f4 u4 0 1 = 0 := by
  simp [covDer_eq, dA_one]

lemma dA_eq_covDer_add (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    dA (K := K) x = covDer f4 u4 m x + ((m : K) / 4) • ((x * u4.unit⁻¹.1) • dA f4) := by
  simp [covDer_eq]

lemma covDer_mul (f4 : A) (u4 : IsUnit f4) (m n : ℤ) (x y : A) :
    covDer (K := K) f4 u4 (m + n) (x * y) =
      x • covDer f4 u4 n y + y • covDer f4 u4 m x := by
  simp only [covDer_eq, dA_mul, smul_sub, Int.cast_add, add_div, add_smul]
  have h1 : x • (((n : K) / 4) • ((y * u4.unit⁻¹.1) • dA (K := K) f4)) =
      ((n : K) / 4) • ((x * y * u4.unit⁻¹.1) • dA (K := K) f4) := by
    rw [smul_comm, smul_smul, mul_assoc]
  have h2 : y • (((m : K) / 4) • ((x * u4.unit⁻¹.1) • dA (K := K) f4)) =
      ((m : K) / 4) • ((x * y * u4.unit⁻¹.1) • dA (K := K) f4) := by
    rw [smul_comm, smul_smul]; congr 2; ring
  rw [h1, h2]
  abel

lemma covDer_inv (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) (ux : IsUnit x) :
    covDer (K := K) f4 u4 (-m) ux.unit⁻¹.1 =
      -(ux.unit⁻¹.1 ^ 2) • covDer f4 u4 m x := by
  have h1 : covDer (K := K) f4 u4 (m + -m) (x * ux.unit⁻¹.1) = 0 := by
    rw [add_neg_cancel, isUnit_mul_inv ux, covDer_one]
  rw [covDer_mul] at h1
  have h2 : x • covDer (K := K) f4 u4 (-m) ux.unit⁻¹.1 =
      -(ux.unit⁻¹.1 • covDer f4 u4 m x) := eq_neg_of_add_eq_zero_left h1
  have h3 := congrArg (ux.unit⁻¹.1 • ·) h2
  rw [smul_smul, isUnit_inv_mul ux, one_smul, smul_neg, smul_smul, ← pow_two, ← neg_smul] at h3
  exact h3

lemma covDer_inv_sq (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) (ux : IsUnit x) :
    covDer (K := K) f4 u4 (-(2 * m)) (ux.unit⁻¹.1 ^ 2) =
      -((2 : K) • ((ux.unit⁻¹.1 ^ 3) • covDer f4 u4 m x)) := by
  have h2m : -(2 * m) = -m + -m := by omega
  rw [h2m, pow_two, covDer_mul, covDer_inv f4 u4 m x ux, neg_smul, smul_neg, smul_smul,
      ← pow_succ', ← neg_add, two_smul]

lemma covDer_map {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    deRhamAlgMap φ (covDer (K := K) f4 u4 m x) =
      covDer (K := K) (φ f4) (u4.map φ.toRingHom) m (φ x) := by
  simp only [covDer_eq, map_sub, map_smul, deRhamAlgMap_dA, deRhamAlgMap_smul_A, map_mul,
    isUnit_algMap_inv φ u4]

lemma deRhamTotalDiff_covDer (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    deRhamTotalDiff K A (covDer (K := K) f4 u4 m x) =
      ((m : K) / 4) • (u4.unit⁻¹.1 • (dA f4 * covDer (K := K) f4 u4 m x)) := by
  have h0 : deRhamTotalDiff K A (covDer (K := K) f4 u4 m x) =
      -((m : K) / 4) • (u4.unit⁻¹.1 • (dA x * dA f4)) := by
    simp only [covDer_eq, map_sub, map_smul, deRhamTotalDiff_dA, zero_sub, deRhamTotalDiff_smul,
        smul_zero, add_zero, dA_mul, dA_inv_unit]
    rw [u4.unit_spec, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, dA_sq,
        smul_zero, smul_zero, zero_add, neg_smul]
  have h1 : dA (K := K) f4 * covDer (K := K) f4 u4 m x = -(dA x * dA f4) := by
    simp only [covDer_eq, mul_sub, mul_smul_comm]
    rw [dA_sq, smul_zero, smul_zero, sub_zero, dA_anticomm]
  rw [h0, h1, smul_neg, smul_neg, neg_smul]

lemma deRhamTotalDiff_covDer_mul (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) (y : DeRhamAlg K A) :
    deRhamTotalDiff K A (covDer (K := K) f4 u4 m x * y) =
      deRhamTotalDiff K A (covDer (K := K) f4 u4 m x) * y -
        covDer (K := K) f4 u4 m x * deRhamTotalDiff K A y :=
  deRhamTotalDiff_ι_mul _ _

lemma covDer_totDiff_mul₂ (f4 : A) (u4 : IsUnit f4) (m a b : ℤ) (hwt : m + a + b = 0)
    (g x y : A) :
    deRhamTotalDiff K A (g • (covDer (K := K) f4 u4 a x * covDer f4 u4 b y)) =
      covDer (K := K) f4 u4 m g * covDer f4 u4 a x * covDer f4 u4 b y := by
  rw [deRhamTotalDiff_smul, deRhamTotalDiff_covDer_mul,
      deRhamTotalDiff_covDer, deRhamTotalDiff_covDer]
  have hanticomm : covDer (K := K) f4 u4 a x * (dA f4 * covDer f4 u4 b y) =
      -(dA f4 * (covDer f4 u4 a x * covDer f4 u4 b y)) := by
    rw [← mul_assoc, covDer_anticomm_dA, neg_mul, mul_assoc]
  rw [mul_smul_comm, mul_smul_comm, hanticomm, smul_neg, smul_neg, sub_neg_eq_add,
      smul_mul_assoc, smul_mul_assoc, mul_assoc (dA f4), smul_add,
      smul_comm g ((a : K) / 4), smul_comm g ((b : K) / 4), smul_smul]
  rw [dA_eq_covDer_add f4 u4 m g, add_mul, smul_mul_assoc, smul_mul_assoc, add_assoc]
  set Z := (g * u4.unit⁻¹.1) • (dA (K := K) f4 * (covDer (K := K) f4 u4 a x * covDer f4 u4 b y))
  have hsum : ((m : K) / 4) • Z + (((a : K) / 4) • Z + ((b : K) / 4) • Z) = 0 := by
    rw [← add_smul, ← add_smul]
    have hK : (m : K) + (a : K) + (b : K) = 0 := by
      have h1 : ((m + a + b : ℤ) : K) = 0 := by rw [hwt, Int.cast_zero]
      simpa only [Int.cast_add] using h1
    have hc : ((m : K) / 4) + (((a : K) / 4) + ((b : K) / 4)) = 0 := by
      rw [← add_div, ← add_div, ← add_assoc, hK, zero_div]
    rw [hc, zero_smul]
  rw [hsum, add_zero, mul_assoc]

lemma covDer_totDiff_mul₃ (f4 : A) (u4 : IsUnit f4) (m a b c : ℤ) (hwt : m + a + b + c = 0)
    (g x y z : A) :
    deRhamTotalDiff K A
        (g • (covDer (K := K) f4 u4 a x * covDer f4 u4 b y * covDer f4 u4 c z)) =
      covDer (K := K) f4 u4 m g *
        covDer f4 u4 a x * covDer f4 u4 b y * covDer f4 u4 c z := by
  have hx := covDer_mem_one (K := K) f4 u4 a x
  have hy := covDer_mem_one (K := K) f4 u4 b y
  have hxy : covDer (K := K) f4 u4 a x * covDer f4 u4 b y ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
    SetLike.GradedMul.mul_mem hx hy
  have hpar2 : deRhamParity K A (covDer (K := K) f4 u4 a x * covDer f4 u4 b y) =
      covDer f4 u4 a x * covDer f4 u4 b y := by
    rw [deRhamParity_mem_exteriorPower K A hxy]; simp
  rw [deRhamTotalDiff_smul, deRhamTotalDiff_mul, hpar2, deRhamTotalDiff_covDer_mul,
      deRhamTotalDiff_covDer, deRhamTotalDiff_covDer, deRhamTotalDiff_covDer]
  have h1 : covDer (K := K) f4 u4 a x * (dA f4 * covDer f4 u4 b y) =
      -(dA f4 * (covDer f4 u4 a x * covDer f4 u4 b y)) := by
    rw [← mul_assoc, covDer_anticomm_dA, neg_mul, mul_assoc]
  have h2 : covDer (K := K) f4 u4 a x * covDer f4 u4 b y * (dA f4 * covDer f4 u4 c z) =
      dA f4 * (covDer f4 u4 a x * covDer f4 u4 b y * covDer f4 u4 c z) := by
    have hc2 : covDer (K := K) f4 u4 a x * covDer f4 u4 b y * dA f4 =
        dA f4 * (covDer f4 u4 a x * covDer f4 u4 b y) := by
      have hp := deRhamParity_mul_ι_comm K A (covDer f4 u4 a x * covDer f4 u4 b y)
        (KaehlerDifferential.D K A f4)
      rw [hpar2] at hp
      exact hp
    rw [← mul_assoc, hc2, mul_assoc]
  rw [mul_smul_comm, mul_smul_comm, h1, smul_neg, smul_neg, sub_neg_eq_add,
      add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, h2,
      mul_assoc (dA f4), mul_assoc (dA f4),
      smul_add, smul_add,
      smul_comm g ((a : K) / 4), smul_comm g ((b : K) / 4), smul_comm g ((c : K) / 4),
      smul_smul]
  rw [dA_eq_covDer_add f4 u4 m g, add_mul, smul_mul_assoc, smul_mul_assoc, add_assoc]
  set Z := (g * u4.unit⁻¹.1) •
    (dA (K := K) f4 * (covDer (K := K) f4 u4 a x * covDer f4 u4 b y * covDer f4 u4 c z))
  have hsum : ((m : K) / 4) • Z + ((((a : K) / 4) • Z + ((b : K) / 4) • Z) + ((c : K) / 4) • Z) = 0 := by
    rw [← add_smul, ← add_smul, ← add_smul]
    have hK : (m : K) + (a : K) + (b : K) + (c : K) = 0 := by
      have h1 : ((m + a + b + c : ℤ) : K) = 0 := by rw [hwt, Int.cast_zero]
      simpa only [Int.cast_add] using h1
    have hc : ((m : K) / 4) + ((((a : K) / 4) + ((b : K) / 4)) + ((c : K) / 4)) = 0 := by
      rw [← add_div, ← add_div, ← add_div]
      have : (m : K) + ((a : K) + (b : K) + (c : K)) = 0 := by
        rw [← add_assoc, ← add_assoc, hK]
      rw [this, zero_div]
    rw [hc, zero_smul]
  rw [hsum, add_zero, ← mul_assoc, ← mul_assoc]

section CharZeroCovDer

variable [CharZero K]

lemma covDer_self (f4 : A) (u4 : IsUnit f4) :
    covDer (K := K) f4 u4 4 f4 = 0 := by
  simp [covDer_eq, isUnit_mul_inv u4]

lemma covDer_scale (f4 : A) (u4 : IsUnit f4) (m : ℕ) (x : A) (L : Aˣ) :
    covDer (K := K) (L.1 ^ 4 * f4) ((L.isUnit.pow 4).mul u4) (m : ℤ) (L.1 ^ m * x) =
      L.1 ^ m • covDer (K := K) f4 u4 (m : ℤ) x := by
  have huinv : ((L.isUnit.pow 4).mul u4).unit⁻¹.1 = (L⁻¹ : Aˣ).1 ^ 4 * u4.unit⁻¹.1 :=
    isUnit_scale_inv u4 L 4
  simp only [covDer_eq, huinv, dA_mul, dA_pow, Int.cast_natCast]
  have h1 : (L.1 ^ m * x * ((L⁻¹ : Aˣ).1 ^ 4 * u4.unit⁻¹.1)) • (L.1 ^ 4 • dA (K := K) f4) =
      (L.1 ^ m * (x * u4.unit⁻¹.1)) • dA (K := K) f4 := by
    rw [smul_smul]
    congr 1
    calc
      L.1 ^ m * x * ((L⁻¹ : Aˣ).1 ^ 4 * u4.unit⁻¹.1) * L.1 ^ 4
        = L.1 ^ m * (x * u4.unit⁻¹.1) * (L.1 * (L⁻¹ : Aˣ).1) ^ 4 := by rw [mul_pow]; ring
      _ = L.1 ^ m * (x * u4.unit⁻¹.1) := by rw [Units.mul_inv, one_pow, mul_one]
  have h2 : ((m : K) / 4) • ((L.1 ^ m * x * ((L⁻¹ : Aˣ).1 ^ 4 * u4.unit⁻¹.1)) •
      (f4 • ((4 : A) • (L.1 ^ 3 • dA (K := K) L.1)))) =
      x • ((m : A) • (L.1 ^ (m - 1) • dA (K := K) L.1)) := by
    rw [smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, ← algebraMap_smul A ((m : K) / 4),
        smul_smul]
    congr 1
    cases m with
    | zero => simp
    | succ k =>
      have h4 : algebraMap K A (((k + 1 : ℕ) : K) / 4) * (4 : A) = ((k + 1 : ℕ) : A) := by
        rw [show (4 : A) = algebraMap K A 4 from (map_ofNat (algebraMap K A) 4).symm, ← map_mul,
            div_mul_cancel₀ _ (by norm_num), map_natCast]
      have hL4 : L.1 ^ (k + 1) * (L⁻¹ : Aˣ).1 ^ 4 * L.1 ^ 3 = L.1 ^ k := by
        calc
          L.1 ^ (k + 1) * (L⁻¹ : Aˣ).1 ^ 4 * L.1 ^ 3
            = L.1 ^ k * (L.1 * (L⁻¹ : Aˣ).1) ^ 4 := by rw [mul_pow, pow_succ]; ring
          _ = L.1 ^ k := by rw [Units.mul_inv, one_pow, mul_one]
      have hfu : u4.unit⁻¹.1 * f4 = 1 := isUnit_inv_mul u4
      simp only [Nat.add_sub_cancel]
      linear_combination
        (x * (u4.unit⁻¹.1 * f4) * (L.1 ^ (k + 1) * (L⁻¹ : Aˣ).1 ^ 4 * L.1 ^ 3)) * h4 +
        (x * ((k + 1 : ℕ) : A) * (L.1 ^ (k + 1) * (L⁻¹ : Aˣ).1 ^ 4 * L.1 ^ 3)) * hfu +
        (x * ((k + 1 : ℕ) : A)) * hL4
  rw [show (4 - 1 : ℕ) = 3 by rfl, Nat.cast_ofNat, smul_add, smul_add, h1, h2, smul_sub,
      smul_comm (L.1 ^ m), smul_smul (L.1 ^ m)]
  abel

lemma covDer_change_ref (f3 f4 : A) (u3 : IsUnit f3) (u4 : IsUnit f4) (m : ℤ) (x : A) :
    covDer (K := K) f3 u3 m x =
      covDer (K := K) f4 u4 m x -
        ((m : K) / 4) • ((x * u3.unit⁻¹.1) • covDer (K := K) f4 u4 4 f3) := by
  have h4 : ((4 : ℤ) : K) / 4 = 1 := by norm_num
  simp only [covDer_eq, h4, one_smul, smul_sub]
  have hcancel : (x * u3.unit⁻¹.1) • ((f3 * u4.unit⁻¹.1) • dA (K := K) f4) =
      (x * u4.unit⁻¹.1) • dA (K := K) f4 := by
    rw [smul_smul]
    congr 1
    have hfu : u3.unit⁻¹.1 * f3 = 1 := isUnit_inv_mul u3
    calc
      x * u3.unit⁻¹.1 * (f3 * u4.unit⁻¹.1) = x * (u3.unit⁻¹.1 * f3) * u4.unit⁻¹.1 := by ring
      _ = x * u4.unit⁻¹.1 := by rw [hfu, mul_one]
  rw [hcancel]
  abel

end CharZeroCovDer

end CovariantCalculus

/-! ## Part 2: The 10 Explicit 2-Forms `a_{ijk}` and 2 Explicit 3-Forms `b_{23}, b_{04}` -/

section GysinForms

/-- Weights `(2, 3, 2, 4, 4, 3)` of `(f₀, f₁, f₂, f₃, f₄, f₅)`. -/
def gysinWt : Fin 6 → ℕ := ![2, 3, 2, 4, 4, 3]

/-- The `(0 ↔ 2, 3 ↔ 4)` duality involution on 6-tuples `f : Fin 6 → A`. -/
def swapF {A : Type v} (f : Fin 6 → A) : Fin 6 → A := ![f 2, f 1, f 0, f 4, f 3, f 5]

/-- Weighted rescaling `f_i ↦ L^{w_i} * f_i` by a unit `L : Aˣ`. -/
def scaleF {A : Type v} [CommRing A] (L : Aˣ) (f : Fin 6 → A) : Fin 6 → A :=
  fun i => L.1 ^ gysinWt i * f i

lemma swapF_swapF {A : Type v} (f : Fin 6 → A) : swapF (swapF f) = f := by
  funext i; fin_cases i <;> rfl

lemma swapF_rel {A : Type v} [CommRing A] {f : Fin 6 → A}
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0) :
    swapF f 2 * swapF f 3 + swapF f 0 * swapF f 4 + swapF f 1 * swapF f 5 = 0 := by
  simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination hrel

lemma scaleF_swap {A : Type v} [CommRing A] (L : Aˣ) (f : Fin 6 → A) :
    scaleF L (swapF f) = swapF (scaleF L f) := by
  funext i
  fin_cases i <;> rfl

lemma swapF_comp {A B : Type v} (φ : A → B) (f : Fin 6 → A) :
    swapF (φ ∘ f) = φ ∘ swapF f := by
  funext i; fin_cases i <;> rfl

section FormsDef

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

def rawA013 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) :
    DeRhamAlg K A :=
  (u0.unit⁻¹.1 * u1.unit⁻¹.1) •
    (covDer (K := K) (f 3) u3 2 (f 0) * covDer (K := K) (f 3) u3 3 (f 1))

def rawA023 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) :
    DeRhamAlg K A :=
  (-(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1)) •
    (covDer (K := K) (f 3) u3 2 (f 0) * covDer (K := K) (f 3) u3 3 (f 1))

def rawA123 (f : Fin 6 → A) (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) :
    DeRhamAlg K A :=
  (f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) •
    (covDer (K := K) (f 3) u3 2 (f 0) * covDer (K := K) (f 3) u3 3 (f 1))

def rawA124 (f : Fin 6 → A) (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) :
    DeRhamAlg K A :=
  -rawA013 (K := K) (swapF f) u2 u1 u4

def rawA024 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) :
    DeRhamAlg K A :=
  -rawA023 (K := K) (swapF f) u2 u0 u4

def rawA014 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) :
    DeRhamAlg K A :=
  -rawA123 (K := K) (swapF f) u1 u0 u4

def rawA134 (f : Fin 6 → A) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    DeRhamAlg K A :=
  (-(1 / 2 : K)) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) •
    (covDer (K := K) (f 4) u4 3 (f 1) * covDer (K := K) (f 4) u4 4 (f 3)))

def rawA034 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    DeRhamAlg K A :=
  (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) •
      (covDer (K := K) (f 4) u4 2 (f 0) * covDer (K := K) (f 4) u4 4 (f 3))) +
  (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) •
      (covDer (K := K) (f 4) u4 3 (f 1) * covDer (K := K) (f 4) u4 4 (f 3)) -
  (u0.unit⁻¹.1 * u4.unit⁻¹.1) •
      (covDer (K := K) (f 4) u4 3 (f 1) * covDer (K := K) (f 4) u4 3 (f 5))

def rawA234 (f : Fin 6 → A) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    DeRhamAlg K A :=
  -rawA034 (K := K) (swapF f) u2 u4 u3

def rawB23 (f : Fin 6 → A) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) : DeRhamAlg K A :=
  (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) •
    ((f 4 • covDer (K := K) (f 3) u3 3 (f 5) - f 5 • covDer (K := K) (f 3) u3 4 (f 4)) *
      covDer (K := K) (f 3) u3 2 (f 0) * covDer (K := K) (f 3) u3 3 (f 1))

def rawB04 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u4 : IsUnit (f 4)) : DeRhamAlg K A :=
  rawB23 (K := K) (swapF f) u0 u4

/-! ### Degree Membership (`⋀²` and `⋀³`) -/

private lemma mem_two_of_covDer (f4 : A) (u4 : IsUnit f4) (a b : ℤ) (x y : A) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y ∈
      ⋀[A]^2 (KaehlerDifferential K A) :=
  SetLike.GradedMul.mul_mem (covDer_mem_one f4 u4 a x) (covDer_mem_one f4 u4 b y)

private lemma mem_three_of_covDer (f4 : A) (u4 : IsUnit f4) (a b c : ℤ) (x y z : A) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c z ∈
      ⋀[A]^3 (KaehlerDifferential K A) :=
  SetLike.GradedMul.mul_mem (mem_two_of_covDer f4 u4 a b x y) (covDer_mem_one f4 u4 c z)

lemma rawA013_mem (f : Fin 6 → A) (u0 u1 u3) :
    rawA013 (K := K) f u0 u1 u3 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _)

lemma rawA023_mem (f : Fin 6 → A) (u0 u2 u3) :
    rawA023 (K := K) f u0 u2 u3 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _)

lemma rawA123_mem (f : Fin 6 → A) (u1 u2 u3) :
    rawA123 (K := K) f u1 u2 u3 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _)

lemma rawA124_mem (f : Fin 6 → A) (u1 u2 u4) :
    rawA124 (K := K) f u1 u2 u4 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.neg_mem _ (rawA013_mem _ _ _ _)

lemma rawA024_mem (f : Fin 6 → A) (u0 u2 u4) :
    rawA024 (K := K) f u0 u2 u4 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.neg_mem _ (rawA023_mem _ _ _ _)

lemma rawA014_mem (f : Fin 6 → A) (u0 u1 u4) :
    rawA014 (K := K) f u0 u1 u4 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.neg_mem _ (rawA123_mem _ _ _ _)

lemma rawA134_mem (f : Fin 6 → A) (u1 u3 u4) :
    rawA134 (K := K) f u1 u3 u4 ∈ ⋀[A]^2 (KaehlerDifferential K A) := by
  unfold rawA134
  rw [← algebraMap_smul A (-(1 / 2 : K))]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _))

lemma rawA034_mem (f : Fin 6 → A) (u0 u3 u4) :
    rawA034 (K := K) f u0 u3 u4 ∈ ⋀[A]^2 (KaehlerDifferential K A) := by
  unfold rawA034
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [← algebraMap_smul A (3 / 4 : K)]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _))
  · exact Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _)
  · exact Submodule.smul_mem _ _ (mem_two_of_covDer _ _ _ _ _ _)

lemma rawA234_mem (f : Fin 6 → A) (u2 u3 u4) :
    rawA234 (K := K) f u2 u3 u4 ∈ ⋀[A]^2 (KaehlerDifferential K A) :=
  Submodule.neg_mem _ (rawA034_mem _ _ _ _)

lemma rawB23_mem (f : Fin 6 → A) (u2 u3) :
    rawB23 (K := K) f u2 u3 ∈ ⋀[A]^3 (KaehlerDifferential K A) := by
  unfold rawB23
  refine Submodule.smul_mem _ _ ?_
  rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (mem_three_of_covDer _ _ _ _ _ _ _ _))
    (Submodule.smul_mem _ _ (mem_three_of_covDer _ _ _ _ _ _ _ _))

lemma rawB04_mem (f : Fin 6 → A) (u0 u4) :
    rawB04 (K := K) f u0 u4 ∈ ⋀[A]^3 (KaehlerDifferential K A) :=
  rawB23_mem _ _ _

/-! ### Functoriality Along `φ : A →ₐ[K] B` -/

section Functoriality

variable {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)

lemma rawA013_map (f : Fin 6 → A) (u0 u1 u3) :
    deRhamAlgMap φ (rawA013 (K := K) f u0 u1 u3) =
      rawA013 (K := K) (φ ∘ f) (u0.map φ.toRingHom) (u1.map φ.toRingHom) (u3.map φ.toRingHom) := by
  simp only [rawA013, deRhamAlgMap_smul_A, map_mul, covDer_map,
    isUnit_algMap_inv φ, Function.comp_apply]

lemma rawA023_map (f : Fin 6 → A) (u0 u2 u3) :
    deRhamAlgMap φ (rawA023 (K := K) f u0 u2 u3) =
      rawA023 (K := K) (φ ∘ f) (u0.map φ.toRingHom) (u2.map φ.toRingHom) (u3.map φ.toRingHom) := by
  simp only [rawA023, deRhamAlgMap_smul_A, map_neg, map_mul, covDer_map,
    isUnit_algMap_inv φ, Function.comp_apply]

lemma rawA123_map (f : Fin 6 → A) (u1 u2 u3) :
    deRhamAlgMap φ (rawA123 (K := K) f u1 u2 u3) =
      rawA123 (K := K) (φ ∘ f) (u1.map φ.toRingHom) (u2.map φ.toRingHom) (u3.map φ.toRingHom) := by
  simp only [rawA123, deRhamAlgMap_smul_A, map_mul, covDer_map,
    isUnit_algMap_inv φ, Function.comp_apply]

lemma rawA124_map (f : Fin 6 → A) (u1 u2 u4) :
    deRhamAlgMap φ (rawA124 (K := K) f u1 u2 u4) =
      rawA124 (K := K) (φ ∘ f) (u1.map φ.toRingHom) (u2.map φ.toRingHom) (u4.map φ.toRingHom) := by
  rw [rawA124, rawA124, map_neg]
  congr 1
  have h1 := rawA013_map (K := K) φ (swapF f) u2 u1 u4
  have hcongr : ∀ (g₁ g₂ : Fin 6 → B) (hg : g₁ = g₂) (a1 b1 c1 a2 b2 c2),
      rawA013 (K := K) g₁ a1 b1 c1 = rawA013 (K := K) g₂ a2 b2 c2 := by
    rintro _ _ rfl _ _ _ _ _ _; rfl
  exact h1.trans (hcongr _ _ (swapF_comp φ f).symm _ _ _ _ _ _)

lemma rawA024_map (f : Fin 6 → A) (u0 u2 u4) :
    deRhamAlgMap φ (rawA024 (K := K) f u0 u2 u4) =
      rawA024 (K := K) (φ ∘ f) (u0.map φ.toRingHom) (u2.map φ.toRingHom) (u4.map φ.toRingHom) := by
  rw [rawA024, rawA024, map_neg]
  congr 1
  have h1 := rawA023_map (K := K) φ (swapF f) u2 u0 u4
  have hcongr : ∀ (g₁ g₂ : Fin 6 → B) (hg : g₁ = g₂) (a1 b1 c1 a2 b2 c2),
      rawA023 (K := K) g₁ a1 b1 c1 = rawA023 (K := K) g₂ a2 b2 c2 := by
    rintro _ _ rfl _ _ _ _ _ _; rfl
  exact h1.trans (hcongr _ _ (swapF_comp φ f).symm _ _ _ _ _ _)

lemma rawA014_map (f : Fin 6 → A) (u0 u1 u4) :
    deRhamAlgMap φ (rawA014 (K := K) f u0 u1 u4) =
      rawA014 (K := K) (φ ∘ f) (u0.map φ.toRingHom) (u1.map φ.toRingHom) (u4.map φ.toRingHom) := by
  rw [rawA014, rawA014, map_neg]
  congr 1
  have h1 := rawA123_map (K := K) φ (swapF f) u1 u0 u4
  have hcongr : ∀ (g₁ g₂ : Fin 6 → B) (hg : g₁ = g₂) (a1 b1 c1 a2 b2 c2),
      rawA123 (K := K) g₁ a1 b1 c1 = rawA123 (K := K) g₂ a2 b2 c2 := by
    rintro _ _ rfl _ _ _ _ _ _; rfl
  exact h1.trans (hcongr _ _ (swapF_comp φ f).symm _ _ _ _ _ _)

lemma rawA134_map (f : Fin 6 → A) (u1 u3 u4) :
    deRhamAlgMap φ (rawA134 (K := K) f u1 u3 u4) =
      rawA134 (K := K) (φ ∘ f) (u1.map φ.toRingHom) (u3.map φ.toRingHom) (u4.map φ.toRingHom) := by
  simp only [rawA134, map_smul, deRhamAlgMap_smul_A, map_mul, covDer_map,
    isUnit_algMap_inv φ, Function.comp_apply]

lemma rawA034_map (f : Fin 6 → A) (u0 u3 u4) :
    deRhamAlgMap φ (rawA034 (K := K) f u0 u3 u4) =
      rawA034 (K := K) (φ ∘ f) (u0.map φ.toRingHom) (u3.map φ.toRingHom) (u4.map φ.toRingHom) := by
  simp only [rawA034, map_sub, map_add, map_smul, deRhamAlgMap_smul_A, map_mul, covDer_map,
    isUnit_algMap_inv φ, Function.comp_apply]

lemma rawA234_map (f : Fin 6 → A) (u2 u3 u4) :
    deRhamAlgMap φ (rawA234 (K := K) f u2 u3 u4) =
      rawA234 (K := K) (φ ∘ f) (u2.map φ.toRingHom) (u3.map φ.toRingHom) (u4.map φ.toRingHom) := by
  rw [rawA234, rawA234, map_neg]
  congr 1
  have h1 := rawA034_map (K := K) φ (swapF f) u2 u4 u3
  have hcongr : ∀ (g₁ g₂ : Fin 6 → B) (hg : g₁ = g₂) (a1 b1 c1 a2 b2 c2),
      rawA034 (K := K) g₁ a1 b1 c1 = rawA034 (K := K) g₂ a2 b2 c2 := by
    rintro _ _ rfl _ _ _ _ _ _; rfl
  exact h1.trans (hcongr _ _ (swapF_comp φ f).symm _ _ _ _ _ _)

lemma rawB23_map (f : Fin 6 → A) (u2 u3) :
    deRhamAlgMap φ (rawB23 (K := K) f u2 u3) =
      rawB23 (K := K) (φ ∘ f) (u2.map φ.toRingHom) (u3.map φ.toRingHom) := by
  simp only [rawB23, deRhamAlgMap_smul_A, map_mul, map_sub, map_pow, covDer_map,
    isUnit_algMap_inv φ, Function.comp_apply]

lemma rawB04_map (f : Fin 6 → A) (u0 u4) :
    deRhamAlgMap φ (rawB04 (K := K) f u0 u4) =
      rawB04 (K := K) (φ ∘ f) (u0.map φ.toRingHom) (u4.map φ.toRingHom) := by
  rw [rawB04, rawB04]
  have h1 := rawB23_map (K := K) φ (swapF f) u0 u4
  have hcongr : ∀ (g₁ g₂ : Fin 6 → B) (hg : g₁ = g₂) (a1 b1 a2 b2),
      rawB23 (K := K) g₁ a1 b1 = rawB23 (K := K) g₂ a2 b2 := by
    rintro _ _ rfl _ _ _ _; rfl
  exact h1.trans (hcongr _ _ (swapF_comp φ f).symm _ _ _ _)

end Functoriality

end FormsDef

section CovDerRelHelpers

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

lemma covDer3_rel {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u3 : IsUnit (f 3)) :
    f 3 • covDer (K := K) (f 3) u3 2 (f 2) +
    f 4 • covDer (K := K) (f 3) u3 2 (f 0) +
    f 0 • covDer (K := K) (f 3) u3 4 (f 4) +
    f 5 • covDer (K := K) (f 3) u3 3 (f 1) +
    f 1 • covDer (K := K) (f 3) u3 3 (f 5) = 0 := by
  have h0 : covDer (K := K) (f 3) u3 6 (f 2 * f 3 + f 0 * f 4 + f 1 * f 5) = 0 := by
    rw [hrel, covDer_zero]
  rw [covDer_add, covDer_add] at h0
  rw [show (6 : ℤ) = 2 + 4 by norm_num, covDer_mul, covDer_mul] at h0
  rw [show (2 + 4 : ℤ) = 3 + 3 by norm_num, covDer_mul] at h0
  rw [covDer_self, smul_zero, zero_add] at h0
  rw [← h0]; abel

/-- Fundamental covariant-derivative relation on `f 4` invertible:
`f₃ ω₂^{(4)} + f₂ ω₃^{(4)} + f₄ ω₀^{(4)} + f₅ ω₁^{(4)} + f₁ ω₅^{(4)} = 0`. -/
lemma covDer4_rel {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u4 : IsUnit (f 4)) :
    f 3 • covDer (K := K) (f 4) u4 2 (f 2) +
    f 2 • covDer (K := K) (f 4) u4 4 (f 3) +
    f 4 • covDer (K := K) (f 4) u4 2 (f 0) +
    f 5 • covDer (K := K) (f 4) u4 3 (f 1) +
    f 1 • covDer (K := K) (f 4) u4 3 (f 5) = 0 := by
  have h := covDer3_rel (K := K) (swapF_rel hrel) u4
  simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rw [← h]; abel

end CovDerRelHelpers

end GysinForms

end FptCech


