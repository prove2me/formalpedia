-- Prove2me | Definitions.hex_1a.hex_db.Def_HeilEncodingIdentity
-- name    : HeilEncodingIdentity
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:38:04.997122+00:00
-- url     : https://prove2.me/theorems/1adb6692-743f-52b9-8f36-9c5b142950fa
-- title:
--   Heilbronn Giraudin module EncodingIdentity
-- statement:
--   Module `EncodingIdentity` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/EncodingIdentity.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_8c.hex_d2.Def_HeilFiniteFieldNorm
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.FieldTheory.PrimitiveElement

namespace Heilbronn.Encoding

open Polynomial

/-- The signed sum over the six permutations of three arguments collapses to
six copies of an alternating function's value. -/
theorem alternating_six_sum {A R : Type*} [CommRing R]
    (f : A → A → A → R)
    (h12 : ∀ x y z, f y x z = -f x y z)
    (h23 : ∀ x y z, f x z y = -f x y z) (x y z : A) :
    f x y z - f x z y + f y z x - f y x z + f z x y - f z y x =
      6 • f x y z := by
  have hxzy : f x z y = -f x y z := h23 x y z
  have hyxz : f y x z = -f x y z := h12 x y z
  have hyzx : f y z x = f x y z := by
    calc
      f y z x = -f y x z := h23 y x z
      _ = -(-f x y z) := by rw [hyxz]
      _ = f x y z := by simp
  have hzxy : f z x y = f x y z := by
    calc
      f z x y = -f x z y := h12 x z y
      _ = -(-f x y z) := by rw [hxzy]
      _ = f x y z := by simp
  have hzyx : f z y x = -f x y z := by
    calc
      f z y x = -f y z x := by rw [h12 z y x]; ring
      _ = -f x y z := by rw [hyzx]
  rw [hxzy, hyzx, hyxz, hzxy, hzyx]
  ring

/-- The Vandermonde factor is nonzero for three distinct labels in the
extension field; this is the norm input to the digit encoding. -/
theorem vandermonde_nonzero {F K : Type*} [Field F] [Field K] [Algebra F K]
    (x y z : K) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (y - x) * (z - x) * (z - y) ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact sub_ne_zero.mpr (fun h => hxy h.symm)
  · exact sub_ne_zero.mpr (fun h => hxz h.symm)
  · exact sub_ne_zero.mpr (fun h => hyz h.symm)

/-- In a finite extension field, the same alternating Vandermonde has nonzero
field norm for pairwise distinct labels. -/
theorem norm_vandermonde_nonzero {F K : Type*} [Field F] [Field K] [Finite K]
    [Algebra F K] (x y z : K) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Algebra.norm F ((y - x) * (z - x) * (z - y)) ≠ 0 :=
  vandermonde_norm_ne_zero x y z hxy hxz hyz

/-- The Vandermonde is alternating under swapping any two distinct labels. -/
theorem vandermonde_swap12 (x y z : ℤ) :
    (x - y) * (z - y) * (z - x) = -((y - x) * (z - x) * (z - y)) := by ring

theorem vandermonde_swap23 (x y z : ℤ) :
    (z - x) * (y - x) * (y - z) = -((y - x) * (z - x) * (z - y)) := by ring

/-- The Vandermonde's field norm is the product of its three Frobenius
conjugates in any finite degree-three field extension. -/
theorem vandermonde_frobenius_product {F K : Type*} [Field F] [Field K]
    [Finite F] [Finite K] [Algebra F K]
    (hdim : Module.finrank F K = 3) (x y z : K) :
    algebraMap F K (Algebra.norm F ((y - x) * (z - x) * (z - y))) =
      ((y - x) * (z - x) * (z - y)) *
        ((y - x) * (z - x) * (z - y)) ^ Nat.card F *
        ((y - x) * (z - x) * (z - y)) ^ (Nat.card F ^ 2) := by
  exact norm_eq_three_frobenius_factors hdim _

/-- Bilinear convolution against any linear functional is the functional of
`x*y*z`; this is the abstract trace step in the Frobenius-digit encoding. -/
theorem basis_linear_convolution {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype ι]
    (b : Module.Basis ι F K) (L : K →ₗ[F] F) (x y z : K) :
    ∑ j, ∑ i, (b.repr x i * b.repr y j) • L (b i * b j * z) =
      L (x * y * z) := by
  classical
  calc
    ∑ j, ∑ i, (b.repr x i * b.repr y j) • L (b i * b j * z) =
        ∑ j, ∑ i, L ((b.repr x i • b i) * (b.repr y j • b j) * z) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [← map_smul L (b.repr x i * b.repr y j)]
      congr 1
      simp [Algebra.smul_def, map_mul, mul_assoc, mul_comm, mul_left_comm]
    _ = L ((∑ i, b.repr x i • b i) * (∑ j, b.repr y j • b j) * z) := by
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    _ = L (x * y * z) := by rw [b.sum_repr x, b.sum_repr y]

/-- In a power basis, the two coordinate factors can be grouped into the
single trace-digit exponent `i+j`, as in the source expansion. -/
theorem powerBasis_linear_convolution {F K : Type*} [Field F] [Field K]
    [Algebra F K] (pb : PowerBasis F K) (L : K →ₗ[F] F)
    (x y z : K) :
    ∑ j, ∑ i,
      (pb.basis.repr x i * pb.basis.repr y j) •
        L (pb.gen ^ ((i : ℕ) + (j : ℕ)) * z) = L (x * y * z) := by
  simpa only [pb.basis_eq_pow, ← pow_add] using
    basis_linear_convolution pb.basis L x y z

/-- A primitive-element power basis of the canonical cubic Galois field. -/
noncomputable def galoisField3PowerBasis (p : ℕ) [Fact p.Prime] :
    PowerBasis (ZMod p) (GaloisField p 3) :=
  Field.powerBasisOfFiniteOfSeparable (ZMod p) (GaloisField p 3)

/-- Its dimension is three, as needed for the digit coordinates. -/
theorem galoisField3PowerBasis_dim (p : ℕ) [Fact p.Prime] :
    (galoisField3PowerBasis p).dim = 3 := by
  have hpb := (galoisField3PowerBasis p).finrank
  have hd := (galoisField3_parameters p).1
  omega

/-- A power basis of the canonical cubic Galois field, reindexed by `Fin 3`. -/
noncomputable def galoisField3Basis (p : ℕ) [Fact p.Prime] :
    Module.Basis (Fin 3) (ZMod p) (GaloisField p 3) :=
  (galoisField3PowerBasis p).basis.reindex
    (finCongr (galoisField3PowerBasis_dim p))

theorem galoisField3Basis_eq_pow (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    galoisField3Basis p i = (galoisField3PowerBasis p).gen ^ i.val := by
  rw [galoisField3Basis,
    (galoisField3PowerBasis p).basis.reindex_apply,
    (galoisField3PowerBasis p).basis_eq_pow]
  simp

theorem galoisField3Basis_repr_eq_powerBasis_repr (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (i : Fin 3) :
    (galoisField3Basis p).repr x i =
      (galoisField3PowerBasis p).basis.repr x
        ((finCongr (galoisField3PowerBasis_dim p)).symm i) := by
  rw [galoisField3Basis, Module.Basis.repr_reindex_apply]

/-- The zeroth coordinate in the source's power basis extracts base-field
scalars, as used for the first-row column-zero encoding. -/
theorem galoisField3Basis_repr_algebraMap_zero (p : ℕ) [Fact p.Prime]
    (a : ZMod p) :
    (galoisField3Basis p).repr (algebraMap (ZMod p) (GaloisField p 3) a) 0 = a := by
  have hzero : galoisField3Basis p (0 : Fin 3) = 1 := by
    rw [galoisField3Basis_eq_pow]
    simp [galoisField3PowerBasis]
  have hrepr := Module.Basis.repr_algebraMap hzero a
  have hcoord := congrArg (fun f : (Fin 3 →₀ ZMod p) => f 0) hrepr
  simpa using hcoord

/-- In particular, the first coordinate of the embedded squared norm is the
squared norm itself. -/
theorem galoisField3_norm_sq_digit_exponent (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) :
    algebraMap (ZMod p) (GaloisField p 3) (Algebra.norm (ZMod p) x ^ 2) =
      x ^ (2 + 2 * Nat.card (ZMod p) + 2 * Nat.card (ZMod p) ^ 2) := by
  rw [norm_sq_frobenius_formula (galoisField3_parameters p).1]
  rw [← pow_add, ← pow_add]

/-- In particular, the first coordinate of the embedded squared norm is the
squared norm itself. -/
theorem galoisField3Basis_norm_sq_coordinate_zero (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) :
    (galoisField3Basis p).repr
      (algebraMap (ZMod p) (GaloisField p 3) (Algebra.norm (ZMod p) x ^ 2)) 0 =
        Algebra.norm (ZMod p) x ^ 2 :=
  galoisField3Basis_repr_algebraMap_zero p _

/-- The source's coordinate `c₀(ξ^[2,2,2])` is exactly `Nm(ξ)^2`.
This is the row-one entry of the zero-position column. -/
theorem galoisField3_top_digit_coordinate_zero (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) :
    (galoisField3Basis p).repr
      (x ^ (2 + 2 * Nat.card (ZMod p) + 2 * Nat.card (ZMod p) ^ 2)) 0 =
        Algebra.norm (ZMod p) x ^ 2 := by
  rw [← galoisField3_norm_sq_digit_exponent]
  exact galoisField3Basis_norm_sq_coordinate_zero p x

/-- Trace is linear over the base field, expressed as multiplication by an
embedded base scalar in its argument. -/
theorem trace_mul_algebraMap {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Module.Finite F K] (a : F) (x : K) :
    Algebra.trace F K (x * algebraMap F K a) =
      a * Algebra.trace F K x := by
  calc
    Algebra.trace F K (x * algebraMap F K a) =
        Algebra.trace F K (algebraMap F K a * x) := by
      congr 1
      exact mul_comm _ _
    _ = Algebra.trace F K (a • x) := by rw [Algebra.smul_def]
    _ = a • Algebra.trace F K x := map_smul (Algebra.trace F K) a x
    _ = a * Algebra.trace F K x := by rw [smul_eq_mul]

/-- The row-three zero-position trace term factors as the fixed trace
coefficient times the squared norm, matching the control-column profile. -/
theorem galoisField3_trace_theta_four_norm_sq (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) :
    Algebra.trace (ZMod p) (GaloisField p 3)
        ((galoisField3PowerBasis p).gen ^ 4 *
          algebraMap (ZMod p) (GaloisField p 3) (Algebra.norm (ZMod p) x ^ 2)) =
      Algebra.norm (ZMod p) x ^ 2 *
        Algebra.trace (ZMod p) (GaloisField p 3)
          ((galoisField3PowerBasis p).gen ^ 4) := by
  exact trace_mul_algebraMap _ _

/-- Including the row-three option sign, its unique zero-position term is
exactly the negative fixed-trace multiple in the source's column formula. -/
theorem galoisField3_row3_zero_term (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) :
    (-1 : ZMod p) * Algebra.trace (ZMod p) (GaloisField p 3)
        ((galoisField3PowerBasis p).gen ^ 4 *
          x ^ (2 + 2 * Nat.card (ZMod p) + 2 * Nat.card (ZMod p) ^ 2)) =
      -(Algebra.norm (ZMod p) x ^ 2 *
        Algebra.trace (ZMod p) (GaloisField p 3)
          ((galoisField3PowerBasis p).gen ^ 4)) := by
  rw [← galoisField3_norm_sq_digit_exponent]
  rw [galoisField3_trace_theta_four_norm_sq]
  ring

/-- In the canonical cubic field, the source's two coordinate digits and
trace digit contract to the trace of the product. -/
theorem galoisField3_power_trace_convolution (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) :
    ∑ j : Fin (galoisField3PowerBasis p).dim,
      ∑ i : Fin (galoisField3PowerBasis p).dim,
      ((galoisField3PowerBasis p).basis.repr x i *
        (galoisField3PowerBasis p).basis.repr y j) •
        Algebra.trace (ZMod p) (GaloisField p 3)
          ((galoisField3PowerBasis p).gen ^ ((i : ℕ) + (j : ℕ)) * z) =
      Algebra.trace (ZMod p) (GaloisField p 3) (x * y * z) := by
  exact powerBasis_linear_convolution (galoisField3PowerBasis p)
    (Algebra.trace (ZMod p) (GaloisField p 3)) x y z

theorem galoisField3_source_trace_convolution (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) :
    ∑ j : Fin 3, ∑ i : Fin 3,
      ((galoisField3Basis p).repr x i * (galoisField3Basis p).repr y j) •
        Algebra.trace (ZMod p) (GaloisField p 3)
          ((galoisField3PowerBasis p).gen ^ ((i : ℕ) + (j : ℕ)) * z) =
      Algebra.trace (ZMod p) (GaloisField p 3) (x * y * z) := by
  simpa only [galoisField3Basis_eq_pow, ← pow_add] using
    basis_linear_convolution (galoisField3Basis p)
      (Algebra.trace (ZMod p) (GaloisField p 3)) x y z

theorem sum_fin5_trace_index (R : Type*) [AddCommMonoid R]
    (μ ν : Fin 3) (f : Fin 5 → R) :
    (∑ s : Fin 5, (if μ.val + ν.val = s.val then f s else 0)) =
      f ⟨μ.val + ν.val, by omega⟩ := by
  classical
  let q : Fin 5 := ⟨μ.val + ν.val, by omega⟩
  rw [Fintype.sum_eq_single q]
  · simp [q]
  · intro s hs
    by_cases h : μ.val + ν.val = s.val
    · have heq : s = q := Fin.ext (by simpa [q] using h.symm)
      exact (hs heq).elim
    · simp [h]

theorem galoisField3_source_trace_indexed_convolution (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) :
    ∑ s : Fin 5, ∑ j : Fin 3, ∑ i : Fin 3,
      (if (i : ℕ) + j = s.val then
        ((galoisField3Basis p).repr x i * (galoisField3Basis p).repr y j) *
          Algebra.trace (ZMod p) (GaloisField p 3)
            ((galoisField3PowerBasis p).gen ^ s.val * z)
       else 0) =
      Algebra.trace (ZMod p) (GaloisField p 3) (x * y * z) := by
  classical
  let f (s : Fin 5) (j i : Fin 3) : ZMod p :=
    if (i : ℕ) + j = s.val then
      ((galoisField3Basis p).repr x i * (galoisField3Basis p).repr y j) *
        Algebra.trace (ZMod p) (GaloisField p 3)
          ((galoisField3PowerBasis p).gen ^ s.val * z)
    else 0
  change (∑ s : Fin 5, ∑ j : Fin 3, ∑ i : Fin 3, f s j i) = _
  have hcomm (j : Fin 3) :
      (∑ s : Fin 5, ∑ i : Fin 3, f s j i) =
        ∑ i : Fin 3, ∑ s : Fin 5, f s j i := by
    rw [Finset.sum_comm]
  calc
    (∑ s : Fin 5, ∑ j : Fin 3, ∑ i : Fin 3, f s j i) =
        ∑ j : Fin 3, ∑ s : Fin 5, ∑ i : Fin 3, f s j i := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin 3, ∑ i : Fin 3, ∑ s : Fin 5, f s j i := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hcomm j
    _ = ∑ j : Fin 3, ∑ i : Fin 3,
        ((galoisField3Basis p).repr x i * (galoisField3Basis p).repr y j) *
          Algebra.trace (ZMod p) (GaloisField p 3)
            ((galoisField3PowerBasis p).gen ^ ((i : ℕ) + j) * z) := by
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro i hi
          simpa [f, mul_comm, mul_left_comm, mul_assoc] using
            sum_fin5_trace_index (ZMod p)
            (μ := i) (ν := j)
            (fun s => Algebra.trace (ZMod p) (GaloisField p 3)
              ((galoisField3PowerBasis p).gen ^ s.val * z) *
              ((galoisField3Basis p).repr x i * (galoisField3Basis p).repr y j))
    _ = Algebra.trace (ZMod p) (GaloisField p 3) (x * y * z) := by
          simpa only [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
            galoisField3_source_trace_convolution p x y z

/-- Applying the field trace to the full signed digit convolution gives three
copies of the Vandermonde norm, since the norm lies in the base field. -/
theorem trace_vandermonde_digit_convolution {F K : Type*} [Field F] [Field K]
    [Finite F] [Fintype F] [Finite K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [Module.Finite F K]
    (hdim : Module.finrank F K = 3) (x y z : K) :
    ∑ av : Fin 3 → Fin 3, ∑ bv : Fin 3 → Fin 3, ∑ cv : Fin 3 → Fin 3,
      Algebra.trace F K
        (∏ t : Fin 3,
          ((Heilbronn.FrobeniusDigits.vandermondeSign
              (av t).val (bv t).val (cv t).val : K) *
            (x ^ (Nat.card F ^ (t : ℕ))) ^ (av t).val *
            (y ^ (Nat.card F ^ (t : ℕ))) ^ (bv t).val *
            (z ^ (Nat.card F ^ (t : ℕ))) ^ (cv t).val)) =
      (3 : F) • Algebra.norm F ((y - x) * (z - x) * (z - y)) := by
  calc
    _ = Algebra.trace F K
        (∑ av : Fin 3 → Fin 3, ∑ bv : Fin 3 → Fin 3, ∑ cv : Fin 3 → Fin 3,
          ∏ t : Fin 3,
            ((Heilbronn.FrobeniusDigits.vandermondeSign
                (av t).val (bv t).val (cv t).val : K) *
              (x ^ (Nat.card F ^ (t : ℕ))) ^ (av t).val *
              (y ^ (Nat.card F ^ (t : ℕ))) ^ (bv t).val *
              (z ^ (Nat.card F ^ (t : ℕ))) ^ (cv t).val)) := by
      simp only [map_sum]
    _ = Algebra.trace F K
        (algebraMap F K (Algebra.norm F ((y - x) * (z - x) * (z - y)))) := by
      rw [norm_vandermonde_digit_convolution hdim]
    _ = (3 : F) • Algebra.norm F ((y - x) * (z - x) * (z - y)) := by
      rw [trace_base_scalar, hdim]
      rfl

/-- Trilinear convolution against a linear functional: summing the three
basis-coordinate choices evaluates the functional on the product. This is the
trace-convolution form used in the digitwise encoding. -/
theorem basis_trilinear_convolution {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype ι]
    (b : Module.Basis ι F K) (L : K →ₗ[F] F) (x y z : K) :
    ∑ k, ∑ j, ∑ i,
      (b.repr x i * b.repr y j * b.repr z k) • L (b i * b j * b k) =
      L (x * y * z) := by
  classical
  calc
    ∑ k, ∑ j, ∑ i,
        (b.repr x i * b.repr y j * b.repr z k) • L (b i * b j * b k) =
      ∑ k, ∑ j, ∑ i,
        L ((b.repr x i • b i) * (b.repr y j • b j) * (b.repr z k • b k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [← map_smul L (b.repr x i * b.repr y j * b.repr z k)]
      congr 1
      simp [Algebra.smul_def, map_mul, mul_assoc, mul_comm, mul_left_comm]
    _ = L ((∑ i, b.repr x i • b i) *
        (∑ j, b.repr y j • b j) * (∑ k, b.repr z k • b k)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    _ = L (x * y * z) := by
      rw [b.sum_repr x, b.sum_repr y, b.sum_repr z]

/-- The preceding trace convolution instantiated in the actual canonical
cubic extension over every prime field. -/
theorem galoisField3_trace_convolution (p : ℕ) [Fact p.Prime]
    (x y z : GaloisField p 3) :
    ∑ k, ∑ j, ∑ i,
      ((galoisField3Basis p).repr x i * (galoisField3Basis p).repr y j *
        (galoisField3Basis p).repr z k) •
          Algebra.trace (ZMod p) (GaloisField p 3)
            (galoisField3Basis p i * galoisField3Basis p j * galoisField3Basis p k) =
      Algebra.trace (ZMod p) (GaloisField p 3) (x * y * z) := by
  exact basis_trilinear_convolution (galoisField3Basis p)
    (Algebra.trace (ZMod p) (GaloisField p 3)) x y z

/-- The odd-degree field norm preserves the alternating sign of the
Vandermonde under swapping its first two labels. -/
theorem norm_vandermonde_swap12 {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Module.Finite F K]
    (hodd : Odd (Module.finrank F K)) (x y z : K) :
    Algebra.norm F ((x - y) * (z - y) * (z - x)) =
      -Algebra.norm F ((y - x) * (z - x) * (z - y)) := by
  calc
    Algebra.norm F ((x - y) * (z - y) * (z - x)) =
        Algebra.norm F (-((y - x) * (z - x) * (z - y))) := by congr 1; ring
    _ = -Algebra.norm F ((y - x) * (z - x) * (z - y)) :=
      norm_neg_of_odd hodd _

/-- The corresponding swap of the last two labels also changes sign. -/
theorem norm_vandermonde_swap23 {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Module.Finite F K]
    (hodd : Odd (Module.finrank F K)) (x y z : K) :
    Algebra.norm F ((z - x) * (y - x) * (y - z)) =
      -Algebra.norm F ((y - x) * (z - x) * (z - y)) := by
  calc
    Algebra.norm F ((z - x) * (y - x) * (y - z)) =
        Algebra.norm F (-((y - x) * (z - x) * (z - y))) := by congr 1; ring
    _ = -Algebra.norm F ((y - x) * (z - x) * (z - y)) :=
      norm_neg_of_odd hodd _

/-- The six signed norm terms in Giraudin's trace identity reduce to six
copies of the original norm Vandermonde. -/
theorem norm_vandermonde_six_sum {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Module.Finite F K]
    (hodd : Odd (Module.finrank F K)) (x y z : K) :
    let N := fun a b c => Algebra.norm F ((b - a) * (c - a) * (c - b))
    N x y z - N x z y + N y z x - N y x z + N z x y - N z y x =
      6 • N x y z := by
  dsimp
  exact alternating_six_sum
    (fun a b c => Algebra.norm F ((b - a) * (c - a) * (c - b)))
    (fun a b c => norm_vandermonde_swap12 hodd a b c)
    (fun a b c => norm_vandermonde_swap23 hodd a b c) x y z

/-- Giraudin's six signed trace terms evaluate to `18` times the field norm
of the Vandermonde in an odd degree-three extension. -/
theorem giraudin_trace_vandermonde_identity {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Module.Finite F K]
    (hdim : Module.finrank F K = 3)
    (hodd : Odd (Module.finrank F K)) (x y z : K) :
    let N := fun a b c => Algebra.norm F ((b - a) * (c - a) * (c - b))
    let T := fun a b c => Algebra.trace F K (algebraMap F K (N a b c))
    T x y z - T x z y + T y z x - T y x z + T z x y - T z y x =
      18 • N x y z := by
  dsimp
  have htrace (a b c : K) :
      Algebra.trace F K (algebraMap F K
        (Algebra.norm F ((b - a) * (c - a) * (c - b)))) =
        3 • Algebra.norm F ((b - a) * (c - a) * (c - b)) := by
    rw [trace_base_scalar, hdim]
    norm_num
  rw [htrace x y z, htrace x z y, htrace y z x,
    htrace y x z, htrace z x y, htrace z y x]
  calc
    3 • Algebra.norm F ((y - x) * (z - x) * (z - y)) -
        3 • Algebra.norm F ((z - x) * (y - x) * (y - z)) +
        3 • Algebra.norm F ((z - y) * (x - y) * (x - z)) -
        3 • Algebra.norm F ((x - y) * (z - y) * (z - x)) +
        3 • Algebra.norm F ((x - z) * (y - z) * (y - x)) -
        3 • Algebra.norm F ((y - z) * (x - z) * (x - y)) =
        3 • (Algebra.norm F ((y - x) * (z - x) * (z - y)) -
          Algebra.norm F ((z - x) * (y - x) * (y - z)) +
          Algebra.norm F ((z - y) * (x - y) * (x - z)) -
          Algebra.norm F ((x - y) * (z - y) * (z - x)) +
          Algebra.norm F ((x - z) * (y - z) * (y - x)) -
          Algebra.norm F ((y - z) * (x - z) * (x - y))) := by
      simp [Algebra.smul_def]
      ring
    _ = 3 • (6 • Algebra.norm F ((y - x) * (z - x) * (z - y))) := by
      rw [norm_vandermonde_six_sum hodd x y z]
    _ = 18 • Algebra.norm F ((y - x) * (z - x) * (z - y)) := by
      simp [Algebra.smul_def]
      ring

/-- The six alternating source sums of the trace-contracted digit arrays
produce the `18 * norm(Vandermonde)` coefficient of Lemma 3.1. -/
theorem alternating_trace_digit_identity {F K : Type*} [Field F] [Field K]
    [Finite F] [Fintype F] [Finite K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [Module.Finite F K]
    (hdim : Module.finrank F K = 3) (x y z : K) :
    let D := fun a b c : K =>
      ∑ av : Fin 3 → Fin 3, ∑ bv : Fin 3 → Fin 3, ∑ cv : Fin 3 → Fin 3,
        Algebra.trace F K
          (∏ t : Fin 3,
            ((Heilbronn.FrobeniusDigits.vandermondeSign
                (av t).val (bv t).val (cv t).val : K) *
              (a ^ (Nat.card F ^ (t : ℕ))) ^ (av t).val *
              (b ^ (Nat.card F ^ (t : ℕ))) ^ (bv t).val *
              (c ^ (Nat.card F ^ (t : ℕ))) ^ (cv t).val))
    D x y z - D x z y + D y z x - D y x z + D z x y - D z y x =
      18 • Algebra.norm F ((y - x) * (z - x) * (z - y)) := by
  let D := fun a b c : K =>
    ∑ av : Fin 3 → Fin 3, ∑ bv : Fin 3 → Fin 3, ∑ cv : Fin 3 → Fin 3,
      Algebra.trace F K
        (∏ t : Fin 3,
          ((Heilbronn.FrobeniusDigits.vandermondeSign
              (av t).val (bv t).val (cv t).val : K) *
            (a ^ (Nat.card F ^ (t : ℕ))) ^ (av t).val *
            (b ^ (Nat.card F ^ (t : ℕ))) ^ (bv t).val *
            (c ^ (Nat.card F ^ (t : ℕ))) ^ (cv t).val))
  have hD (a b c : K) :
      D a b c = Algebra.trace F K
        (algebraMap F K (Algebra.norm F ((b - a) * (c - a) * (c - b)))) := by
    calc
      D a b c = (3 : F) • Algebra.norm F ((b - a) * (c - a) * (c - b)) := by
        exact trace_vandermonde_digit_convolution hdim a b c
      _ = Algebra.trace F K
          (algebraMap F K (Algebra.norm F ((b - a) * (c - a) * (c - b)))) := by
        rw [trace_base_scalar, hdim]
        rfl
  change D x y z - D x z y + D y z x - D y x z + D z x y - D z y x = _
  rw [hD x y z, hD x z y, hD y z x, hD y x z, hD z x y, hD z y x]
  have hodd : Odd (Module.finrank F K) := by
    rw [hdim]
    exact (show Odd 3 by decide)
  exact giraudin_trace_vandermonde_identity hdim hodd x y z

/-- The parameter arithmetic agrees with the claimed rational exponent. -/
theorem eta_arithmetic :
    (let k : ℚ := 1260
     let s : ℚ := 419
     let γ : ℚ := 619515 / 619517
     let α : ℚ := γ + 42 + 249 * (k - 1) - 9 * s - 9/2
     2 * γ / α = 4 / 619519) := by norm_num

end Heilbronn.Encoding

#print axioms Heilbronn.Encoding.basis_linear_convolution
#print axioms Heilbronn.Encoding.powerBasis_linear_convolution
#print axioms Heilbronn.Encoding.galoisField3_power_trace_convolution
#print axioms Heilbronn.Encoding.galoisField3_source_trace_convolution
#print axioms Heilbronn.Encoding.sum_fin5_trace_index
#print axioms Heilbronn.Encoding.galoisField3_source_trace_indexed_convolution
#print axioms Heilbronn.Encoding.trace_vandermonde_digit_convolution
#print axioms Heilbronn.Encoding.alternating_trace_digit_identity
#print axioms Heilbronn.Encoding.galoisField3PowerBasis
#print axioms Heilbronn.Encoding.galoisField3PowerBasis_dim
#print axioms Heilbronn.Encoding.galoisField3Basis_eq_pow
#print axioms Heilbronn.Encoding.galoisField3Basis_repr_eq_powerBasis_repr
#print axioms Heilbronn.Encoding.galoisField3Basis_repr_algebraMap_zero
#print axioms Heilbronn.Encoding.galoisField3_norm_sq_digit_exponent
#print axioms Heilbronn.Encoding.galoisField3Basis_norm_sq_coordinate_zero
#print axioms Heilbronn.Encoding.galoisField3_top_digit_coordinate_zero
#print axioms Heilbronn.Encoding.trace_mul_algebraMap
#print axioms Heilbronn.Encoding.galoisField3_trace_theta_four_norm_sq
#print axioms Heilbronn.Encoding.galoisField3_row3_zero_term
#print axioms Heilbronn.Encoding.basis_trilinear_convolution
#print axioms Heilbronn.Encoding.galoisField3Basis
#print axioms Heilbronn.Encoding.galoisField3_trace_convolution
#print axioms Heilbronn.Encoding.vandermonde_nonzero
#print axioms Heilbronn.Encoding.norm_vandermonde_nonzero
#print axioms Heilbronn.Encoding.vandermonde_swap12
#print axioms Heilbronn.Encoding.vandermonde_swap23
#print axioms Heilbronn.Encoding.norm_vandermonde_swap12
#print axioms Heilbronn.Encoding.norm_vandermonde_swap23
#print axioms Heilbronn.Encoding.alternating_six_sum
#print axioms Heilbronn.Encoding.norm_vandermonde_six_sum
#print axioms Heilbronn.Encoding.giraudin_trace_vandermonde_identity
#print axioms Heilbronn.Encoding.vandermonde_frobenius_product
#print axioms Heilbronn.Encoding.eta_arithmetic


