-- Prove2me | Definitions.hex_97.hex_2a.Def_SQChunk012
-- name    : SQChunk012
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:14:00.378806+00:00
-- url     : https://prove2.me/theorems/972a777a-74b7-5568-984e-ca014d31ee17
-- title:
--   Square exponentiation chunk 12
-- statement:
--   Chunk 12 of the modular Lean proof of the square-exponentiation spectral problem, in topo order after SQChunk011.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_12.metadata.json.

import Definitions.hex_fc.hex_07.Def_SQChunk000
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Sphere.Interpolation -/
section
/-!
# Translation of a contraction at a nilpotent parameter

The negative binomial expansion truncates because the parameter is nilpotent.
All coefficients are integral and the proof uses no division.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset

variable {R : Type*} [CommRing R]

private theorem negative_binomial (x : R) (N : ℕ) (hx : x ^ N = 0) (q : ℕ) :
    (∑ j ∈ range N, x ^ j * (j + q).choose q) * (1 - x) ^ (q + 1) = 1 := by
  induction q with
  | zero => simpa [hx] using geom_sum_mul_neg x N
  | succ q ih =>
    let h (j : ℕ) := x ^ j * (j + q).choose (q + 1)
    have recu : (∑ j ∈ range N, x ^ j * (j + (q + 1)).choose (q + 1)) * (1 - x) =
        ∑ j ∈ range N, x ^ j * (j + q).choose q := by
      apply sub_eq_zero.mp
      rw [sum_mul, ← sum_sub_distrib]
      calc
        _ = ∑ j ∈ range N, (h j - h (j + 1)) := by
          apply sum_congr rfl
          intro j _
          unfold h
          rw [show j + 1 + q = j + (q + 1) by omega, ← Nat.add_assoc,
            Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
        _ = h 0 - h N := sum_range_sub' _ _
        _ = 0 := by simp [h, hx]
    rw [pow_succ', ← mul_assoc, recu, ih]

/-- Translation of the mode at the moving point against one fixed spectator. -/
theorem kernel_translate (u z a : R) (N m n : ℕ) (hu : u ^ N = 0) :
    (∑ f ∈ range N, u ^ (2 * f + 1) * (f.choose m : R) * ((f + n).choose n : R) * z ^ (f + n + 1) * a ^ (f - m)) *
        (1 - a * u ^ 2 * z) ^ (m + n + 1) = u ^ (2 * m + 1) * ((m + n).choose n : R) * z ^ (m + n + 1) := by
  let g (f : ℕ) := u ^ (2 * f + 1) * (f.choose m : R) * ((f + n).choose n : R) * z ^ (f + n + 1) * a ^ (f - m)
  have head : ∑ f ∈ range m, g f = 0 := by
    apply sum_eq_zero
    intro f hf
    simp [g, Nat.choose_eq_zero_of_lt (mem_range.mp hf)]
  have tail : ∑ j ∈ range m, g (N + j) = 0 := by
    apply sum_eq_zero
    intro j _
    unfold g
    rw [pow_eq_zero_of_le (by omega : N ≤ 2 * (N + j) + 1) hu]
    simp
  have shift : ∑ f ∈ range N, g f = ∑ j ∈ range N, g (m + j) := by
    rw [← add_zero (∑ f ∈ range N, g f), ← tail, ← sum_range_add, Nat.add_comm N m,
      sum_range_add, head, zero_add]
  let c := u ^ (2 * m + 1) * ((m + n).choose n : R) * z ^ (m + n + 1)
  have term (j : ℕ) : g (m + j) = c * ((a * u ^ 2 * z) ^ j * (j + (m + n)).choose (m + n)) := by
    have hc : (m + j).choose m * (m + j + n).choose n =
        (m + n).choose n * (j + (m + n)).choose (m + n) := by
      rw [show j + (m + n) = m + j + n by omega, Nat.mul_comm ((m + n).choose n),
        Nat.choose_mul (Nat.le_add_left n m)]
      simp [Nat.mul_comm]
    unfold g c
    rw [mul_assoc (u ^ _), ← Nat.cast_mul, hc, Nat.cast_mul,
      show 2 * (m + j) + 1 = 2 * m + 1 + 2 * j by omega, show m + j + n + 1 = m + n + 1 + j by omega,
      pow_add u (2 * m + 1), pow_add z (m + n + 1), mul_pow, mul_pow, pow_mul, Nat.add_sub_cancel_left]
    ring
  have hx : (a * u ^ 2 * z) ^ N = 0 := by
    rw [mul_pow, mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega : N ≤ 2 * N) hu, mul_zero, zero_mul]
  change (∑ f ∈ range N, g f) * _ = c
  rw [shift]
  simp_rw [term]
  rw [← mul_sum, mul_assoc, negative_binomial _ _ hx, mul_one]

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# The two binomial transforms at the middle site

Vandermonde's identity and a finite difference of a row of Pascal's
triangle give integral identities, valid also after reduction modulo two.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset

theorem binom_forward (K : Type*) [CommRing K] (m b : ℕ) :
    (∑ f ∈ range (m + 1), (m.choose f : K) * b.choose f) = (b + m).choose m := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  apply sum_congr rfl
  intro f hf
  rw [Nat.choose_symm (mem_range_succ_iff.mp hf), Nat.cast_mul, mul_comm]

/-- A signed difference raises the offset of the lower binomial index by one. -/
theorem binom_difference (K : Type*) [CommRing K] (m b d : ℕ) :
    (∑ f ∈ range (m + 1), (m.choose f : K) * ((-1) ^ f * (b + f).choose (f + d))) =
      (-1 : K) ^ m * b.choose (m + d) := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    rw [sum_choose_succ_mul (fun f _ => (-1 : K) ^ f * (b + f).choose (f + d)) m,
      ← sum_add_distrib]
    calc
      _ = -(∑ f ∈ range (m + 1), (m.choose f : K) * ((-1) ^ f * (b + f).choose (f + (d + 1)))) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro f _
        rw [show f + 1 + d = (f + d) + 1 by omega, ← Nat.add_assoc b f 1, Nat.choose_succ_succ,
          Nat.cast_add, pow_succ, ← Nat.add_assoc f d 1]
        ring
      _ = _ := by rw [ih, pow_succ, show m + 1 + d = m + (d + 1) by omega]; ring

theorem binom_backward (K : Type*) [CommRing K] (m b : ℕ) :
    (∑ f ∈ range (m + 1), (-1 : K) ^ f * m.choose f * (b + f).choose f) =
      (-1 : K) ^ m * b.choose m := by
  simpa only [Nat.add_zero, mul_left_comm, mul_assoc] using binom_difference K m b 0

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# The three-point fermion kernel

The points are zero, one and infinity. The infinity pairing uses the
ordinary dual basis, with no factor of a square root of minus one.
`dual` denotes a triangular change of modes at the middle point.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

abbrev Mode (r : ℕ) := Fin r × ℕ

/-- Twice the energy of a word of generators. -/
def energy {r : ℕ} (x : List (Mode r)) : ℕ :=
  (x.map fun i => 2 * i.2 + 1).sum

inductive Chart
  | origin | middle | dual | infinity
  deriving DecidableEq

def Chart.reflect : Chart → Chart
  | .origin => .infinity
  | .middle => .dual
  | .dual => .middle
  | .infinity => .origin

abbrev Mark (r : ℕ) := Chart × Mode r

variable (R : Type*) [CommRing R] {r : ℕ}

private def near (l m : ℕ) : R := (-1) ^ m * (l + m).choose m

private def kernel (s t : Chart) (l m : ℕ) : R :=
  match s, t with
  | .origin, .middle => near R l m
  | .middle, .origin => -near R m l
  | .origin, .infinity => if l = m then 1 else 0
  | .infinity, .origin => -(if l = m then 1 else 0)
  | .middle, .infinity => m.choose l
  | .infinity, .middle => -(l.choose m : R)
  | .origin, .dual => l.choose m
  | .dual, .origin => -(m.choose l : R)
  | .dual, .infinity => near R m l
  | .infinity, .dual => -near R l m
  | _, _ => 0

def pairing (x y : Mark r) : R :=
  if x.2.1 = y.2.1 then kernel R x.1 y.1 x.2.2 y.2.2 else 0

theorem pairing_self (x : Mark r) : pairing R x x = 0 := by
  obtain ⟨s, x⟩ := x
  cases s <;> simp [pairing, kernel]

theorem pairing_skew (x y : Mark r) : pairing R y x = -pairing R x y := by
  obtain ⟨s, i, l⟩ := x
  obtain ⟨t, j, m⟩ := y
  by_cases h : i = j
  · subst j
    cases s <;> cases t <;> simp [pairing, kernel, eq_comm]
  · simp [pairing, h, Ne.symm h]

def reflect (x : Mark r) : Mark r := (x.1.reflect, x.2)

theorem pairing_reflect (x y : Mark r) :
    pairing R (reflect x) (reflect y) = -pairing R x y := by
  obtain ⟨s, i, l⟩ := x
  obtain ⟨t, j, m⟩ := y
  by_cases h : i = j
  · subst j
    cases s <;> cases t <;> simp [pairing, kernel, reflect, Chart.reflect] <;> rfl
  · simp [pairing, reflect, h]

def lower (m f : ℕ) : R := (-1) ^ m * m.choose f

/-- The reflected modes are integral combinations of modes of no greater
energy. Both binomial identities hold after reduction in any characteristic. -/
theorem pairing_lower (x : Mode r) (y : Mark r) :
    pairing R (.dual, x) y = ∑ f ∈ Finset.range (x.2 + 1),
      lower R x.2 f * pairing R (.middle, x.1, f) y := by
  obtain ⟨i, m⟩ := x
  obtain ⟨t, j, b⟩ := y
  by_cases h : i = j
  · subst j
    cases t <;> simp only [pairing, kernel, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · simp only [near, lower]
      have he (f : ℕ) :
          (-1 : R) ^ m * m.choose f * -((-1) ^ f * (b + f).choose f) =
            -((-1) ^ m) * ((-1) ^ f * m.choose f * (b + f).choose f) := by ring
      simp_rw [he]
      rw [← Finset.mul_sum, binom_backward, neg_mul, ← mul_assoc, ← mul_pow]
      simp
    · simp only [near, lower, mul_assoc, ← Finset.mul_sum, binom_forward]
  · simp [pairing, h]

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# The sphere kernel and motion of one site

A mode contraction is polynomial in the reciprocal separation. For a
nilpotent displacement `u²`, the translated separation can be inverted
exactly by a finite geometric sum.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset

variable {R : Type*} [CommRing R] {F : Type*} [Field F] {r : ℕ}

def coeff (x y : Mode r) (z : R) : R :=
  if x.1 = y.1 then (-1) ^ y.2 * (x.2 + y.2).choose y.2 * z ^ (x.2 + y.2 + 1) else 0

def shift (u z : R) (N : ℕ) := z * ∑ i ∈ range N, (u ^ 2 * z) ^ i

def shifted (u z a : R) (N : ℕ) := z * ∑ i ∈ range N, (a * u ^ 2 * z) ^ i

abbrev Site (F : Type*) (r : ℕ) := F × Mode r

def fieldKernel (x y : Site F r) : F := coeff x.2 y.2 (y.1 - x.1)⁻¹

theorem coeff_skew (x y : Mode r) (z : R) : coeff y x (-z) = -coeff x y z := by
  unfold coeff
  by_cases h : x.1 = y.1
  · rw [if_pos h.symm, if_pos h, Nat.add_comm y.2 x.2, Nat.choose_symm_add, neg_pow z]
    have hs : (-1 : R) ^ x.2 * (-1) ^ (x.2 + y.2 + 1) = -(-1) ^ y.2 := by
      rw [pow_succ, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]
      simp
    rw [mul_mul_mul_comm, hs, neg_mul, mul_assoc]
  · rw [if_neg (Ne.symm h), if_neg h, neg_zero]

theorem fieldKernel_skew (x y : Site F r) : fieldKernel y x = -fieldKernel x y := by
  unfold fieldKernel
  rw [← neg_sub y.1 x.1, inv_neg, coeff_skew]

theorem fieldKernel_self (x : Site F r) : fieldKernel x x = 0 := by
  simp [fieldKernel, coeff, pow_succ]

private theorem geom_inv (u z a : R) (N : ℕ) (hu : u ^ N = 0) :
    (∑ i ∈ range N, (a * u ^ 2 * z) ^ i) * (1 - a * u ^ 2 * z) = 1 := by
  rw [geom_sum_mul_neg, mul_pow, mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega : N ≤ 2 * N) hu,
    mul_zero, zero_mul, sub_zero]

theorem shifted_mul (u z a : R) (N : ℕ) (hu : u ^ N = 0) : shifted u z a N * (1 - a * u ^ 2 * z) = z := by
  rw [shifted, mul_assoc, geom_inv u z a N hu, mul_one]

/-- Expand the moving mode at the center, with its doubled-energy weight. -/
theorem coeff_shifted (u z a : R) (N : ℕ) (hu : u ^ N = 0) (x y : Mode r) :
    u ^ (2 * x.2 + 1) * coeff x y (shifted u z a N) =
      ∑ f ∈ range N, u ^ (2 * f + 1) * (f.choose x.2 : R) * a ^ (f - x.2) * coeff (x.1, f) y z := by
  by_cases h : x.1 = y.1
  · let G := ∑ i ∈ range N, (a * u ^ 2 * z) ^ i
    let d := x.2 + y.2 + 1
    have hi : (1 - a * u ^ 2 * z) ^ d * G ^ d = 1 := by
      rw [← mul_pow, mul_comm, geom_inv u z a N hu, one_pow]
    let T := ∑ f ∈ range N, u ^ (2 * f + 1) * (f.choose x.2 : R) * (f + y.2).choose y.2 * z ^ (f + y.2 + 1) * a ^ (f - x.2)
    have ht : T * (1 - a * u ^ 2 * z) ^ d = u ^ (2 * x.2 + 1) * ((x.2 + y.2).choose y.2 : R) * z ^ d :=
      kernel_translate u z a N x.2 y.2 hu
    simp only [coeff, if_pos h]
    calc
      _ = (-1) ^ y.2 * ((u ^ (2 * x.2 + 1) * ((x.2 + y.2).choose y.2 : R) * z ^ d) * G ^ d) := by
        unfold shifted G d
        rw [mul_pow]
        ring
      _ = (-1) ^ y.2 * T := by rw [← ht, mul_assoc T, hi, mul_one]
      _ = _ := by
        unfold T
        rw [mul_sum]
        apply sum_congr rfl
        intro f _
        ring
  · simp [coeff, h]

theorem coeff_shift (u z : R) (N : ℕ) (hu : u ^ N = 0) (x y : Mode r) :
    u ^ (2 * x.2 + 1) * coeff x y (shift u z N) =
      ∑ f ∈ range N, (u ^ (2 * f + 1) * (f.choose x.2 : R)) * coeff (x.1, f) y z := by
  simpa only [shift, shifted, one_mul, one_pow, mul_one] using coeff_shifted u z 1 N hu x y

theorem shift_mul (u z : R) (N : ℕ) (hu : u ^ N = 0) : shift u z N * (1 - u ^ 2 * z) = z := by
  simpa only [shift, shifted, one_mul] using shifted_mul u z 1 N hu

/-- Composing displacements of the reciprocal separation adds their offsets. -/
theorem shifted_add (u z a b : R) (N : ℕ) (hu : u ^ N = 0) :
    shifted u (shifted u z a N) b N = shifted u z (a + b) N := by
  let z' := shifted u z a N
  have ha : z' * (1 - a * u ^ 2 * z) = z := shifted_mul _ _ _ _ hu
  have hprod : (1 - b * u ^ 2 * z') * (1 - a * u ^ 2 * z) = 1 - (a + b) * u ^ 2 * z := by
    rw [sub_mul, one_mul, mul_assoc (b * u ^ 2), ha]
    ring
  have hab : shifted u z' b N * (1 - (a + b) * u ^ 2 * z) = z := by
    rw [← hprod, ← mul_assoc, shifted_mul _ _ _ _ hu, ha]
  let G := ∑ i ∈ range N, ((a + b) * u ^ 2 * z) ^ i
  change shifted u z' b N = z * G
  rw [← hab, mul_assoc, mul_comm (1 - _) G, geom_inv u z (a + b) N hu, mul_one]

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
/-!
# Interpolation at auxiliary marks

Clearing common denominators converts vanishing at the auxiliary marks to
a polynomial identity. Evaluating it at a pole of maximal order isolates
one coefficient. This argument works in every characteristic.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset Polynomial

variable {F A B : Type*} [Field F] [Fintype A]

theorem span_of_separates (v : B → A → F)
    (h : ∀ c : A → F, (∀ b, ∑ i, c i * v b i = 0) → c = 0) :
    Submodule.span F (Set.range v) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨φ, hφ, hz⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn)
    inferInstance
  let c i := φ (Pi.basisFun F A i)
  have he (x : A → F) : ∑ i, c i * x i = φ x := by
    conv_rhs => rw [← (Pi.basisFun F A).sum_repr x, map_sum]
    simp only [map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm, c]
  have hc : c = 0 := h c fun b => by
    rw [he, ← Submodule.mem_bot F, ← hz]
    exact ⟨v b, Submodule.subset_span ⟨b, rfl⟩, rfl⟩
  apply hφ
  apply LinearMap.ext
  intro x
  simp [← he, hc]

/-- The total pole order suffices, even if the bound varies by site. -/
theorem cauchy_span_degrees [Fintype B] (a : A ↪ F × ℕ) (z : B ↪ F)
    (V : Finset F) (q : F → ℕ) (hV : ∀ i, (a i).1 ∈ V) (ha : ∀ i, (a i).2 < q (a i).1)
    (hz : ∀ j i, z j ≠ (a i).1) (hcard : (∑ x ∈ V, q x) ≤ Fintype.card B) :
    Submodule.span F (Set.range (fun j i => (z j - (a i).1)⁻¹ ^ ((a i).2 + 1))) = ⊤ := by
  classical
  apply span_of_separates
  intro c hc
  by_contra hne
  let s := univ.filter fun i => c i ≠ 0
  have hs : s.Nonempty := by
    contrapose! hne
    funext i
    have : i ∉ s := by rw [hne]; simp
    simpa [s] using this
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun t => (a t).2) hs
  let d := Function.update q (a i).1 ((a i).2 + 1)
  have hdi : d (a i).1 = (a i).2 + 1 := Function.update_self _ _ _
  have hdq (x : F) : d x ≤ q x := by
    by_cases h : x = (a i).1
    · subst x; rw [hdi]; exact ha i
    · simp [d, h]
  let m j := d (a j).1 - ((a j).2 + 1)
  have hm (j : A) (hj : j ∈ s) : (a j).2 + 1 + m j = d (a j).1 := by
    apply Nat.add_sub_of_le
    by_cases h : (a j).1 = (a i).1
    · rw [h, hdi]; exact Nat.succ_le_succ (hmax j hj)
    · rw [show d (a j).1 = q (a j).1 from Function.update_of_ne h _ _]; exact ha j
  let p (j : A) := C (c j) * (X - C (a j).1) ^ (m j) *
    ∏ x ∈ V.erase (a j).1, (X - C x) ^ d x
  let P := ∑ j ∈ s, p j
  have hdeg (x : F) (k : ℕ) : ((X - C x) ^ k).natDegree = k := by
    rw [Polynomial.natDegree_pow, natDegree_X_sub_C, mul_one]
  have hpdeg (j : A) (hj : j ∈ s) : (p j).natDegree < ∑ x ∈ V, q x := calc
    _ ≤ m j + ∑ x ∈ V.erase (a j).1, d x := by
      apply natDegree_mul_le.trans
      apply Nat.add_le_add
      · exact (natDegree_C_mul_le _ _).trans_eq (hdeg _ _)
      · refine (natDegree_prod_le _ _).trans_eq ?_
        simp only [hdeg]
    _ < ∑ x ∈ V, d x := by
      rw [← add_sum_erase V d (hV j)]
      have := hm j hj
      omega
    _ ≤ _ := sum_le_sum fun x _ => hdq x
  have hd : P.natDegree < ∑ x ∈ V, q x := by
    have hb : P.natDegree ≤ (∑ x ∈ V, q x) - 1 :=
      natDegree_sum_le_of_forall_le _ _ (fun j hj => Nat.le_sub_one_of_lt (hpdeg j hj))
    have := hpdeg i hi
    omega
  have ev (x : F) (j : A) :
      (p j).eval x = c j * (x - (a j).1) ^ (m j) *
        ∏ y ∈ V.erase (a j).1, (x - y) ^ d y := by
    simp [p, eval_prod]
  have he (b : B) : P.eval (z b) = 0 := by
    have hc' : ∑ j ∈ s, c j * (z b - (a j).1)⁻¹ ^ ((a j).2 + 1) = 0 := by
      rw [← hc b]
      apply sum_subset (subset_univ _)
      intro j _ hj
      have : c j = 0 := by simpa [s] using hj
      simp [this]
    rw [show P = ∑ j ∈ s, p j from rfl, eval_finsetSum]
    calc
      _ = (∑ j ∈ s, c j * (z b - (a j).1)⁻¹ ^ ((a j).2 + 1)) *
          ∏ x ∈ V, (z b - x) ^ d x := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j hj
        have hp : (z b - (a j).1) ^ d (a j).1 =
            (z b - (a j).1) ^ ((a j).2 + 1) * (z b - (a j).1) ^ (m j) := by
          rw [← pow_add, hm j hj]
        rw [ev, ← mul_prod_erase V (fun x => (z b - x) ^ d x) (hV j), hp, inv_pow]
        simp only [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.mpr (hz b j)))]
      _ = 0 := by rw [hc', zero_mul]
  have hp := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P z.injective he (hd.trans_le hcard)
  have hv : P.eval (a i).1 = (p i).eval (a i).1 := by
    rw [show P = ∑ j ∈ s, p j from rfl, eval_finsetSum]
    apply sum_eq_single_of_mem i hi
    intro j hj hji
    rw [ev]
    by_cases h : (a j).1 = (a i).1
    · have hn : (a j).2 ≠ (a i).2 := fun he => hji (a.injective (Prod.ext h he))
      have hmj : m j ≠ 0 := by have := hm j hj; rw [h, hdi] at this; omega
      simp [h, hmj]
    · rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm h, hV i⟩) (by simp [hdi]), mul_zero]
  have hn : (p i).eval (a i).1 ≠ 0 := by
    rw [ev, show m i = 0 by simp [m, hdi], pow_zero, mul_one]
    refine mul_ne_zero (mem_filter.mp hi).2 (prod_ne_zero_iff.mpr ?_)
    intro x hx
    exact pow_ne_zero _ (sub_ne_zero.mpr (mem_erase.mp hx).1.symm)
  exact hn (by rw [← hv, hp, eval_zero])

/-- Sufficiently many pole-free evaluations span all covectors on distinct
pairs of a pole and a mode. The bound on the number of points is polynomial. -/
theorem cauchy_span [Fintype B] (a : A ↪ F × ℕ) (z : B ↪ F) (q : ℕ)
    (ha : ∀ i, (a i).2 < q) (hz : ∀ j i, z j ≠ (a i).1)
    (hcard : (1 + Fintype.card A) * q < Fintype.card B) :
    Submodule.span F (Set.range (fun j i => (z j - (a i).1)⁻¹ ^ ((a i).2 + 1))) = ⊤ := by
  classical
  let V := univ.image (fun i => (a i).1)
  apply cauchy_span_degrees a z V (fun _ => q) (fun j => mem_image_of_mem _ (mem_univ j)) ha hz
  simp only [sum_const, Nat.nsmul_eq_mul]
  exact (Nat.mul_le_mul_right q (card_image_le.trans (Nat.le_add_left _ _))).trans hcard.le

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Encode -/
/-!
# Encoding finite internal states

A bundle has its own finite alphabet and an injective binary code.
The local table gives zero to invalid codes. This preserves the
contraction even when an alphabet is empty or a bundle has width zero.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Classical Finset

def binaryCode (X : Type) [Fintype X] (n : ℕ) (h : Fintype.card X ≤ 2 ^ n) :
    X ↪ (Fin n → Bool) := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h))

structure Bundled (F : Type) (a b : Wire) where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  state : E → Type
  [fs : ∀ e, Fintype (state e)]
  width : E → ℕ
  code : ∀ e, state e ↪ (Fin (width e) → Bool)
  src : E → V
  dst : E → V
  left : slots a → V
  right : slots b → V
  station : V → Val a → Val b → (∀ e, state e) → F
  locality : ∀ v x y z x' y' z',
    (∀ i, left i = v → bits a x i = bits a x' i) →
    (∀ i, right i = v → bits b y i = bits b y' i) →
    (∀ e, src e = v ∨ dst e = v → z e = z' e) →
    station v x y z = station v x' y' z'

attribute [instance] Bundled.fv Bundled.fe Bundled.fs

namespace Bundled
variable {F : Type} {a b : Wire} (G : Bundled F a b)

abbrev Bit := Σ e, Fin (G.width e)
abbrev State := ∀ e, G.state e

def pack (s : G.State) (i : G.Bit) : Bool := G.code i.1 (s i.1) i.2

theorem pack_injective : Function.Injective G.pack := by
  intro x y h
  funext e
  exact (G.code e).injective (funext fun k => congrFun h ⟨e, k⟩)

def eval [Field F] (x : Val a) (y : Val b) := ∑ s : G.State, ∏ v, G.station v x y s

def incoming : slots a ⊕ G.Bit → G.V := Sum.elim G.left (fun i => G.src i.1)
def outgoing : slots b ⊕ G.Bit → G.V := Sum.elim G.right (fun i => G.dst i.1)

private def Valid (v : G.V) (x : slots a ⊕ G.Bit → Bool) (y : slots b ⊕ G.Bit → Bool)
    (s : G.State) : Prop :=
  (∀ i, G.src i.1 = v → G.pack s i = x (.inr i)) ∧
  (∀ i, G.dst i.1 = v → G.pack s i = y (.inr i))

variable [Field F]

def weight (v : G.V) (x : slots a ⊕ G.Bit → Bool) (y : slots b ⊕ G.Bit → Bool) : F :=
  if h : ∃ s, G.Valid v x y s then
    G.station v ((bits a).symm (x ∘ .inl)) ((bits b).symm (y ∘ .inl)) h.choose
  else 0

private theorem weight_read (v : G.V) {x y} {s : G.State} (h : G.Valid v x y s) :
    G.weight v x y = G.station v ((bits a).symm (x ∘ .inl)) ((bits b).symm (y ∘ .inl)) s := by
  have hs : ∃ s, G.Valid v x y s := ⟨s, h⟩
  rw [weight, dif_pos hs]
  apply G.locality _ _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  intro e he
  apply (G.code e).injective
  funext i
  rcases he with he | he
  · exact (hs.choose_spec.1 ⟨e, i⟩ he).trans (h.1 ⟨e, i⟩ he).symm
  · exact (hs.choose_spec.2 ⟨e, i⟩ he).trans (h.2 ⟨e, i⟩ he).symm

theorem local_weight : Diagram.Local G.incoming G.outgoing G.weight := by
  intro v x y x' y' hx hy
  have he (s : G.State) : G.Valid v x y s ↔ G.Valid v x' y' s := by
    constructor
    · exact fun h => ⟨fun i hi => (h.1 i hi).trans (hx (.inr i) hi),
        fun i hi => (h.2 i hi).trans (hy (.inr i) hi)⟩
    · exact fun h => ⟨fun i hi => (h.1 i hi).trans (hx (.inr i) hi).symm,
        fun i hi => (h.2 i hi).trans (hy (.inr i) hi).symm⟩
  by_cases h : ∃ s, G.Valid v x y s
  · obtain ⟨s, hs⟩ := h
    rw [G.weight_read v hs, G.weight_read v ((he s).mp hs)]
    apply G.locality
    · simpa [incoming] using fun i hi => hx (.inl i) hi
    · simpa [outgoing] using fun i hi => hy (.inl i) hi
    · exact fun _ _ => rfl
  · simp only [weight, ← he, dif_neg h]

abbrev diagram := Diagram.ofLocal G.incoming G.outgoing G.weight

theorem source (e : G.Bit) : G.diagram.source e = G.src e.1 := rfl

theorem target (e : G.Bit) : G.diagram.target e = G.dst e.1 := rfl

theorem vertex (x : Val a) (y : Val b) (s : G.State) (v : G.V) :
    G.diagram.vertex x y (G.pack s) v = G.station v x y s := by
  rw [Diagram.vertex_ofLocal _ _ _ G.local_weight, G.weight_read v (s := s)]
  · simp [Function.comp_def]
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem invalid (x : Val a) (y : Val b) (z : G.Bit → Bool) (h : z ∉ Set.range G.pack) :
    ∏ v : G.V, G.diagram.vertex x y z v = 0 := by
  by_contra! hn
  have he (e : G.E) : ∃ t, ∀ k, G.code e t k = z ⟨e, k⟩ := by
    have hv := prod_ne_zero_iff.mp hn (G.src e) (mem_univ _)
    rw [Diagram.vertex_ofLocal _ _ _ G.local_weight, weight] at hv
    split_ifs at hv with hs
    · exact ⟨hs.choose e, fun k => hs.choose_spec.1 ⟨e, k⟩ rfl⟩
    · contradiction
  choose s hs using he
  exact h ⟨s, funext fun i => hs i.1 i.2⟩

theorem eval_diagram : G.diagram.eval = G.eval := by
  funext x y
  unfold Diagram.eval
  symm
  calc
    G.eval x y = ∑ z ∈ univ.image G.pack, ∏ v : G.V, G.diagram.vertex x y z v := by
      rw [sum_image G.pack_injective.injOn]
      simp only [vertex, eval]
    _ = _ := sum_subset (subset_univ _) (fun z _ hz => G.invalid x y z (by simpa using hz))
    _ = _ := by congr!

omit [Field F] in
theorem card_bits (p : G.E → Prop) [DecidablePred p] :
    Fintype.card {i : G.Bit // p i.1} = ∑ e, if p e then G.width e else 0 := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  by_cases he : p e <;> simp [he]

omit [Field F] in
private theorem card_end {I : Type} [Fintype I] (p : I → G.V) (q : G.E → G.V) (v : G.V) :
    Fintype.card {i : I ⊕ G.Bit // Sum.elim p (fun j => q j.1) i = v} =
      Fintype.card {i // p i = v} + ∑ e, if q e = v then G.width e else 0 := by
  rw [← G.card_bits (fun e => q e = v)]
  simp only [Fintype.card_subtype, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr!

def arity (v : G.V) : ℕ :=
  Fintype.card {i // G.left i = v} + Fintype.card {i // G.right i = v} +
    (∑ e, if G.src e = v then G.width e else 0) + (∑ e, if G.dst e = v then G.width e else 0)

theorem arity_diagram (v : G.V) : G.diagram.arity v = G.arity v := by
  rw [Diagram.arity_ofLocal]
  unfold incoming outgoing arity
  rw [G.card_end, G.card_end]
  omega

theorem divisible (v w : G.V) (u : ℕ) (h : ∀ e, G.src e = v → G.dst e = w → u ∣ G.width e) :
    u ∣ Fintype.card {i : G.diagram.E // G.diagram.source i = v ∧ G.diagram.target i = w} := by
  rw [show Fintype.card {i : G.diagram.E // G.diagram.source i = v ∧ G.diagram.target i = w} =
    ∑ e, if G.src e = v ∧ G.dst e = w then G.width e else 0 from
      G.card_bits (fun e => G.src e = v ∧ G.dst e = w)]
  apply dvd_sum
  intro e _
  split_ifs with he
  · exact h e he.1 he.2
  · exact dvd_zero _

end Bundled
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Trie -/
/-!
# A common binary tree for each host position

At a core position edges for different neighbors share a prefix tree.
At a frozen position each neighbor has a separate path from the root.
Thus a frozen station of large arity need not send all its bits through
one core relay. All potential relay positions are fixed by the host.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Classical Finset

abbrev Address (d : ℕ) := Fin d → Bool
abbrev Relay (V : Type) (d : ℕ) := V × Fin (d + 1) × Address d
abbrev Node (V : Type) (d : ℕ) := V ⊕ Relay V d

theorem node_count (V : Type) [Fintype V] (d : ℕ) :
    Fintype.card (Node V d) = (1 + (d + 1) * 2 ^ d) * Fintype.card V := by
  simp [Node, Relay, Address]
  ring

/-- Each potential neighbor gets its own address. -/
structure Trie (V : Type) (d : ℕ) where
  frozen : V → Prop
  near : V → Finset V
  symm : ∀ u v, u ∈ near v → v ∈ near u
  code : V → V → Address d
  inject : ∀ v, Set.InjOn (code v) (near v)

namespace Trie
variable {V : Type} {d : ℕ}

def make (frozen : V → Prop) (near : V → Finset V)
    (hs : ∀ u v, u ∈ near v → v ∈ near u) (hd : ∀ v, (near v).card ≤ 2 ^ d) : Trie V d where
  frozen := frozen
  near := near
  symm := hs
  code v u := if h : u ∈ near v then
    binaryCode ↥(near v) d (by simpa using hd v) ⟨u, h⟩ else fun _ => false
  inject v u hu w hw he := by
    change u ∈ near v at hu
    change w ∈ near v at hw
    simp only [dif_pos hu, dif_pos hw] at he
    exact congrArg Subtype.val ((binaryCode _ _ _).injective he)

variable (T : Trie V d)

def fixed : Node V d → Prop := Sum.elim T.frozen (fun _ => False)

def peer (v : V) (c : Address d) : V :=
  if h : ∃ w ∈ T.near v, T.code v w = c then h.choose else v

theorem peer_code {v w : V} (hw : w ∈ T.near v) : T.peer v (T.code v w) = w := by
  have h : ∃ u ∈ T.near v, T.code v u = T.code v w := ⟨w, hw, rfl⟩
  rw [peer, dif_pos h]
  exact T.inject v h.choose_spec.1 hw h.choose_spec.2

private def mask (c : Address d) (j : ℕ) : Address d :=
  fun i => if i.val < j then c i else false

def address (v w : V) (j : Fin (d + 1)) :=
  if T.frozen v then T.code v w else mask (T.code v w) j

def branch (v w : V) (j : Fin (d + 1)) : Relay V d := (v, j, T.address v w j)

theorem address_last (v w : V) : T.address v w (Fin.last d) = T.code v w := by
  have h : mask (T.code v w) d = T.code v w := funext fun i => if_pos i.isLt
  simp [address, h]

private def up (v : V) (j : Fin (d + 1)) (c : Address d) : Node V d :=
  Fin.cases (.inl v) (fun i => .inr (v, i.castSucc, if T.frozen v then c else mask c i)) j

private def down (v : V) (j : Fin (d + 1)) (c : Address d) (b : Bool) : Node V d :=
  Fin.lastCases (.inr (T.branch (T.peer v c) v (Fin.last d)))
    (fun i => .inr (v, i.succ, if T.frozen v then c else Function.update c i b)) j

private theorem up_branch (v w : V) (j : Fin d) :
    T.up v j.succ (T.address v w j.succ) = .inr (T.branch v w j.castSucc) := by
  simp only [up, Fin.cases_succ, branch, address]
  by_cases h : T.frozen v
  · simp [h]
  · simp only [if_neg h]
    congr 3
    funext i
    simp only [mask, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega

private theorem down_branch (v w : V) (j : Fin d) :
    T.down v j.castSucc (T.address v w j.castSucc) (T.code v w j) = .inr (T.branch v w j.succ) := by
  simp only [down, Fin.lastCases_castSucc, branch, address]
  by_cases h : T.frozen v
  · simp [h]
  · simp only [if_neg h]
    congr 3
    funext i
    by_cases he : i = j
    · subst i; simp [mask]
    · rw [Function.update_of_ne he]
      simp only [mask, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | rfl | omega

private def possible : Node V d → Finset (Node V d)
  | .inl v => if T.frozen v then univ.image (fun c : Address d => .inr (v, 0, c))
    else {.inr (v, 0, fun _ => false)}
  | .inr (v, j, c) => {T.up v j c, T.down v j c false, T.down v j c true}

def adj (x : Node V d) := (T.possible x).filter (fun y => x ∈ T.possible y)

def core (x : Node V d) := (T.adj x).filter (fun y => ¬ T.fixed x ∧ ¬ T.fixed y)

theorem adj_symm {x y : Node V d} : y ∈ T.adj x → x ∈ T.adj y := by
  simp [adj, and_comm]

theorem core_symm {x y : Node V d} (h : y ∈ T.core x) : x ∈ T.core y := by
  obtain ⟨h, hx, hy⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨T.adj_symm h, hy, hx⟩

theorem separate {v w : Node V d} (h : w ∈ T.adj v) : ¬ (T.fixed v ∧ T.fixed w) := by
  rintro ⟨hv, hw⟩
  cases v with
  | inr _ => exact hv
  | inl v =>
    cases w with
    | inr _ => exact hw
    | inl w =>
      change T.frozen v at hv
      have := (mem_filter.mp h).1
      simp [possible, hv] at this

private theorem relay_degree (v : Relay V d) : (T.adj (.inr v)).card ≤ 3 := by
  obtain ⟨u, j, c⟩ := v
  refine (card_filter_le _ _).trans ?_
  unfold possible
  have hh := card_insert_le (T.down u j c false) {T.down u j c true}
  simp only [card_singleton] at hh
  exact (card_insert_le _ _).trans (by omega)

theorem degree (v : Node V d) : (T.adj v).card ≤ max 3 (2 ^ d) := by
  cases v with
  | inl v =>
    refine (card_filter_le _ _).trans ?_
    simp only [possible]
    split_ifs
    · apply le_trans card_image_le
      simp [Address]
    · simp
  | inr v => exact (T.relay_degree v).trans (le_max_left _ _)

theorem core_degree (v : Node V d) : (T.core v).card ≤ 3 := by
  cases v with
  | inl v =>
    by_cases h : T.frozen v
    · simp [core, fixed, h]
    · refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
      simp [possible, h]
  | inr v => exact (card_filter_le _ _).trans (T.relay_degree v)

private theorem mem_up (v : V) (j : Fin (d + 1)) (c : Address d) :
    T.up v j c ∈ T.possible (.inr (v, j, c)) := mem_insert_self _ _

private theorem mem_down (v : V) (j : Fin (d + 1)) (c : Address d) (b : Bool) :
    T.down v j c b ∈ T.possible (.inr (v, j, c)) := by cases b <;> simp [possible]

theorem root (v w : V) : .inr (T.branch v w 0) ∈ T.adj (.inl v) := by
  apply mem_filter.mpr
  refine ⟨?_, T.mem_up v 0 (T.address v w 0)⟩
  by_cases h : T.frozen v
  · simp [possible, h, branch]
  · have he : mask (T.code v w) 0 = fun _ => false := by funext i; simp [mask]
    simp [possible, h, branch, address, he]

theorem edge (v w : V) (j : Fin d) :
    .inr (T.branch v w j.succ) ∈ T.adj (.inr (T.branch v w j.castSucc)) := by
  apply mem_filter.mpr
  constructor
  · rw [← T.down_branch]
    exact T.mem_down _ _ _ _
  · rw [← T.up_branch]
    exact T.mem_up _ _ _

private theorem end_mem {v w : V} (h : w ∈ T.near v) :
    .inr (T.branch w v (Fin.last d)) ∈ T.possible (.inr (T.branch v w (Fin.last d))) := by
  have he := T.mem_down v (Fin.last d) (T.address v w (Fin.last d)) false
  simpa only [down, Fin.lastCases_last, branch, address_last, T.peer_code h] using he

theorem join {v w : V} (h : w ∈ T.near v) :
    .inr (T.branch w v (Fin.last d)) ∈ T.adj (.inr (T.branch v w (Fin.last d))) :=
  mem_filter.mpr ⟨T.end_mem h, T.end_mem (T.symm w v h)⟩

end Trie
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Tagged.Tags -/
section
/-! # Independent flags on a binary tree of records -/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {a b c : Wire}

def mapRows (f : Val a → Val b) : (w : ℕ) → Val (tree w a) → Val (tree w b)
  | 0, x => f x
  | w + 1, x => (mapRows f w x.1, mapRows f w x.2)

def zipRows (f : Val a → Val b → Val c) :
    (w : ℕ) → Val (tree w a) → Val (tree w b) → Val (tree w c)
  | 0, x, y => f x y
  | w + 1, x, y => (zipRows f w x.1 y.1, zipRows f w x.2 y.2)

/-- A false flag retains a real record with weight minus one.
A true flag marks it as a dummy with weight one. -/
def sign (F : Type) [Field F] : (w : ℕ) → Val (tree w .bit) → F
  | 0, z => if z = true then 1 else -1
  | w + 1, z => sign F w z.1 * sign F w z.2

def tested (E : Val .bit → Val a → Val b) (w : ℕ) (A B : Val (tree w a))
    (z : Val (tree w .bit)) : Val (tree (w + 1) b) :=
  (mapRows (E false) w B, zipRows E w z A)

def permuted (F : Type) [Field F] (w : ℕ) (A B : Val (tree w a)) : F :=
  if (flatten w B).Perm (flatten w A) then 1 else 0

theorem length_flatten (w : ℕ) (x : Val (tree w a)) : (flatten w x).length = 2 ^ w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [flatten, ih, pow_succ, mul_two]

theorem flatten_mapRows (f : Val a → Val b) (w : ℕ) (x : Val (tree w a)) :
    flatten w (mapRows f w x) = (flatten w x).map f := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [flatten, mapRows, List.map_append, ih]

theorem mem_zipRows (f : Val a → Val b → Val c) (w : ℕ)
    (x : Val (tree w a)) (y : Val (tree w b)) {v : Val c}
    (h : v ∈ flatten w (zipRows f w x y)) :
    ∃ p ∈ flatten w x, ∃ q ∈ flatten w y, f p q = v := by
  induction w with
  | zero => exact ⟨x, by simp [flatten], y, by simp [flatten], (List.mem_singleton.mp h).symm⟩
  | succ w ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨p, hp, q, hq, he⟩ := ih _ _ h
      exact ⟨p, List.mem_append_left _ hp, q, List.mem_append_left _ hq, he⟩
    · obtain ⟨p, hp, q, hq, he⟩ := ih _ _ h
      exact ⟨p, List.mem_append_right _ hp, q, List.mem_append_right _ hq, he⟩

theorem nodup_zipRows (f : Val a → Val b → Val c)
    (hf : ∀ p q x y, f p x = f q y → x = y) (w : ℕ)
    (x : Val (tree w a)) (y : Val (tree w b)) (hy : (flatten w y).Nodup) :
    (flatten w (zipRows f w x y)).Nodup := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    obtain ⟨h₁, h₂, h₃⟩ := List.nodup_append.mp hy
    refine List.nodup_append.mpr ⟨ih _ _ h₁, ih _ _ h₂, ?_⟩
    intro u hu v hv he
    obtain ⟨p, _, i, hi, rfl⟩ := mem_zipRows f _ _ _ hu
    obtain ⟨q, _, j, hj, rfl⟩ := mem_zipRows f _ _ _ hv
    exact h₃ _ hi _ hj (hf _ _ _ _ he)

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section
/-! # The tagged permutation tensor -/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

abbrev row (w : ℕ) (a : Wire) := Wire.pair (word w) a

/-- Untagged input rows and tagged proposed output rows. -/
abbrev inputs (w : ℕ) (a : Wire) := Wire.pair (tree w a) (tree w (row w a))

/-- The binary addresses in order from zero to `2^w-1`. -/
def indices : (w : ℕ) → Val (tree w (word w))
  | 0 => ()
  | w + 1 =>
    (mapRows (a := word w) (b := word (w + 1)) (fun i => (false, i)) w (indices w),
     mapRows (a := word w) (b := word (w + 1)) (fun i => (true, i)) w (indices w))

theorem indices_nodup (w : ℕ) : (flatten w (indices w)).Nodup := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    simp only [indices, flatten, flatten_mapRows, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => congrArg Prod.snd h), ih.map (fun _ _ h => congrArg Prod.snd h), ?_⟩
    intro x hx y hy
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    exact fun h => Bool.false_ne_true (congrArg Prod.fst h)

def label {a : Wire} (w : ℕ) (x : Val (tree w a)) : Val (tree w (row w a)) :=
  zipRows (c := row w a) (fun y i => (i, y)) w x (indices w)

theorem label_nodup {a : Wire} (w : ℕ) (x : Val (tree w a)) :
    (flatten w (label w x)).Nodup :=
  nodup_zipRows _ (fun _ _ _ _ h => congrArg Prod.fst h) _ _ _ (indices_nodup w)

def tag (F : Type) [Field F] (w : ℕ) (a : Wire)
    (x : Val (inputs w a)) (_ : Val .unit) : F :=
  permuted F w (label w x.1) x.2

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Lookup.ShortTag -/
namespace OAI.LinearAlgebra.MatrixExponent.Lookup

/-- The ordinary-width tagged permutation estimate. -/
def ShortTag (F : Type) [Field F] (p : ℝ) : Prop :=
  ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → ∃ v : ℕ,
    Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) v ∧
    (v : ℝ) ≤ C * (2 : ℝ) ^ w * (w : ℝ) ^ p

end OAI.LinearAlgebra.MatrixExponent.Lookup

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Radix.WideTag -/
namespace OAI.LinearAlgebra.MatrixExponent.Radix

def Tag (F : Type) [Field F] (w v m : ℕ) : Prop :=
  Net F (Tagged.inputs w (word v)) .unit (Tagged.tag F w (word v)) m

/-- The wide-record estimate in the conditional stable sorting theorem. -/
def WideTag (F : Type) [Field F] : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ A : ℕ, 2 ≤ A ∧ ∃ C : ℝ, ∀ w v : ℕ, 1 ≤ w → w ^ A ≤ v →
    ∃ m : ℕ, Tag F w v m ∧ (m : ℝ) ≤ C * (2 : ℝ) ^ w * v * (w : ℝ) ^ ζ

end OAI.LinearAlgebra.MatrixExponent.Radix


