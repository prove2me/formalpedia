-- Prove2me | Definitions.hex_73.hex_63.Def_HeilGiraudinLift
-- name    : HeilGiraudinLift
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:45:54.398068+00:00
-- url     : https://prove2.me/theorems/736328da-32a5-5395-a92e-d1cfb0814390
-- title:
--   Heilbronn Giraudin module GiraudinLift
-- statement:
--   Module `GiraudinLift` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinLift.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_6c.hex_4b.Def_HeilCompositeDeterminant
import Definitions.hex_45.hex_85.Def_HeilGiraudinRows
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.List.GetD

set_option linter.style.haveILetI false

namespace Heilbronn.Giraudin

open Polynomial

/-- Integer polynomial formed from the first `k` digit coefficients. -/
noncomputable def integerDigitPolynomial (k : ℕ) (d : ℕ → ℤ) : ℤ[X] :=
  ∑ v ∈ Finset.range k, Polynomial.monomial v (d v)

/-- The integer row-polynomial matrix attached to a three-by-three array of
column digits. -/
noncomputable def integerDigitMatrix (k : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ[X] :=
  Matrix.of (fun i j => integerDigitPolynomial k (d i j))

@[simp]
theorem integerDigitPolynomial_coeff (k v : ℕ) (d : ℕ → ℤ) :
    (integerDigitPolynomial k d).coeff v = if v < k then d v else 0 := by
  classical
  simp [integerDigitPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finset.sum_ite_eq']

theorem integerDigitMatrix_coeff_bound (k : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (L : Fin 3 → ℤ) (hL : ∀ i, 0 ≤ L i)
    (hd : ∀ i j v, v < k → |d i j v| ≤ L i) :
    ∀ i j v, |(integerDigitMatrix k d i j).coeff v| ≤ L i := by
  intro i j v
  rw [integerDigitMatrix, Matrix.of_apply, integerDigitPolynomial_coeff]
  split_ifs with hv
  · exact hd i j v hv
  · simpa using hL i

set_option maxRecDepth 10000 in
/-- If every digit reduces to the corresponding coefficient and the target has
no coefficients beyond the digit window, the digit polynomial reduces to the
target polynomial. -/
theorem map_integerDigitPolynomial {p k : ℕ} (d : ℕ → ℤ)
    (q : Polynomial (ZMod p)) (hdeg : q.natDegree < k)
    (hd : ∀ v < k, (d v : ZMod p) = q.coeff v) :
    Polynomial.map (Int.castRingHom (ZMod p)) (integerDigitPolynomial k d) = q := by
  classical
  rw [integerDigitPolynomial, Polynomial.map_sum, q.as_sum_range' k hdeg]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Polynomial.map_monomial]
  congr 1
  exact hd v (Finset.mem_range.mp hv)

/-- Integer evaluation of the digit-polynomial matrix. -/
noncomputable def integerDigitEvaluationMatrix (k : ℕ) (B : ℤ)
    (d : Fin 3 → Fin 3 → ℕ → ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of (fun i j => (integerDigitPolynomial k (d i j)).eval B)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Coefficientwise reduction of a matrix of integer digit polynomials to the
source position matrix. The remaining arithmetic hypotheses of the composite
obstruction can then be supplied independently. -/
theorem map_integerDigitMatrix {p : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < 1260 → (d i j v : ZMod p) =
      (sourcePositionPolynomialMatrix p x i j).coeff v) :
    (integerDigitMatrix 1260 d).map
      (Polynomial.map (Int.castRingHom (ZMod p))) = sourcePositionPolynomialMatrix p x := by
  apply Matrix.ext
  intro i j
  exact map_integerDigitPolynomial (d i j) (sourcePositionPolynomialMatrix p x i j)
    (sourcePositionPolynomialMatrix_natDegree_lt p x i j) (hd i j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Once integer row polynomials reduce coefficientwise to Giraudin's source
position polynomials, the finite-field coefficient identity supplies the
nonvanishing hypothesis for the composite-modulus determinant obstruction.
This isolates the exact lift/bound obligations for the random digit-column
construction. -/
theorem exclude_source_det {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (x : Fin 3 → GaloisField p 3)
    (h01 : x 0 ≠ x 1) (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2)
    (P : Matrix (Fin 3) (Fin 3) ℤ[X])
    (hmap : P.map (Polynomial.map (Int.castRingHom (ZMod p))) =
      sourcePositionPolynomialMatrix p x)
    (B : ℤ) (hB : 0 < B) (hrB : (p : ℤ) ∣ B)
    (L : Fin 3 → ℤ) (hL : ∀ i, 0 ≤ L i)
    (hbase : 100 * (6 * (1260 : ℤ)^2 * L 0 * L 1 * L 2) ≤ B - 1)
    (hP : ∀ i j v, v < 1260 → |(P i j).coeff v| ≤ L i)
    (T : Matrix (Fin 3) (Fin 3) ℤ)
    (hT : ∀ i j, T i j ≡ (P i j).eval B [ZMOD (p : ℤ) * B^1259]) :
    B^1259 < 2 * |T.det| := by
  have henc : ((P.det.coeff 1259 : ℤ) : ZMod p) ≠ 0 := by
    rw [Heilbronn.CompositeWindow.cast_det_coeff, hmap]
    exact source_position_det_coeff_ne_zero_of_five_le p hp x h01 h02 h12
  exact Heilbronn.CompositeWindow.exclude_det hB hrB P L hL hbase hP henc T hT

noncomputable def positiveSourceDigits {p : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) : Fin 3 → Fin 3 → ℕ → ℤ :=
  fun i j v =>
    if ((sourcePositionPolynomialMatrix p x i j).coeff v).val = 0 then
      (p : ℤ) else ((sourcePositionPolynomialMatrix p x i j).coeff v).val

set_option maxRecDepth 10000 in
/-- The unique representative in `[1,p]` of each source coefficient reduces
back to that coefficient. This matches the support of the first two row-digit
distributions in Giraudin's construction. -/
theorem positiveSourceDigits_cast {p : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    ∀ i j v, (positiveSourceDigits x i j v : ZMod p) =
      (sourcePositionPolynomialMatrix p x i j).coeff v := by
  intro i j v
  by_cases h : ((sourcePositionPolynomialMatrix p x i j).coeff v).val = 0
  · have hz : (sourcePositionPolynomialMatrix p x i j).coeff v = 0 :=
      (ZMod.val_eq_zero _).mp h
    simp [positiveSourceDigits, hz]
  · simp [positiveSourceDigits, h]

/-- The zero-position source pivot coefficient is the squared norm of the
first field element. Thus it is nonzero whenever that element is nonzero. -/
theorem positiveSourceDigits_pivot_coeff {p : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 3) :
    (positiveSourceDigits x 0 j 0 : ZMod p) =
      Algebra.norm (ZMod p) (x j) ^ 2 := by
  rw [positiveSourceDigits_cast]
  calc
    (sourcePositionPolynomialMatrix p x 0 j).coeff 0 =
        (row1ResiduePolynomial p (x j)).coeff 0 := by
          simp [sourcePositionPolynomialMatrix, row1ResiduePolynomial]
    _ = row1Residue p (x j) 0 := row1ResiduePolynomial_coeff p (x j) 0
    _ = Algebra.norm (ZMod p) (x j) ^ 2 := row1_zero_residue p (x j)

/-- A nonzero first field label makes the zero-position source pivot
coefficient nonzero modulo `p`, via nonvanishing of the field norm. -/
theorem positiveSourceDigits_pivot_coeff_ne_zero {p : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 3) (hx : x j ≠ 0) :
    (positiveSourceDigits x 0 j 0 : ZMod p) ≠ 0 := by
  rw [positiveSourceDigits_pivot_coeff x j]
  exact pow_ne_zero 2
    (Heilbronn.Encoding.norm_ne_zero_of_ne_zero (x j) hx)

/-- Any three pairwise distinct field labels include a nonzero label, and
its corresponding zero-position row-one source coefficient is nonzero. This
identifies a usable source-prime pivot column after column reindexing. -/
theorem exists_nonzero_source_pivot_column {p : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (h01 : x 0 ≠ x 1) :
    ∃ j : Fin 3, (positiveSourceDigits x 0 j 0 : ZMod p) ≠ 0 := by
  by_contra h
  have hzero : ∀ j : Fin 3, (positiveSourceDigits x 0 j 0 : ZMod p) = 0 := by
    intro j
    by_contra hnonzero
    exact h ⟨j, hnonzero⟩
  have hx0 : x 0 = 0 := by
    by_contra hx0
    have hn := positiveSourceDigits_pivot_coeff_ne_zero x 0 hx0
    rw [hzero 0] at hn
    exact hn rfl
  have hx1 : x 1 = 0 := by
    by_contra hx1
    have hn := positiveSourceDigits_pivot_coeff_ne_zero x 1 hx1
    rw [hzero 1] at hn
    exact hn rfl
  exact h01 (hx0.trans hx1.symm)

/-- Every least-positive coefficient representative is positive. -/
theorem positiveSourceDigits_pos {p : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    ∀ i j v, 0 < positiveSourceDigits x i j v := by
  intro i j v
  unfold positiveSourceDigits
  split_ifs with h
  · exact_mod_cast (Nat.Prime.pos (Fact.out : Nat.Prime p))
  · exact_mod_cast (Nat.pos_of_ne_zero h)

/-- Every least-positive coefficient representative lies between one and p. -/
theorem positiveSourceDigits_abs_le {p : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    ∀ i j v, |positiveSourceDigits x i j v| ≤ (p : ℤ) := by
  intro i j v
  unfold positiveSourceDigits
  split_ifs with h
  · simp
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact le_of_lt (Int.ofNat_lt.mpr (ZMod.val_lt _))

theorem positiveSourceDigits_interval {p : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    ∀ i j v, 1 ≤ positiveSourceDigits x i j v ∧
      positiveSourceDigits x i j v ≤ (p : ℤ) := by
  intro i j v
  have hp := positiveSourceDigits_pos x i j v
  have hu := positiveSourceDigits_abs_le x i j v
  rw [abs_of_pos hp] at hu
  exact ⟨by omega, hu⟩

/-- All `M` row-three digit choices in the source construction are obtained by
adding multiples of `p` to the least-positive representative. -/
noncomputable def sourceThirdDigit {p M : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 3) (v : ℕ) (m : Fin M) : ℤ :=
  positiveSourceDigits x 2 j v + (p : ℤ) * (m.val : ℤ)

theorem sourceThirdDigit_cast {p M : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 3) (v : ℕ) (m : Fin M) :
    (sourceThirdDigit x j v m : ZMod p) =
      (sourcePositionPolynomialMatrix p x 2 j).coeff v := by
  simp [sourceThirdDigit, positiveSourceDigits_cast]

theorem sourceThirdDigit_interval {p M : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 3) (v : ℕ) (m : Fin M) :
    1 ≤ sourceThirdDigit x j v m ∧
      sourceThirdDigit x j v m ≤ (p : ℤ) * M := by
  have ha := positiveSourceDigits_interval x 2 j v
  have hp : 0 < (p : ℤ) := by
    exact_mod_cast (Nat.Prime.pos (Fact.out : Nat.Prime p))
  have hstep : (m.val : ℤ) + 1 ≤ (M : ℤ) := by
    exact_mod_cast Nat.succ_le_of_lt m.isLt
  have hprod : (p : ℤ) * (m.val : ℤ) + (p : ℤ) ≤
      (p : ℤ) * (M : ℤ) := by
    have h := mul_le_mul_of_nonneg_left hstep (le_of_lt hp)
    nlinarith
  unfold sourceThirdDigit
  constructor
  · nlinarith [ha.1]
  · nlinarith [ha.2, hprod]

theorem sourceThirdDigit_injective {p M : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 3) (v : ℕ) :
    Function.Injective (fun m : Fin M => sourceThirdDigit x j v m) := by
  intro a b hab
  have hp : 0 < (p : ℤ) := by
    exact_mod_cast (Nat.Prime.pos (Fact.out : Nat.Prime p))
  have heq : (a.val : ℤ) = (b.val : ℤ) := by
    unfold sourceThirdDigit at hab
    nlinarith
  apply Fin.ext
  exact_mod_cast heq

/-- Since the source digits lie in an interval shorter than `q`, reduction
modulo `q` is injective on the `M` row-three choices. This is the first
uniqueness step in the `B₂`-adic digit fixing argument. -/
theorem sourceThirdDigit_modEq_injective {p M q : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 3) (v : ℕ)
    (hwidth : p * M < q) :
    ∀ a b : Fin M,
      sourceThirdDigit x j v a ≡ sourceThirdDigit x j v b [ZMOD (q : ℤ)] → a = b := by
  intro a b hmod
  have ha := sourceThirdDigit_interval x j v a
  have hb := sourceThirdDigit_interval x j v b
  have hwidthZ : (p : ℤ) * M < q := by exact_mod_cast hwidth
  have hsmall : |sourceThirdDigit x j v a - sourceThirdDigit x j v b| < (q : ℤ) := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hdiv : (q : ℤ) ∣
      sourceThirdDigit x j v a - sourceThirdDigit x j v b := hmod.symm.dvd
  have hzero := Int.eq_zero_of_abs_lt_dvd hdiv hsmall
  exact sourceThirdDigit_injective x j v (sub_eq_zero.mp hzero)

/-- For any fixed residue target modulo `q`, at most one row-three digit
choice can hit it when the digit interval has width below `q`. -/
theorem sourceThirdDigit_modEq_fiber_card_le_one {p M q : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 3) (v : ℕ)
    (hwidth : p * M < q) (target : ℤ) :
    Fintype.card {m : Fin M //
      sourceThirdDigit x j v m ≡ target [ZMOD (q : ℤ)]} ≤ 1 := by
  rw [Fintype.card_le_one_iff]
  intro a b
  apply Subtype.ext
  have hmod : sourceThirdDigit x j v a.val ≡ sourceThirdDigit x j v b.val
      [ZMOD (q : ℤ)] := a.property.trans b.property.symm
  exact sourceThirdDigit_modEq_injective x j v hwidth a.val b.val hmod

/-- The least-positive representatives also lie in the larger row-three
sampling interval whenever `M ≥ 1`. -/
theorem positiveSourceDigits_row3_interval {p : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (M : ℤ) (hM : 1 ≤ M) :
    ∀ j v, 1 ≤ positiveSourceDigits x 2 j v ∧
      positiveSourceDigits x 2 j v ≤ (p : ℤ) * M := by
  intro j v
  have h := positiveSourceDigits_interval x 2 j v
  have hp : 0 ≤ (p : ℤ) := Int.natCast_nonneg _
  have hpm : (p : ℤ) ≤ (p : ℤ) * M := by nlinarith
  exact ⟨h.1, le_trans h.2 hpm⟩

set_option maxRecDepth 10000 in
/-- The Giraudin coefficient obstruction for integer digit columns. Digits need
only be congruent to the source's field coefficients and obey their row bounds;
all exact polynomial-to-evaluation congruences are then automatic. -/
theorem exclude_integerDigitMatrix {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (x : Fin 3 → GaloisField p 3)
    (h01 : x 0 ≠ x 1) (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < 1260 → (d i j v : ZMod p) =
      (sourcePositionPolynomialMatrix p x i j).coeff v)
    (B : ℤ) (hB : 0 < B) (hrB : (p : ℤ) ∣ B)
    (L : Fin 3 → ℤ) (hL : ∀ i, 0 ≤ L i)
    (hbase : 100 * (6 * (1260 : ℤ)^2 * L 0 * L 1 * L 2) ≤ B - 1)
    (hdigit : ∀ i j v, v < 1260 → |d i j v| ≤ L i) :
    B^1259 < 2 * |(integerDigitEvaluationMatrix 1260 B d).det| := by
  exact exclude_source_det hp x h01 h02 h12 (integerDigitMatrix 1260 d)
    (map_integerDigitMatrix x d hd) B hB hrB L hL hbase
    (fun i j v _ => integerDigitMatrix_coeff_bound 1260 d L hL hdigit i j v)
    (integerDigitEvaluationMatrix 1260 B d) (by intro i j; rfl)

/-- Applying the determinant obstruction to the least-positive integer lifts
of all source coefficients. The coefficient congruence and digit-size
conditions are now automatic; only the composite-scale size hypothesis remains. -/
theorem exclude_positiveSourceMatrix {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (x : Fin 3 → GaloisField p 3)
    (h01 : x 0 ≠ x 1) (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2)
    (B : ℤ) (hB : 0 < B) (hpB : (p : ℤ) ∣ B)
    (hbase : 100 * (6 * (1260 : ℤ)^2 * (p : ℤ)^3) ≤ B - 1) :
    B^1259 < 2 * |(integerDigitEvaluationMatrix 1260 B
      (positiveSourceDigits x)).det| := by
  apply exclude_integerDigitMatrix hp x h01 h02 h12 (positiveSourceDigits x)
    (fun i j v _ => positiveSourceDigits_cast x i j v) B hB hpB
    (fun _ => (p : ℤ))
    (fun _ => Int.natCast_nonneg _) ?_
    (fun i j v hv => positiveSourceDigits_abs_le x i j v)
  convert hbase using 1
  ring

/-- In the row-three expansion, all `m_u` contributions at positions
`u ≥ a` vanish modulo `r^(a+1)`. This is the truncation behind the paper's
fresh-digit congruence. -/
theorem giraudin_m_digit_sum_modEq {r B : ℤ} (a k : ℕ) (m : ℕ → ℤ)
    (hak : a ≤ k) :
    (∑ u ∈ Finset.range k, (r : ℤ) ^ (u + 1) * (m u * B ^ u)) ≡
      (∑ u ∈ Finset.range a, (r : ℤ) ^ (u + 1) * (m u * B ^ u))
      [ZMOD (r : ℤ) ^ (a + 1)] := by
  let f : ℕ → ℤ := fun u => (r : ℤ) ^ (u + 1) * (m u * B ^ u)
  have hdecomp :
      (∑ u ∈ Finset.range k, f u) =
        (∑ u ∈ Finset.range a, f u) +
          ∑ i ∈ Finset.range (k - a), f (a + i) := by
    rw [show k = a + (k - a) by omega, Finset.sum_range_add]
    simp
  have htail : (r : ℤ) ^ (a + 1) ∣
      ∑ i ∈ Finset.range (k - a), f (a + i) := by
    apply Finset.dvd_sum
    intro i hi
    have hexp : a + 1 ≤ a + i + 1 := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hexp
    have hpow : (r : ℤ) ^ (a + 1) ∣ (r : ℤ) ^ (a + i + 1) := by
      rw [hd, show a + 1 + d = (a + 1) + d by omega, pow_add]
      refine ⟨(r : ℤ) ^ d, ?_⟩
      ring
    change (r : ℤ) ^ (a + 1) ∣
      (r : ℤ) ^ (a + i + 1) * (m (a + i) * B ^ (a + i))
    exact dvd_mul_of_dvd_left hpow _
  rw [Int.modEq_iff_dvd]
  change (r : ℤ) ^ (a + 1) ∣
    (∑ u ∈ Finset.range a, f u) - (∑ u ∈ Finset.range k, f u)
  have hdiff : (∑ u ∈ Finset.range a, f u) -
      (∑ u ∈ Finset.range k, f u) =
        -(∑ i ∈ Finset.range (k - a), f (a + i)) := by
    rw [hdecomp]
    ring
  rw [hdiff]
  exact dvd_neg.mpr htail

/-- The complete digit polynomial has, modulo `r^(a+1)`, a fixed offset
coming from the `rho` digits and only the `m` digits through position `a-1`.
This is the affine dependence on the fresh `m_(a-1)` digit used in the
conditional divisor-moment estimate. -/
theorem giraudin_digit_expansion_modEq {r B : ℤ} (a k : ℕ)
    (rho m : ℕ → ℤ) (hak : a ≤ k) :
    (∑ u ∈ Finset.range k,
      (rho u + r * m u) * (r * B) ^ u) ≡
      (∑ u ∈ Finset.range k, rho u * (r * B) ^ u) +
        ∑ u ∈ Finset.range a, (r : ℤ) ^ (u + 1) * (m u * B ^ u)
      [ZMOD (r : ℤ) ^ (a + 1)] := by
  have hsplit :
      (∑ u ∈ Finset.range k, (rho u + r * m u) * (r * B) ^ u) =
        (∑ u ∈ Finset.range k, rho u * (r * B) ^ u) +
          ∑ u ∈ Finset.range k, (r : ℤ) ^ (u + 1) * (m u * B ^ u) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    rw [mul_pow, pow_succ]
    ring
  rw [hsplit]
  exact (giraudin_m_digit_sum_modEq (r := r) (B := B) a k m hak).add_left _

/-- Isolate the newest term in the prefix: it is exactly
`m_(a-1) * r^a * B₂^(a-1)`, while all earlier random digits are part of the
fixed offset. -/
theorem giraudin_digit_expansion_fresh_modEq {r B : ℤ} (a k : ℕ)
    (rho m : ℕ → ℤ) (ha : 0 < a) (hak : a ≤ k) :
    (∑ u ∈ Finset.range k,
      (rho u + r * m u) * (r * B) ^ u) ≡
      (∑ u ∈ Finset.range k, rho u * (r * B) ^ u) +
        (∑ u ∈ Finset.range (a - 1),
          (r : ℤ) ^ (u + 1) * (m u * B ^ u)) +
        m (a - 1) * (r : ℤ) ^ a * B ^ (a - 1)
      [ZMOD (r : ℤ) ^ (a + 1)] := by
  have h := giraudin_digit_expansion_modEq (r := r) (B := B) a k rho m hak
  let f : ℕ → ℤ := fun u => (r : ℤ) ^ (u + 1) * (m u * B ^ u)
  have hsplit : (∑ u ∈ Finset.range a, f u) =
      (∑ u ∈ Finset.range (a - 1), f u) +
        m (a - 1) * (r : ℤ) ^ a * B ^ (a - 1) := by
    calc
      (∑ u ∈ Finset.range a, f u) =
          ∑ u ∈ Finset.range ((a - 1) + 1), f u := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
      _ = (∑ u ∈ Finset.range (a - 1), f u) + f (a - 1) :=
        Finset.sum_range_succ _ _
      _ = (∑ u ∈ Finset.range (a - 1), f u) +
          m (a - 1) * (r : ℤ) ^ a * B ^ (a - 1) := by
        congr 1
        dsimp [f]
        rw [show (a - 1) + 1 = a by omega]
        ring
  rw [hsplit] at h
  simpa [add_assoc] using h

/-- For the auxiliary-prime modulus `B`, all random digits above position
`a` vanish modulo `B^(a+1)`. The fresh digit at `a` remains with coefficient
`r^(a+1) * B^a`, after the lower random prefix is fixed. -/
theorem giraudin_m_digit_sum_B2_fresh_modEq {r B : ℤ} (a k : ℕ)
    (m : ℕ → ℤ) (hak : a < k) :
    (∑ u ∈ Finset.range k, (r : ℤ) ^ (u + 1) * (m u * B ^ u)) ≡
      (∑ u ∈ Finset.range a, (r : ℤ) ^ (u + 1) * (m u * B ^ u)) +
        m a * (r : ℤ) ^ (a + 1) * B ^ a
      [ZMOD B ^ (a + 1)] := by
  let f : ℕ → ℤ := fun u => (r : ℤ) ^ (u + 1) * (m u * B ^ u)
  have hsplit :
      (∑ u ∈ Finset.range k, f u) =
        (∑ u ∈ Finset.range (a + 1), f u) +
          ∑ i ∈ Finset.range (k - (a + 1)), f (a + 1 + i) := by
    rw [show k = (a + 1) + (k - (a + 1)) by omega, Finset.sum_range_add]
    simp
  have htail : B ^ (a + 1) ∣
      ∑ i ∈ Finset.range (k - (a + 1)), f (a + 1 + i) := by
    apply Finset.dvd_sum
    intro i hi
    have hexp : a + 1 ≤ a + 1 + i := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hexp
    have hpow : B ^ (a + 1) ∣ B ^ (a + 1 + i) := by
      rw [hd, show a + 1 + d = (a + 1) + d by omega, pow_add]
      exact ⟨B ^ d, by ring⟩
    have hmul : B ^ (a + 1) ∣ B ^ (a + 1 + i) *
        ((r : ℤ) ^ (a + 1 + i + 1) * m (a + 1 + i)) :=
      dvd_mul_of_dvd_left hpow _
    simpa [f, mul_assoc, mul_left_comm, mul_comm] using
      (dvd_mul_of_dvd_right hpow
        ((r : ℤ) ^ (a + 1 + i + 1) * m (a + 1 + i)))
  have hprefix :
      (∑ u ∈ Finset.range (a + 1), f u) =
        (∑ u ∈ Finset.range a, f u) +
          m a * (r : ℤ) ^ (a + 1) * B ^ a := by
    rw [Finset.sum_range_succ]
    dsimp [f]
    ring
  rw [Int.modEq_iff_dvd]
  change B ^ (a + 1) ∣
    ((∑ u ∈ Finset.range a, f u) +
      m a * (r : ℤ) ^ (a + 1) * B ^ a) -
        (∑ u ∈ Finset.range k, f u)
  rw [hsplit, hprefix]
  have hdiff :
      (∑ u ∈ Finset.range a, f u + m a * (r : ℤ) ^ (a + 1) * B ^ a) -
          ((∑ u ∈ Finset.range a, f u + m a * (r : ℤ) ^ (a + 1) * B ^ a) +
            ∑ i ∈ Finset.range (k - (a + 1)), f (a + 1 + i)) =
        -(∑ i ∈ Finset.range (k - (a + 1)), f (a + 1 + i)) := by ring
  rw [hdiff]
  exact dvd_neg.mpr htail

/-- The sampled digit polynomial itself, modulo the next auxiliary-prime
power, is a fixed `rho` offset plus the random lower-digit prefix and the
current random digit with coefficient `r^(a+1) * B^a`. -/
theorem giraudin_digit_expansion_B2_fresh_modEq {r B : ℤ} (a k : ℕ)
    (rho m : ℕ → ℤ) (hak : a < k) :
    (∑ u ∈ Finset.range k,
      (rho u + r * m u) * (r * B) ^ u) ≡
      (∑ u ∈ Finset.range k, rho u * (r * B) ^ u) +
        (∑ u ∈ Finset.range a, (r : ℤ) ^ (u + 1) * (m u * B ^ u)) +
        m a * (r : ℤ) ^ (a + 1) * B ^ a
      [ZMOD B ^ (a + 1)] := by
  have hsplit :
      (∑ u ∈ Finset.range k, (rho u + r * m u) * (r * B) ^ u) =
        (∑ u ∈ Finset.range k, rho u * (r * B) ^ u) +
          ∑ u ∈ Finset.range k, (r : ℤ) ^ (u + 1) * (m u * B ^ u) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    rw [mul_pow, pow_succ]
    ring
  rw [hsplit]
  simpa [add_assoc] using
    (giraudin_m_digit_sum_B2_fresh_modEq a k m hak).add_left
      (∑ u ∈ Finset.range k, rho u * (r * B) ^ u)

/-- Specialization to the exact row-three choices of the source construction:
modulo `B₂^(a+1)`, only the preceding row-three parameters and the current
parameter affect the residue after the fixed source-coefficient offset. -/
theorem sourceThirdDigit_sample_expansion_B2_fresh_modEq {p M : ℕ}
    [Fact p.Prime] (x : Fin 3 → GaloisField p 3) (j : Fin 3)
    (a k : ℕ) (choice : ℕ → Fin M) (hak : a < k) (B₂ : ℤ) :
    (∑ u ∈ Finset.range k,
      sourceThirdDigit x j u (choice u) * ((p : ℤ) * B₂) ^ u) ≡
      (∑ u ∈ Finset.range k,
        positiveSourceDigits x 2 j u * ((p : ℤ) * B₂) ^ u) +
        (∑ u ∈ Finset.range a,
          (p : ℤ) ^ (u + 1) * ((choice u).val : ℤ) * B₂ ^ u) +
        ((choice a).val : ℤ) * (p : ℤ) ^ (a + 1) * B₂ ^ a
      [ZMOD B₂ ^ (a + 1)] := by
  simpa [sourceThirdDigit, mul_assoc, mul_left_comm, mul_comm] using
    (giraudin_digit_expansion_B2_fresh_modEq (r := (p : ℤ)) (B := B₂)
      a k (positiveSourceDigits x 2 j) (fun u => (choice u).val) hak)

/-- A full sampled-column residue modulo the next source-prime power reduces
to its fixed source offset, the already chosen lower-digit contribution, and
the current digit. This is the literal local congruence used in the
source-prime phase of the joint moment estimate. -/
theorem sourceThirdDigit_sample_expansion_r_fresh_modEq {p M : ℕ}
    [Fact p.Prime] (x : Fin 3 → GaloisField p 3) (label : Fin 3)
    (a k : ℕ) (choice : ℕ → Fin M) (hak : a < k) (B₂ : ℤ) :
    (∑ u ∈ Finset.range k,
      sourceThirdDigit x label u (choice u) * ((p : ℤ) * B₂) ^ u) ≡
      (∑ u ∈ Finset.range k,
        positiveSourceDigits x 2 label u * ((p : ℤ) * B₂) ^ u) +
        (∑ u ∈ Finset.range a,
          (p : ℤ) ^ (u + 1) * ((choice u).val : ℤ) * B₂ ^ u) +
        ((choice a).val : ℤ) * (p : ℤ) ^ (a + 1) * B₂ ^ a
      [ZMOD (p : ℤ) ^ (a + 2)] := by
  simpa [sourceThirdDigit, mul_assoc, mul_left_comm, mul_comm] using
    (giraudin_digit_expansion_fresh_modEq (r := (p : ℤ)) (B := B₂)
      (a + 1) k (positiveSourceDigits x 2 label)
      (fun u => (choice u).val) (by omega) (by omega))

/-- Under the actual source-prime residue event, the lower-history offset
plus the fresh sampled digit has the required next-power residue. -/
theorem sourceThirdDigit_sample_r_fresh_of_expansion
    {p M : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (label : Fin 3)
    (a k : ℕ) (choice : ℕ → Fin M) (hak : a < k) (B₂ y : ℤ)
    (hevent : (∑ u ∈ Finset.range k,
      sourceThirdDigit x label u (choice u) * ((p : ℤ) * B₂) ^ u) ≡
        y [ZMOD (p : ℤ) ^ (a + 2)]) :
    (∑ u ∈ Finset.range k,
      positiveSourceDigits x 2 label u * ((p : ℤ) * B₂) ^ u) +
      (∑ u ∈ Finset.range a,
        (p : ℤ) ^ (u + 1) * ((choice u).val : ℤ) * B₂ ^ u) +
      ((choice a).val : ℤ) * (p : ℤ) ^ (a + 1) * B₂ ^ a ≡
        y [ZMOD (p : ℤ) ^ (a + 2)] := by
  exact (sourceThirdDigit_sample_expansion_r_fresh_modEq
    x label a k choice hak B₂).symm.trans hevent

/-- Once the previous congruence fixes the residue below `r^t`, the next
congruence modulo `r^(t+1)` is equivalent to a single affine congruence on the
fresh digit modulo `r`. -/
theorem giraudin_fresh_digit_modEq_iff {r c y d m coeff : ℤ} (t : ℕ)
    (hr : r ≠ 0) (hy : y - c = r ^ t * d) :
    c + m * (r ^ t * coeff) ≡ y [ZMOD r ^ (t + 1)] ↔
      m * coeff ≡ d [ZMOD r] := by
  have hpow : r ^ (t + 1) = r ^ t * r := by rw [pow_succ]
  have hy' : y = c + r ^ t * d := by linear_combination hy
  have hrpow : r ^ t ≠ 0 := pow_ne_zero t hr
  constructor
  · intro h
    have hshift : c + m * (r ^ t * coeff) ≡ c + r ^ t * d
        [ZMOD r ^ t * r] := by
      simpa [hy', hpow] using h
    have hcancel := hshift.add_left_cancel' c
    have hscale : r ^ t * (m * coeff) ≡ r ^ t * d [ZMOD r ^ t * r] := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hcancel
    exact (Int.ModEq.mul_left_cancel_iff' hrpow).mp hscale
  · intro h
    have hscale := (Int.ModEq.mul_left_cancel_iff' hrpow).mpr h
    have hcancel : m * (r ^ t * coeff) ≡ r ^ t * d [ZMOD r ^ t * r] := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hscale
    have hshift := hcancel.add_left c
    simpa [hy', hpow] using hshift

/-- A full sampled expansion congruence modulo a high power of the source
prime implies the exact fresh-position congruence at every lower position.
This is the full-event-to-local-condition bridge used by the adaptive count. -/
theorem sourceThirdDigit_sample_r_fresh_of_full_event
    {p M k K : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (label : Fin 3)
    (digits : Fin k → Fin M) (a : ℕ) (hak : a < k)
    (hscale : a + 2 ≤ K) (hM : 0 < M) (B₂ y : ℤ)
    (hfull : (∑ u ∈ Finset.range k,
      sourceThirdDigit x label u
        (if hu : u < k then digits ⟨u, hu⟩ else ⟨0, hM⟩) *
        ((p : ℤ) * B₂) ^ u) ≡ y [ZMOD (p : ℤ) ^ K]) :
    (∑ u ∈ Finset.range k,
      positiveSourceDigits x 2 label u * ((p : ℤ) * B₂) ^ u) +
      ∑ u ∈ Finset.range a,
        (p : ℤ) ^ (u + 1) *
          (if hu : u < k then digits ⟨u, hu⟩ else ⟨0, hM⟩).val * B₂ ^ u +
      (digits ⟨a, hak⟩).val * (p : ℤ) ^ (a + 1) * B₂ ^ a ≡
        y [ZMOD (p : ℤ) ^ (a + 2)] := by
  let choice : ℕ → Fin M := fun u => if hu : u < k then digits ⟨u, hu⟩ else ⟨0, hM⟩
  have hdiv : (p : ℤ) ^ (a + 2) ∣ (p : ℤ) ^ K :=
    pow_dvd_pow (p : ℤ) hscale
  have hlocal := Int.ModEq.of_dvd hdiv hfull
  have hlocal' : (∑ u ∈ Finset.range k,
      sourceThirdDigit x label u (choice u) * ((p : ℤ) * B₂) ^ u) ≡
        y [ZMOD (p : ℤ) ^ (a + 2)] := by
    simpa [choice] using hlocal
  have hexp := sourceThirdDigit_sample_r_fresh_of_expansion
    x label a k choice hak B₂ y hlocal'
  simpa [choice, hak, mul_assoc, mul_left_comm, mul_comm] using hexp

/-- The simultaneous two-entry sampled residue event yields both fresh-digit
congruences at every position. The targets may be different, while the sampled
row-three digits remain independent. -/
theorem sourceThirdDigit_two_sample_r_fresh_of_full_event
    {p M k K : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (digits : Fin 2 → Fin k → Fin M) (a : ℕ) (hak : a < k)
    (hscale : a + 2 ≤ K) (hM : 0 < M) (B₂ : ℤ) (y : Fin 2 → ℤ)
    (hfull : ∀ i, (∑ u ∈ Finset.range k,
      sourceThirdDigit x (labels i) u
        (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩) *
        ((p : ℤ) * B₂) ^ u) ≡ y i [ZMOD (p : ℤ) ^ K]) :
    ∀ i, (∑ u ∈ Finset.range k,
      positiveSourceDigits x 2 (labels i) u * ((p : ℤ) * B₂) ^ u) +
      ∑ u ∈ Finset.range a,
        (p : ℤ) ^ (u + 1) *
          (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩).val * B₂ ^ u +
      (digits i ⟨a, hak⟩).val * (p : ℤ) ^ (a + 1) * B₂ ^ a ≡
        y i [ZMOD (p : ℤ) ^ (a + 2)] := by
  intro i
  exact sourceThirdDigit_sample_r_fresh_of_full_event x (labels i) (digits i)
    a hak hscale hM B₂ (y i) (hfull i)

/-- The fresh source-prime congruence is equivalent to one prescribed residue
of the current parameter modulo `p`. The quotient target is determined by
the fixed source offset and the lower-digit history. -/
theorem sourceThirdDigit_sample_r_fresh_parameter_residue
    {p M : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (label : Fin 3)
    (a k : ℕ) (choice : ℕ → Fin M) (hak : a < k) (B₂ y : ℤ)
    (hevent : (∑ u ∈ Finset.range k,
      sourceThirdDigit x label u (choice u) * ((p : ℤ) * B₂) ^ u) ≡
        y [ZMOD (p : ℤ) ^ (a + 2)]) :
    ∃ d : ℤ,
      y - ((∑ u ∈ Finset.range k,
        positiveSourceDigits x 2 label u * ((p : ℤ) * B₂) ^ u) +
        ∑ u ∈ Finset.range a,
          (p : ℤ) ^ (u + 1) * ((choice u).val : ℤ) * B₂ ^ u) =
        (p : ℤ) ^ (a + 1) * d ∧
      ((choice a).val : ℤ) * B₂ ^ a ≡ d [ZMOD (p : ℤ)] := by
  let c : ℤ :=
    (∑ u ∈ Finset.range k,
      positiveSourceDigits x 2 label u * ((p : ℤ) * B₂) ^ u) +
    ∑ u ∈ Finset.range a,
      (p : ℤ) ^ (u + 1) * ((choice u).val : ℤ) * B₂ ^ u
  have hnext := sourceThirdDigit_sample_r_fresh_of_expansion
    x label a k choice hak B₂ y hevent
  have hlocal : c + ((choice a).val : ℤ) *
      ((p : ℤ) ^ (a + 1) * B₂ ^ a) ≡ y
        [ZMOD (p : ℤ) ^ (a + 2)] := by
    simpa [c, mul_assoc, mul_left_comm, mul_comm] using hnext
  have hpne : (p : ℤ) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hterm : ((choice a).val : ℤ) *
      ((p : ℤ) ^ (a + 1) * B₂ ^ a) ≡ 0 [ZMOD (p : ℤ) ^ (a + 1)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-((choice a).val : ℤ) * B₂ ^ a, ?_⟩
    ring
  have hlow := Int.ModEq.of_dvd
    (pow_dvd_pow (p : ℤ) (by omega : a + 1 ≤ a + 2)) hlocal
  have hcy : c ≡ y [ZMOD (p : ℤ) ^ (a + 1)] := by
    simpa using (hterm.add_left c).symm.trans hlow
  have hdvd : (p : ℤ) ^ (a + 1) ∣ y - c := by
    have hdiv := Int.modEq_iff_dvd.mp hcy.symm
    rw [show y - c = -(c - y) by ring]
    exact dvd_neg.mpr hdiv
  obtain ⟨d, hd⟩ := hdvd
  refine ⟨d, ?_, ?_⟩
  · simpa [c, mul_comm] using hd
  · have hiff := giraudin_fresh_digit_modEq_iff
      (r := (p : ℤ)) (c := c) (y := y) (d := d)
      (m := ((choice a).val : ℤ)) (coeff := B₂ ^ a) (t := a + 1) hpne hd
    exact hiff.mp (by simpa [c, mul_assoc, mul_left_comm, mul_comm] using hlocal)


/-- The sampled source-prime fresh-digit residue is the corresponding affine
equation in the finite field. This is the form needed by the one-digit
uniformity count. -/
theorem sourceThirdDigit_sample_r_fresh_parameter_residue_zmod
    {p M : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (label : Fin 3)
    (a k : ℕ) (choice : ℕ → Fin M) (hak : a < k) (B₂ y : ℤ)
    (hevent : (∑ u ∈ Finset.range k,
      sourceThirdDigit x label u (choice u) * ((p : ℤ) * B₂) ^ u) ≡
        y [ZMOD (p : ℤ) ^ (a + 2)]) :
    ∃ d : ℤ,
      y - ((∑ u ∈ Finset.range k,
        positiveSourceDigits x 2 label u * ((p : ℤ) * B₂) ^ u) +
        ∑ u ∈ Finset.range a,
          (p : ℤ) ^ (u + 1) * ((choice u).val : ℤ) * B₂ ^ u) =
        (p : ℤ) ^ (a + 1) * d ∧
      ((choice a).val : ZMod p) * (B₂ : ZMod p) ^ a = (d : ZMod p) := by
  obtain ⟨d, hd, hres⟩ := sourceThirdDigit_sample_r_fresh_parameter_residue
    x label a k choice hak B₂ y hevent
  refine ⟨d, hd, ?_⟩
  have heq : ((((choice a).val : ℤ) * B₂ ^ a : ℤ) : ZMod p) = (d : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff _ _ p).2 hres
  simpa [Int.cast_mul, Int.cast_pow] using heq


/-- A high-power congruence for both sampled expansions gives the exact
finite-field affine constraint on each current digit. The quotient target
records the fixed source offset and all lower random digits. -/
theorem sourceThirdDigit_two_sample_r_fresh_residue_zmod
    {p M k K : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (digits : Fin 2 → Fin k → Fin M) (a : ℕ) (hak : a < k)
    (hscale : a + 2 ≤ K) (hM : 0 < M) (B₂ : ℤ) (y : Fin 2 → ℤ)
    (hfull : ∀ i, (∑ u ∈ Finset.range k,
      sourceThirdDigit x (labels i) u
        (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩) *
        ((p : ℤ) * B₂) ^ u) ≡ y i [ZMOD (p : ℤ) ^ K]) :
    ∀ i, ∃ d : ℤ,
      y i - ((∑ u ∈ Finset.range k,
        positiveSourceDigits x 2 (labels i) u * ((p : ℤ) * B₂) ^ u) +
        ∑ u ∈ Finset.range a,
          (p : ℤ) ^ (u + 1) *
            (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩).val * B₂ ^ u) =
        (p : ℤ) ^ (a + 1) * d ∧
      ((digits i ⟨a, hak⟩).val : ZMod p) * (B₂ : ZMod p) ^ a = (d : ZMod p) := by
  intro i
  let choice : ℕ → Fin M := fun u =>
    if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩
  have hdiv : (p : ℤ) ^ (a + 2) ∣ (p : ℤ) ^ K :=
    pow_dvd_pow (p : ℤ) hscale
  have hlocal := Int.ModEq.of_dvd hdiv (hfull i)
  have hevent : (∑ u ∈ Finset.range k,
      sourceThirdDigit x (labels i) u (choice u) * ((p : ℤ) * B₂) ^ u) ≡
        y i [ZMOD (p : ℤ) ^ (a + 2)] := by
    simpa [choice] using hlocal
  have hres := sourceThirdDigit_sample_r_fresh_parameter_residue_zmod
    x (labels i) a k choice hak B₂ (y i) hevent
  simpa [choice, hak] using hres

/-- If a source digit expansion lies in a specified residue class modulo
`B₂^(a+1)` and its fixed lower-history offset differs from the target by an
exact multiple of `B₂^a`, the fresh parameter is constrained modulo `B₂`.
This is the local bridge from the actual sampled column to the adaptive digit
predicate. -/
theorem giraudin_B2_fresh_target_of_expansion {r B : ℤ} (a k : ℕ)
    (rho m : ℕ → ℤ) (hak : a < k) (hB : B ≠ 0) (y d : ℤ)
    (hfull : (∑ u ∈ Finset.range k,
      (rho u + r * m u) * (r * B) ^ u) ≡ y [ZMOD B ^ (a + 1)])
    (hy : y - ((∑ u ∈ Finset.range k, rho u * (r * B) ^ u) +
      ∑ u ∈ Finset.range a, (r : ℤ) ^ (u + 1) * (m u * B ^ u)) = B ^ a * d) :
    m a * (r : ℤ) ^ (a + 1) ≡ d [ZMOD B] := by
  have hexp := giraudin_digit_expansion_B2_fresh_modEq
    (r := r) (B := B) a k rho m hak
  have hres :
      ((∑ u ∈ Finset.range k, rho u * (r * B) ^ u) +
        ∑ u ∈ Finset.range a, (r : ℤ) ^ (u + 1) * (m u * B ^ u)) +
          m a * (r : ℤ) ^ (a + 1) * B ^ a ≡ y [ZMOD B ^ (a + 1)] := by
    simpa [add_assoc] using hexp.symm.trans hfull
  have hcur :
      (∑ u ∈ Finset.range k, rho u * (r * B) ^ u) +
        ∑ u ∈ Finset.range a, (r : ℤ) ^ (u + 1) * (m u * B ^ u) +
          m a * (B ^ a * (r : ℤ) ^ (a + 1)) ≡ y [ZMOD B ^ (a + 1)] := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hres
  exact (giraudin_fresh_digit_modEq_iff (r := B) (c :=
      (∑ u ∈ Finset.range k, rho u * (r * B) ^ u) +
        ∑ u ∈ Finset.range a, (r : ℤ) ^ (u + 1) * (m u * B ^ u))
      (y := y) (d := d) (m := m a) (coeff := (r : ℤ) ^ (a + 1)) a
      hB
      (by rw [hy])).mp hcur

/-- The quotient condition in the preceding fresh-target lemma follows from
the full expansion event: after reducing modulo `B^a`, the current and higher
random terms vanish, leaving the common fixed/lower-history offset. -/
theorem giraudin_B2_fresh_target_exists_of_expansion {r B : ℤ} (a k : ℕ)
    (rho m : ℕ → ℤ) (hak : a < k) (hB : B ≠ 0) (y : ℤ)
    (hfull : (∑ u ∈ Finset.range k,
      (rho u + r * m u) * (r * B) ^ u) ≡ y [ZMOD B ^ (a + 1)]) :
    ∃ d : ℤ,
      y - ((∑ u ∈ Finset.range k, rho u * (r * B) ^ u) +
        ∑ u ∈ Finset.range a, (r : ℤ) ^ (u + 1) * (m u * B ^ u)) = B ^ a * d ∧
      m a * (r : ℤ) ^ (a + 1) ≡ d [ZMOD B] := by
  let c : ℤ := (∑ u ∈ Finset.range k, rho u * (r * B) ^ u) +
    ∑ u ∈ Finset.range a, (r : ℤ) ^ (u + 1) * (m u * B ^ u)
  have hstep := giraudin_digit_expansion_B2_fresh_modEq
    (r := r) (B := B) a k rho m hak
  have hmodulus : B ^ a ∣ B ^ (a + 1) := by
    exact ⟨B, by rw [pow_succ]⟩
  have hfull' :
      (∑ u ∈ Finset.range k, (rho u + r * m u) * (r * B) ^ u) ≡ y
        [ZMOD B ^ a] := Int.ModEq.of_dvd hmodulus hfull
  have hstep' := Int.ModEq.of_dvd hmodulus hstep
  have hterm : B ^ a ∣ m a * (r : ℤ) ^ (a + 1) * B ^ a := by
    exact ⟨m a * (r : ℤ) ^ (a + 1), by ring⟩
  have hterm_mod : c + m a * (r : ℤ) ^ (a + 1) * B ^ a ≡ c
      [ZMOD B ^ a] := by
    rw [Int.modEq_iff_dvd]
    have hdiff : c - (c + m a * (r : ℤ) ^ (a + 1) * B ^ a) =
        -(m a * (r : ℤ) ^ (a + 1) * B ^ a) := by ring
    rw [hdiff]
    exact dvd_neg.mpr hterm
  have hfc :
      (∑ u ∈ Finset.range k, (rho u + r * m u) * (r * B) ^ u) ≡ c
        [ZMOD B ^ a] := by
    simpa [c, add_assoc] using hstep'.trans hterm_mod
  have hcy := hfc.symm.trans hfull'
  have hdiv : B ^ a ∣ y - c := hcy.dvd
  obtain ⟨d, hd⟩ := hdiv
  refine ⟨d, ?_, ?_⟩
  · change y - c = B ^ a * d
    exact hd
  · exact giraudin_B2_fresh_target_of_expansion
      (r := r) (B := B) a k rho m hak hB y d hfull (by
        change y - c = B ^ a * d
        exact hd)

/-- Two source row-three samples that have the same lower choices and hit the
same next-power residue must choose the same fresh digit. The quotient target
is obtained from each full expansion event, and equality of their lower
histories identifies the quotient; the width bound then lifts the modular
source-digit equality to equality of `Fin M` choices. -/
theorem sourceThirdDigit_sample_fresh_choice_injective {p q M : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 3) (a k : ℕ)
    (hakt : a < k) (hM : 0 < M) (hwidth : p * M < q) (y : ℤ)
    (choice₁ choice₂ : ℕ → Fin M)
    (hlower : ∀ u < a, choice₁ u = choice₂ u)
    (hevent₁ : (∑ u ∈ Finset.range k,
      sourceThirdDigit x j u (choice₁ u) * ((p : ℤ) * q) ^ u) ≡ y
        [ZMOD (q : ℤ) ^ (a + 1)])
    (hevent₂ : (∑ u ∈ Finset.range k,
      sourceThirdDigit x j u (choice₂ u) * ((p : ℤ) * q) ^ u) ≡ y
        [ZMOD (q : ℤ) ^ (a + 1)]) :
    choice₁ a = choice₂ a := by
  have hq : (q : ℤ) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime q).ne_zero
  have htarget₁ := giraudin_B2_fresh_target_exists_of_expansion
    (r := (p : ℤ)) (B := (q : ℤ)) a k
    (positiveSourceDigits x 2 j) (fun u => (choice₁ u).val) hakt hq y
    (by simpa [sourceThirdDigit] using hevent₁)
  have htarget₂ := giraudin_B2_fresh_target_exists_of_expansion
    (r := (p : ℤ)) (B := (q : ℤ)) a k
    (positiveSourceDigits x 2 j) (fun u => (choice₂ u).val) hakt hq y
    (by simpa [sourceThirdDigit] using hevent₂)
  obtain ⟨d₁, hd₁, hr₁⟩ := htarget₁
  obtain ⟨d₂, hd₂, hr₂⟩ := htarget₂
  have hoff :
      (∑ u ∈ Finset.range k, positiveSourceDigits x 2 j u *
        ((p : ℤ) * q) ^ u) +
        ∑ u ∈ Finset.range a, (p : ℤ) ^ (u + 1) *
          (((choice₁ u).val : ℤ) * (q : ℤ) ^ u) =
      (∑ u ∈ Finset.range k, positiveSourceDigits x 2 j u *
        ((p : ℤ) * q) ^ u) +
        ∑ u ∈ Finset.range a, (p : ℤ) ^ (u + 1) *
          (((choice₂ u).val : ℤ) * (q : ℤ) ^ u) := by
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    rw [hlower u (Finset.mem_range.mp hu)]
  have hpow : (q : ℤ) ^ a ≠ 0 := pow_ne_zero a hq
  have hd : d₁ = d₂ := by
    apply mul_left_cancel₀ hpow
    calc
      (q : ℤ) ^ a * d₁ = y - ((∑ u ∈ Finset.range k,
          positiveSourceDigits x 2 j u * ((p : ℤ) * q) ^ u) +
          ∑ u ∈ Finset.range a, (p : ℤ) ^ (u + 1) *
            (((choice₁ u).val : ℤ) * (q : ℤ) ^ u)) := hd₁.symm
      _ = y - ((∑ u ∈ Finset.range k,
          positiveSourceDigits x 2 j u * ((p : ℤ) * q) ^ u) +
          ∑ u ∈ Finset.range a, (p : ℤ) ^ (u + 1) *
            (((choice₂ u).val : ℤ) * (q : ℤ) ^ u)) := by rw [hoff]
      _ = (q : ℤ) ^ a * d₂ := hd₂
  rw [hd] at hr₁
  have hres :
      ((choice₁ a).val : ℤ) * (p : ℤ) ^ (a + 1) ≡
        ((choice₂ a).val : ℤ) * (p : ℤ) ^ (a + 1) [ZMOD (q : ℤ)] := by
    exact hr₁.trans hr₂.symm
  have hcast := (ZMod.intCast_eq_intCast_iff _ _ q).2 hres
  have hcast' :
      (choice₁ a).val * (p : ZMod q) ^ (a + 1) =
        (choice₂ a).val * (p : ZMod q) ^ (a + 1) := by
    simpa using hcast
  have hscaled :
      (p : ZMod q) ^ a *
        (sourceThirdDigit x j a (choice₁ a) : ZMod q) =
      (p : ZMod q) ^ a *
        (sourceThirdDigit x j a (choice₂ a) : ZMod q) := by
    unfold sourceThirdDigit
    calc
      (p : ZMod q) ^ a *
          (((positiveSourceDigits x 2 j a + (p : ℤ) * (choice₁ a).val : ℤ) : ZMod q)) =
        (p : ZMod q) ^ a *
          ((positiveSourceDigits x 2 j a : ℤ) : ZMod q) +
            (choice₁ a).val * (p : ZMod q) ^ (a + 1) := by
              rw [Int.cast_add, Int.cast_mul, pow_succ]
              push_cast
              ring
      _ = (p : ZMod q) ^ a *
          ((positiveSourceDigits x 2 j a : ℤ) : ZMod q) +
            (choice₂ a).val * (p : ZMod q) ^ (a + 1) := by rw [hcast']
      _ = (p : ZMod q) ^ a *
          (((positiveSourceDigits x 2 j a + (p : ℤ) * (choice₂ a).val : ℤ) : ZMod q)) := by
              rw [Int.cast_add, Int.cast_mul, pow_succ]
              push_cast
              ring
  have hpq : p < q := by
    have hpm : p ≤ p * M := by nlinarith
    omega
  have hqnot : ¬ q ∣ p := by
    intro hdiv
    have hle := Nat.le_of_dvd (Fact.out : Nat.Prime p).pos hdiv
    omega
  have hcoeff : (p : ZMod q) ^ a ≠ 0 := by
    apply pow_ne_zero
    intro hz
    exact hqnot ((ZMod.natCast_eq_zero_iff p q).mp hz)
  have hdigit := mul_left_cancel₀ hcoeff hscaled
  have hmod : sourceThirdDigit x j a (choice₁ a) ≡
      sourceThirdDigit x j a (choice₂ a) [ZMOD (q : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ q).1 hdigit
  exact sourceThirdDigit_modEq_injective x j a hwidth
    (choice₁ a) (choice₂ a) hmod

/-- A complete `B₂`-adic evaluation residue determines every sampled
row-three digit, provided the lower choices enter the expansion in the source
form. This iterates the one-step history argument through all positions. -/
theorem sourceThirdDigit_sample_expansion_injective {p q M k : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 3)
    (hM : 0 < M) (hwidth : p * M < q)
    (choice₁ choice₂ : ℕ → Fin M) (y : ℤ)
    (hevent₁ : (∑ u ∈ Finset.range k,
      sourceThirdDigit x j u (choice₁ u) * ((p : ℤ) * q) ^ u) ≡ y
        [ZMOD (q : ℤ) ^ k])
    (hevent₂ : (∑ u ∈ Finset.range k,
      sourceThirdDigit x j u (choice₂ u) * ((p : ℤ) * q) ^ u) ≡ y
        [ZMOD (q : ℤ) ^ k]) :
    ∀ a < k, choice₁ a = choice₂ a := by
  have hpoint : ∀ a < k, choice₁ a = choice₂ a := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro hak
      have hlower : ∀ u < a, choice₁ u = choice₂ u := by
        intro u hu
        exact ih u hu (by omega)
      have hpow : a + 1 ≤ k := by omega
      have hdiv : (q : ℤ) ^ (a + 1) ∣ (q : ℤ) ^ k :=
        pow_dvd_pow _ hpow
      have h₁ := Int.ModEq.of_dvd hdiv hevent₁
      have h₂ := Int.ModEq.of_dvd hdiv hevent₂
      exact sourceThirdDigit_sample_fresh_choice_injective x j a k
        (by omega) hM hwidth y choice₁ choice₂ hlower h₁ h₂
  exact hpoint

/-- A residue modulo `q^j` fixes the first `j` source row-three choices,
even when the expansion contains further digits. Reducing to each next-power
modulus and applying the fresh-choice uniqueness lemma recovers the prefix. -/
theorem sourceThirdDigit_sample_prefix_injective {p q M k j : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (label : Fin 3) (hjk : j ≤ k)
    (hM : 0 < M) (hwidth : p * M < q)
    (choice₁ choice₂ : ℕ → Fin M) (y : ℤ)
    (hevent₁ : (∑ u ∈ Finset.range k,
      sourceThirdDigit x label u (choice₁ u) * ((p : ℤ) * q) ^ u) ≡ y
        [ZMOD (q : ℤ) ^ j])
    (hevent₂ : (∑ u ∈ Finset.range k,
      sourceThirdDigit x label u (choice₂ u) * ((p : ℤ) * q) ^ u) ≡ y
        [ZMOD (q : ℤ) ^ j]) :
    ∀ a < j, choice₁ a = choice₂ a := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro haj
    have hlower : ∀ u < a, choice₁ u = choice₂ u := by
      intro u hu
      exact ih u hu (by omega)
    have hdiv : (q : ℤ) ^ (a + 1) ∣ (q : ℤ) ^ j :=
      pow_dvd_pow _ (by omega)
    exact sourceThirdDigit_sample_fresh_choice_injective x label a k
      (by omega) hM hwidth y choice₁ choice₂ hlower
      (Int.ModEq.of_dvd hdiv hevent₁)
      (Int.ModEq.of_dvd hdiv hevent₂)

/-- The first `j` sampled digits have at most one preimage under their
`q^j` source-expansion residue. This is a finite-fiber form of the prefix
uniqueness result and is the combinatorial core of the auxiliary-prime cap. -/
theorem sourceThirdDigit_prefix_residue_fiber_card_le_one {p q M j : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (label : Fin 3)
    (hM : 0 < M) (hwidth : p * M < q) (target : ℤ) :
    Fintype.card {digits : Fin j → Fin M //
      (∑ u ∈ Finset.range j,
        sourceThirdDigit x label u
          (if hu : u < j then digits ⟨u, hu⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * q) ^ u) ≡ target [ZMOD (q : ℤ) ^ j]} ≤ 1 := by
  classical
  let extend : (Fin j → Fin M) → ℕ → Fin M := fun digits u =>
    if hu : u < j then digits ⟨u, hu⟩ else ⟨0, hM⟩
  rw [Fintype.card_le_one_iff]
  intro a b
  apply Subtype.ext
  funext u
  have heq := sourceThirdDigit_sample_prefix_injective
    (x := x) (label := label) (hjk := le_rfl) hM hwidth
    (extend a.val) (extend b.val) target a.property b.property
  have hu := heq u.val u.isLt
  simpa [extend] using hu

/-- For two independent row-three entries, a prescribed pair of residues
modulo `q^j` determines their two length-`j` sampled prefixes. This is the
finite fiber statement corresponding to the source's `M^(-2j)` cap. -/
theorem sourceThirdDigit_two_prefix_residue_fiber_card_le_one
    {p q M j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hM : 0 < M) (hwidth : p * M < q) (target : Fin 2 → ℤ) :
    Fintype.card {digits : Fin 2 → Fin j → Fin M // ∀ i,
      (∑ u ∈ Finset.range j,
        sourceThirdDigit x (labels i) u
          (if hu : u < j then digits i ⟨u, hu⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * q) ^ u) ≡ target i [ZMOD (q : ℤ) ^ j]} ≤ 1 := by
  classical
  let extend : (Fin 2 → Fin j → Fin M) → Fin 2 → ℕ → Fin M :=
    fun digits i u => if hu : u < j then digits i ⟨u, hu⟩ else ⟨0, hM⟩
  rw [Fintype.card_le_one_iff]
  intro a b
  apply Subtype.ext
  funext i
  funext u
  have heq := sourceThirdDigit_sample_prefix_injective
    (x := x) (label := labels i) (hjk := le_rfl) hM hwidth
    (extend a.val i) (extend b.val i) (target i)
    (by simpa [extend] using a.property i)
    (by simpa [extend] using b.property i)
  have hu := heq u.val u.isLt
  simpa [extend] using hu

/-- For two independent row-three expansions, a fixed pair of residues
modulo `q^j` leaves at most `M^(2*(k-j))` full samples. The residue determines
the first `j` digits of each entry; only the suffix remains free. -/
theorem sourceThirdDigit_two_full_residue_fiber_card_le
    {p q M k j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hjk : j ≤ k) (hM : 0 < M) (hwidth : p * M < q)
    (target : Fin 2 → ℤ) :
    Fintype.card {digits : Fin 2 → Fin k → Fin M // ∀ i,
      (∑ u ∈ Finset.range k,
        sourceThirdDigit x (labels i) u
          (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * q) ^ u) ≡ target i [ZMOD (q : ℤ) ^ j]} ≤
      M ^ (2 * (k - j)) := by
  classical
  let extend : (Fin 2 → Fin k → Fin M) → Fin 2 → ℕ → Fin M :=
    fun digits i u => if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩
  let suffix : (Fin 2 → Fin k → Fin M) → (Fin 2 → Fin (k - j) → Fin M) :=
    fun digits i t => digits i ⟨j + t.val, by omega⟩
  let good : (Fin 2 → Fin k → Fin M) → Prop := fun digits => ∀ i,
    (∑ u ∈ Finset.range k,
      sourceThirdDigit x (labels i) u (extend digits i u) *
        ((p : ℤ) * q) ^ u) ≡ target i [ZMOD (q : ℤ) ^ j]
  apply Nat.le_trans (Fintype.card_le_of_injective
    (fun d : {digits : Fin 2 → Fin k → Fin M // good digits} => suffix d.val) ?_)
  · simp [Fintype.card_pi, pow_mul, Nat.mul_comm]
  · intro a b hab
    apply Subtype.ext
    funext i
    funext u
    by_cases hu : u.val < j
    · have hsame := sourceThirdDigit_sample_prefix_injective
        (x := x) (label := labels i) (hjk := hjk) hM hwidth
        (extend a.val i) (extend b.val i) (target i)
        (by simpa [good, extend] using a.property i)
        (by simpa [good, extend] using b.property i)
      simpa [extend, u.isLt] using hsame u.val hu
    · have hidx : j + (u.val - j) = u.val := by omega
      have htbound : u.val - j < k - j := by omega
      let t : Fin (k - j) := ⟨u.val - j, htbound⟩
      have htails := hab
      have hval := congrFun (congrFun htails i) t
      simpa [suffix, t, hidx] using hval

/-- In the uniform finite sample space of two length-`k` row-three digit
sequences, fixing the two expansion residues modulo `q^j` has probability at
most `M^(-2j)`, expressed exactly as a rational cardinality ratio. -/
theorem sourceThirdDigit_two_full_residue_probability_le
    {p q M k j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hjk : j ≤ k) (hM : 0 < M) (hwidth : p * M < q)
    (target : Fin 2 → ℤ) :
    (Fintype.card {digits : Fin 2 → Fin k → Fin M // ∀ i,
      (∑ u ∈ Finset.range k,
        sourceThirdDigit x (labels i) u
          (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * q) ^ u) ≡ target i [ZMOD (q : ℤ) ^ j]} : ℚ) /
        (M : ℚ) ^ (2 * k) ≤ 1 / (M : ℚ) ^ (2 * j) := by
  classical
  have hcount := sourceThirdDigit_two_full_residue_fiber_card_le
    x labels hjk hM hwidth target
  have hcountQ :
      (Fintype.card {digits : Fin 2 → Fin k → Fin M // ∀ i,
        (∑ u ∈ Finset.range k,
          sourceThirdDigit x (labels i) u
            (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩) *
            ((p : ℤ) * q) ^ u) ≡ target i [ZMOD (q : ℤ) ^ j]} : ℚ) ≤
        (M : ℚ) ^ (2 * (k - j)) := by
    exact_mod_cast hcount
  have hMq : (0 : ℚ) < M := Nat.cast_pos.mpr hM
  have hden₁ : (0 : ℚ) < (M : ℚ) ^ (2 * k) := pow_pos hMq _
  have hden₂ : (0 : ℚ) < (M : ℚ) ^ (2 * j) := pow_pos hMq _
  have hexp : 2 * (k - j) + 2 * j = 2 * k := by omega
  have hpow : (M : ℚ) ^ (2 * (k - j)) * (M : ℚ) ^ (2 * j) =
      (M : ℚ) ^ (2 * k) := by
    rw [← pow_add, hexp]
  rw [div_le_div_iff₀ hden₁ hden₂]
  calc
    (Fintype.card {digits : Fin 2 → Fin k → Fin M // ∀ i,
      (∑ u ∈ Finset.range k,
        sourceThirdDigit x (labels i) u
          (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * q) ^ u) ≡ target i [ZMOD (q : ℤ) ^ j]} : ℚ) *
        (M : ℚ) ^ (2 * j) ≤
      (M : ℚ) ^ (2 * (k - j)) * (M : ℚ) ^ (2 * j) :=
        mul_le_mul_of_nonneg_right hcountQ (le_of_lt hden₂)
    _ = (M : ℚ) ^ (2 * k) := hpow
    _ = 1 * (M : ℚ) ^ (2 * k) := by ring

/-- An equality in `ZMod n` gives the corresponding integer congruence to the
canonical representative, provided the modulus is nonzero. -/
theorem int_modEq_zmod_val {n : ℕ} (hn : n ≠ 0) (a : ℤ) (z : ZMod n)
    (h : (a : ZMod n) = z) : a ≡ (z.val : ℤ) [ZMOD (n : ℤ)] := by
  let _ : NeZero n := ⟨hn⟩
  have hz : ((z.val : ℤ) : ZMod n) = z := by
    rw [Int.cast_natCast]
    simp
  exact (ZMod.intCast_eq_intCast_iff _ _ n).1 (h.trans hz.symm)

/-- If every two-by-two minor vanishes and the upper-left entry is a unit,
every row of the matrix factors through its first column and its first row.
This is the explicit rank-one factorization used by the source's collision
indicator. -/
theorem matrix_factorization_of_all_two_by_two_minors_zero
    {R : Type*} [CommRing R] (C : Matrix (Fin 3) (Fin 3) R)
    (pivotInv : R) (hinv : pivotInv * C 0 0 = 1)
    (hminor : ∀ r s u v, r ≠ s → u ≠ v →
      C r u * C s v = C r v * C s u) :
    ∀ i j, C i j = (pivotInv * C i 0) * C 0 j := by
  intro i j
  by_cases hi : i = 0
  · subst i
    simp [hinv]
  · by_cases hj : j = 0
    · subst j
      calc
        C i 0 = C i 0 * 1 := by simp
        _ = C i 0 * (pivotInv * C 0 0) := by rw [hinv]
        _ = (pivotInv * C i 0) * C 0 0 := by ring
    · have hm := hminor 0 i 0 j (by simpa using Ne.symm hi) (by simpa using Ne.symm hj)
      calc
        C i j = 1 * C i j := by rw [one_mul]
        _ = (pivotInv * C 0 0) * C i j := by rw [hinv]
        _ = pivotInv * (C 0 0 * C i j) := by ring
        _ = pivotInv * (C 0 j * C i 0) := by rw [hm]
        _ = (pivotInv * C i 0) * C 0 j := by ring

/-- Over a field, the explicit factorization implies that the matrix has rank
at most one in Mathlib's matrix-rank convention. -/
theorem matrix_rank_le_one_of_all_two_by_two_minors_zero
    {R : Type*} [Field R] (C : Matrix (Fin 3) (Fin 3) R)
    (pivotInv : R) (hinv : pivotInv * C 0 0 = 1)
    (hminor : ∀ r s u v, r ≠ s → u ≠ v →
      C r u * C s v = C r v * C s u) :
    C.rank ≤ 1 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hspan : Submodule.span R (Set.range C.row) ≤
      Submodule.span R ({C.row 0} : Set (Fin 3 → R)) := by
    apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    have hrow : C.row i = (pivotInv * C i 0) • C.row 0 := by
      ext j
      change C i j = (pivotInv * C i 0) * C 0 j
      exact matrix_factorization_of_all_two_by_two_minors_zero C pivotInv hinv hminor i j
    rw [hrow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  calc
    Module.finrank R (Submodule.span R (Set.range C.row)) ≤
        Module.finrank R (Submodule.span R ({C.row 0} : Set (Fin 3 → R))) :=
      Submodule.finrank_mono hspan
    _ ≤ 1 := by
      simpa using (finrank_span_le_card ({C.row 0} : Set (Fin 3 → R)))

/-- Vanishing of the two pivot minors determines both bottom entries from
the fixed pivot column and top row. This isolates the algebraic matrix step
that supplies the two residue targets for the auxiliary-prime count. -/
theorem rowThreeEntries_of_vanishing_pivot_minors {R : Type*} [CommRing R]
    (pivot pivotInv firstBottom : R)
    (top : Fin 2 → R) (bottom : Fin 2 → R)
    (hinv : pivotInv * pivot = 1)
    (hminor : ∀ i, pivot * bottom i = firstBottom * top i) :
    ∀ i, bottom i = pivotInv * firstBottom * top i := by
  intro i
  calc
    bottom i = 1 * bottom i := by rw [one_mul]
    _ = (pivotInv * pivot) * bottom i := by rw [hinv]
    _ = pivotInv * (pivot * bottom i) := by ring
    _ = pivotInv * (firstBottom * top i) := by rw [hminor i]
    _ = pivotInv * firstBottom * top i := by ring

/-- An implication between predicates induces an injection of their finite
subtypes, hence the corresponding cardinality inequality. -/
theorem subtype_card_le_of_imp {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ a, P a → Q a) :
    Fintype.card {a : α // P a} ≤ Fintype.card {a : α // Q a} := by
  classical
  apply Fintype.card_le_of_injective
    (fun a : {a : α // P a} => (⟨a.val, h a.val a.property⟩ : {a : α // Q a}))
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun z : {a : α // Q a} => z.val) hab

/-- Vanishing of every two-by-two minor includes the two minors with rows
zero and two, and columns zero and `i.succ`. -/
theorem pivot_minors_of_all_two_by_two_minors_zero {R : Type*} [CommRing R]
    (C : Matrix (Fin 3) (Fin 3) R)
    (hminor : ∀ r s u v, r ≠ s → u ≠ v →
      C r u * C s v = C r v * C s u) :
    ∀ i : Fin 2, C 0 0 * C 2 (Fin.succ i) = C 2 0 * C 0 (Fin.succ i) := by
  intro i
  have h := hminor 0 2 0 (Fin.succ i) (by decide) (Fin.succ_ne_zero _).symm
  calc
    C 0 0 * C 2 (Fin.succ i) = C 0 (Fin.succ i) * C 2 0 := h
    _ = C 2 0 * C 0 (Fin.succ i) := mul_comm _ _

/-- The paper's two pivot-minor conditions force the two sampled entry
expansions into one fixed pair of residue fibers. Combining that inclusion
with the exact prefix count gives the auxiliary-prime cardinality cap. -/
theorem sourceThirdDigit_two_full_residue_minor_event_card_le
    {p q M k j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hjk : j ≤ k) (hM : 0 < M) (hwidth : p * M < q)
    (pivot pivotInv firstBottom : ZMod (q ^ j))
    (top : Fin 2 → ZMod (q ^ j))
    (hinv : pivotInv * pivot = 1) :
    Fintype.card {digits : Fin 2 → Fin k → Fin M // ∀ i,
      pivot * (((∑ u ∈ Finset.range k,
        sourceThirdDigit x (labels i) u
          (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * q) ^ u) : ℤ) : ZMod (q ^ j)) =
            firstBottom * top i} ≤ M ^ (2 * (k - j)) := by
  classical
  let expansion : (Fin 2 → Fin k → Fin M) → Fin 2 → ℤ := fun digits i =>
    ∑ u ∈ Finset.range k,
      sourceThirdDigit x (labels i) u
        (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩) *
        ((p : ℤ) * q) ^ u
  let target : Fin 2 → ℤ := fun i =>
    ((pivotInv * firstBottom * top i).val : ℤ)
  have hmodulus : q ^ j ≠ 0 := pow_ne_zero j (Fact.out : Nat.Prime q).ne_zero
  have himp : ∀ digits : Fin 2 → Fin k → Fin M,
      (∀ i, pivot * (expansion digits i : ZMod (q ^ j)) = firstBottom * top i) →
      ∀ i, expansion digits i ≡ target i [ZMOD (q : ℤ) ^ j] := by
    intro digits hevent i
    have hentries := rowThreeEntries_of_vanishing_pivot_minors
      pivot pivotInv firstBottom top
      (fun i => (expansion digits i : ZMod (q ^ j))) hinv hevent
    have hres : (expansion digits i : ZMod (q ^ j)) =
        pivotInv * firstBottom * top i := hentries i
    have hcong := int_modEq_zmod_val hmodulus (expansion digits i)
      (pivotInv * firstBottom * top i) hres
    simpa [target, Nat.cast_pow] using hcong
  have hcard := subtype_card_le_of_imp
    (fun digits : Fin 2 → Fin k → Fin M =>
      ∀ i, pivot * (expansion digits i : ZMod (q ^ j)) = firstBottom * top i)
    (fun digits => ∀ i,
      expansion digits i ≡ target i [ZMOD (q : ℤ) ^ j]) himp
  calc
    Fintype.card {digits : Fin 2 → Fin k → Fin M // ∀ i,
      pivot * (((∑ u ∈ Finset.range k,
        sourceThirdDigit x (labels i) u
          (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * q) ^ u) : ℤ) : ZMod (q ^ j)) =
            firstBottom * top i} ≤
        Fintype.card {digits : Fin 2 → Fin k → Fin M // ∀ i,
          expansion digits i ≡ target i [ZMOD (q : ℤ) ^ j]} := by
      simpa [expansion] using hcard
    _ ≤ M ^ (2 * (k - j)) := by
      exact sourceThirdDigit_two_full_residue_fiber_card_le
        x labels hjk hM hwidth target

/-- The full two-by-two-minor event for a varying matrix is contained in the
fixed two-entry expansion fiber once its conditioned pivot, first-bottom
entry, and top-row entries are fixed. This is the direct auxiliary-prime
count for the Smith event, assuming its all-minors characterization. -/
theorem sourceThirdDigit_two_full_residue_all_minors_card_le
    {p q M k j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hjk : j ≤ k) (hM : 0 < M) (hwidth : p * M < q)
    (C : (Fin 2 → Fin k → Fin M) → Matrix (Fin 3) (Fin 3) (ZMod (q ^ j)))
    (pivot pivotInv firstBottom : ZMod (q ^ j)) (top : Fin 2 → ZMod (q ^ j))
    (hinv : pivotInv * pivot = 1)
    (hpivot : ∀ digits, C digits 0 0 = pivot)
    (hfirstBottom : ∀ digits, C digits 2 0 = firstBottom)
    (htop : ∀ digits i, C digits 0 (Fin.succ i) = top i)
    (hexpansion : ∀ digits i,
      C digits 2 (Fin.succ i) =
        ((∑ u ∈ Finset.range k,
          sourceThirdDigit x (labels i) u
            (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩) *
            ((p : ℤ) * q) ^ u : ℤ) : ZMod (q ^ j))) :
    Fintype.card {digits : Fin 2 → Fin k → Fin M //
      ∀ r s u v, r ≠ s → u ≠ v →
        C digits r u * C digits s v = C digits r v * C digits s u} ≤
      M ^ (2 * (k - j)) := by
  classical
  let expansion : (Fin 2 → Fin k → Fin M) → Fin 2 → ℤ := fun digits i =>
    ∑ u ∈ Finset.range k,
      sourceThirdDigit x (labels i) u
        (if hu : u < k then digits i ⟨u, hu⟩ else ⟨0, hM⟩) *
        ((p : ℤ) * q) ^ u
  have hminor : ∀ digits, (∀ r s u v, r ≠ s → u ≠ v →
      C digits r u * C digits s v = C digits r v * C digits s u) →
      ∀ i, pivot * (expansion digits i : ZMod (q ^ j)) = firstBottom * top i := by
    intro digits hevent i
    have hm := pivot_minors_of_all_two_by_two_minors_zero (C digits) hevent
    simpa [hpivot digits, hfirstBottom digits, htop digits i,
      hexpansion digits i, expansion] using hm i
  have hcard := subtype_card_le_of_imp
    (fun digits : Fin 2 → Fin k → Fin M =>
      ∀ r s u v, r ≠ s → u ≠ v →
        C digits r u * C digits s v = C digits r v * C digits s u)
    (fun digits => ∀ i,
      pivot * (expansion digits i : ZMod (q ^ j)) = firstBottom * top i)
    hminor
  calc
    Fintype.card {digits : Fin 2 → Fin k → Fin M //
      ∀ r s u v, r ≠ s → u ≠ v →
        C digits r u * C digits s v = C digits r v * C digits s u} ≤
        Fintype.card {digits : Fin 2 → Fin k → Fin M // ∀ i,
          pivot * (expansion digits i : ZMod (q ^ j)) = firstBottom * top i} := by
      simpa using hcard
    _ ≤ M ^ (2 * (k - j)) := by
      simpa [expansion] using sourceThirdDigit_two_full_residue_minor_event_card_le
        x labels hjk hM hwidth pivot pivotInv firstBottom top hinv

/-- The finite space of independent row-three digit choices, one per column
and position. -/
abbrev GiraudinDigitSample (M : ℕ) := Fin 3 → Fin 1260 → Fin M

theorem giraudinDigitSample_card (M : ℕ) :
    Nat.card (GiraudinDigitSample M) = M ^ (3 * 1260) := by
  simp [GiraudinDigitSample, ← pow_mul, Nat.mul_comm]

/-- Splitting a range whose length is divisible by `p` into quotient and
remainder coordinates. The second coordinate is exactly the residue modulo
`p`, which is the uniformity fact needed for the row-three digits. -/
def finQuotientRemainderEquiv (p M : ℕ) (h : p ∣ M) :
    Fin M ≃ Fin (M / p) × Fin p := by
  let hm := Nat.div_mul_cancel h
  exact (finCongr hm).symm.trans finProdFinEquiv.symm

theorem finQuotientRemainderEquiv_snd (p M : ℕ) (h : p ∣ M)
    (m : Fin M) :
    (finQuotientRemainderEquiv p M h m).2.val = m.val % p := by
  simp [finQuotientRemainderEquiv, finProdFinEquiv]

theorem fin_mod_fiber_card (p M : ℕ) (h : p ∣ M) (a : Fin p) :
    Fintype.card {m : Fin M // m.val % p = a.val} = M / p := by
  let e := finQuotientRemainderEquiv p M h
  have hp : ∀ m : Fin M, m.val % p = a.val ↔ (e m).2 = a := by
    intro m
    constructor
    · intro hm
      apply Fin.ext
      simpa [e, finQuotientRemainderEquiv_snd] using hm
    · intro hm
      have hv := congrArg Fin.val hm
      simpa [e, finQuotientRemainderEquiv_snd] using hv
  let f : {z : Fin (M / p) × Fin p // z.2 = a} ≃ Fin (M / p) := {
    toFun := fun z => z.1.1
    invFun := fun q => ⟨(q, a), rfl⟩
    left_inv := by
      intro z
      apply Subtype.ext
      rcases z with ⟨⟨q, b⟩, hb⟩
      apply Prod.ext
      · rfl
      · exact hb.symm
    right_inv := by intro q; rfl }
  calc
    Fintype.card {m : Fin M // m.val % p = a.val} =
        Fintype.card {z : Fin (M / p) × Fin p // z.2 = a} :=
      Fintype.card_congr (e.subtypeEquiv hp)
    _ = Fintype.card (Fin (M / p)) := Fintype.card_congr f
    _ = M / p := by simp

theorem giraudinM_divisible (p : ℕ) : p ∣ 4800 * 1260^2 * p^3 := by
  refine ⟨4800 * 1260^2 * p^2, ?_⟩
  ring

theorem giraudinM_quotient (p : ℕ) (hp : 0 < p) :
    (4800 * 1260^2 * p^3) / p = 4800 * 1260^2 * p^2 := by
  rw [show 4800 * 1260^2 * p^3 = (4800 * 1260^2 * p^2) * p by ring]
  exact Nat.mul_div_left _ hp

theorem giraudinM_mod_fiber_card (p : ℕ) (hp : 0 < p) (a : Fin p) :
    Fintype.card {m : Fin (4800 * 1260^2 * p^3) // m.val % p = a.val} =
      4800 * 1260^2 * p^2 := by
  rw [fin_mod_fiber_card p _ (giraudinM_divisible p) a, giraudinM_quotient p hp]

/-- A fresh row-three digit remains uniform after any nonconstant affine
congruence modulo the source prime: each prescribed value is attained exactly
`M/p` times. This is the one-digit counting step used in the conditional
moment argument. -/
theorem affine_mod_fiber_card (p M : ℕ) [Fact p.Prime] (h : p ∣ M)
    (a b y : ZMod p) (ha : a ≠ 0) :
    Fintype.card {m : Fin M // a * (m.val : ZMod p) + b = y} = M / p := by
  let z : ZMod p := a⁻¹ * (y - b)
  let c : Fin p := ⟨z.val, z.val_lt⟩
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hcastmod (n : ℕ) : ((n % p : ℕ) : ZMod p) = (n : ZMod p) := by
    rw [← Nat.mod_add_div n p]
    simp
  have hpred : ∀ m : Fin M,
      (a * (m.val : ZMod p) + b = y) ↔ m.val % p = c.val := by
    intro m
    constructor
    · intro hm
      have hz : ((m.val % p : ℕ) : ZMod p) = z := by
        rw [hcastmod]
        dsimp [z]
        have heq := congrArg (fun t : ZMod p => a⁻¹ * (t - b)) hm
        simpa [ha] using heq
      have hv := congrArg ZMod.val hz
      have hlt : m.val % p < p := Nat.mod_lt _ hp
      simpa [c, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] using hv
    · intro hm
      have hz : ((m.val % p : ℕ) : ZMod p) = z := by
        apply ZMod.val_injective p
        have hlt : m.val % p < p := Nat.mod_lt _ hp
        simpa [c, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] using hm
      change ((m.val % p : ℕ) : ZMod p) = z at hz
      have hz' : (m.val : ZMod p) = z := (hcastmod m.val).symm.trans hz
      have hc := congrArg (fun t : ZMod p => a * t + b) hz'
      have hsolve : a * z + b = y := by
        dsimp [z]
        field_simp [ha]
        ring
      exact hc.trans hsolve
  calc
    Fintype.card {m : Fin M // a * (m.val : ZMod p) + b = y} =
        Fintype.card {m : Fin M // m.val % p = c.val} :=
      Fintype.card_congr ((Equiv.refl (Fin M)).subtypeEquiv hpred)
    _ = M / p := fin_mod_fiber_card p M h c

/-- Powers of a residue coprime to the source prime remain nonzero in its
prime field; these are precisely the coefficients of the later base-`r`
digit constraints. -/
theorem nat_power_zmod_ne_zero (p B e : ℕ) [Fact p.Prime]
    (hB : ¬ p ∣ B) : (B : ZMod p)^e ≠ 0 := by
  apply pow_ne_zero
  intro hzero
  exact hB ((ZMod.natCast_eq_zero_iff B p).mp hzero)

/-- The source's later-digit coefficient `B₂^e` is invertible modulo `r`
when `B₂` is distinct from the source prime. Thus the affine digit constraint
at each such step has the exact uniform fiber size `M/r`. -/
theorem giraudin_power_digit_fiber_card (p M B e : ℕ) [Fact p.Prime]
    (hdiv : p ∣ M) (hB : ¬ p ∣ B) (b y : ZMod p) :
    Fintype.card {m : Fin M // (B : ZMod p)^e * (m.val : ZMod p) + b = y} =
      M / p :=
  affine_mod_fiber_card p M hdiv _ b y (nat_power_zmod_ne_zero p B e hB)

/-- Updating position `a` in a sampled digit sequence leaves its lower
prefix sum unchanged. This is the shared-offset fact needed when comparing
two fresh-digit constraints with the same fixed history. -/
theorem sourceThirdDigit_lower_prefix_update_eq
    {p M k : ℕ} (hM : 0 < M) (a : ℕ) (hak : a < k)
    (base : Fin 2 → Fin k → Fin M) (u : Fin 2 → Fin M)
    (i : Fin 2) (B₂ : ℤ) :
    (∑ v ∈ Finset.range a, (p : ℤ) ^ (v + 1) *
      (if hv : v < k then
        (if (⟨v, hv⟩ : Fin k).val = a then u i else base i ⟨v, hv⟩)
       else ⟨0, hM⟩).val * B₂^v) =
    ∑ v ∈ Finset.range a, (p : ℤ) ^ (v + 1) *
      (if hv : v < k then base i ⟨v, hv⟩ else ⟨0, hM⟩).val * B₂^v := by
  apply Finset.sum_congr rfl
  intro v hv
  have hva : v < a := Finset.mem_range.mp hv
  have hvk : v < k := by omega
  have hvne : (⟨v, hvk⟩ : Fin k).val ≠ a := by simp; omega
  simp [hvk, hvne]

/-- Two sampled expansions with the same lower-digit history and the same
high-power target must satisfy the same affine residue condition at the
current digit. This packages the quotient uniqueness needed for a genuine
fresh-digit fiber bound. -/
theorem sourceThirdDigit_fresh_residue_equal_of_common_history
    {p M k : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (label : Fin 3)
    (a : ℕ) (hak : a < k) (B₂ y : ℤ)
    (choice₀ choice₁ : ℕ → Fin M)
    (hfull₀ : (∑ v ∈ Finset.range k,
      sourceThirdDigit x label v (choice₀ v) * ((p : ℤ) * B₂)^v) ≡
        y [ZMOD (p : ℤ)^(a+2)])
    (hfull₁ : (∑ v ∈ Finset.range k,
      sourceThirdDigit x label v (choice₁ v) * ((p : ℤ) * B₂)^v) ≡
        y [ZMOD (p : ℤ)^(a+2)])
    (hlower : (∑ v ∈ Finset.range a,
      (p : ℤ)^(v+1) * (choice₀ v).val * B₂^v) =
      ∑ v ∈ Finset.range a,
      (p : ℤ)^(v+1) * (choice₁ v).val * B₂^v) :
    ((choice₀ a).val : ZMod p) * (B₂ : ZMod p)^a =
      ((choice₁ a).val : ZMod p) * (B₂ : ZMod p)^a := by
  obtain ⟨d₀, hq₀, hdigit₀⟩ := sourceThirdDigit_sample_r_fresh_parameter_residue_zmod
    x label a k choice₀ hak B₂ y hfull₀
  obtain ⟨d₁, hq₁, hdigit₁⟩ := sourceThirdDigit_sample_r_fresh_parameter_residue_zmod
    x label a k choice₁ hak B₂ y hfull₁
  have hpne : (p : ℤ)^(a+1) ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
  have hmul : (p : ℤ)^(a+1) * d₀ = (p : ℤ)^(a+1) * d₁ := by
    calc
      (p : ℤ)^(a+1) * d₀ = y - ((∑ v ∈ Finset.range k,
          positiveSourceDigits x 2 label v * ((p : ℤ) * B₂)^v) +
          ∑ v ∈ Finset.range a,
            (p : ℤ)^(v+1) * (choice₀ v).val * B₂^v) := hq₀.symm
      _ = y - ((∑ v ∈ Finset.range k,
          positiveSourceDigits x 2 label v * ((p : ℤ) * B₂)^v) +
          ∑ v ∈ Finset.range a,
            (p : ℤ)^(v+1) * (choice₁ v).val * B₂^v) := by rw [hlower]
      _ = (p : ℤ)^(a+1) * d₁ := hq₁
  have hdeq : d₀ = d₁ := mul_left_cancel₀ hpne hmul
  exact hdigit₀.trans (by rw [hdeq]; exact hdigit₁.symm)

/-- After cancelling the invertible factor `r^u` modulo the auxiliary prime,
any two row-three digits with the same `B₂`-adic digit residue must agree.
This combines the digit interval bound with the prime choice `B₂ > rM`. -/
theorem sourceThirdDigit_scaled_modEq_injective {p M q e : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 3) (v : ℕ)
    (hM : 0 < M) (hwidth : p * M < q) :
    ∀ a b : Fin M,
      (p : ZMod q)^e * (sourceThirdDigit x j v a : ZMod q) =
        (p : ZMod q)^e * (sourceThirdDigit x j v b : ZMod q) → a = b := by
  intro a b heq
  have hpq : p < q := by
    have hpm : p ≤ p * M := by nlinarith
    omega
  have hqnot : ¬ q ∣ p := by
    intro hdiv
    have hle := Nat.le_of_dvd (by exact (Fact.out : Nat.Prime p).pos) hdiv
    omega
  have hcoeff : (p : ZMod q)^e ≠ 0 := nat_power_zmod_ne_zero q p e hqnot
  have hdigits : (sourceThirdDigit x j v a : ZMod q) =
      (sourceThirdDigit x j v b : ZMod q) := mul_left_cancel₀ hcoeff heq
  have hmod : sourceThirdDigit x j v a ≡ sourceThirdDigit x j v b
      [ZMOD (q : ℤ)] := (ZMod.intCast_eq_intCast_iff _ _ q).1 hdigits
  exact sourceThirdDigit_modEq_injective x j v hwidth a b hmod

/-- A history of digit choices, stored newest digit first, is valid when
its newest choice is allowed by the preceding history and the shorter tail is
valid. This makes the lower-digit conditioning in the paper explicit. -/
def AdaptiveValid {α : Type*} (ok : List α → α → Prop) :
    (n : ℕ) → List.Vector α n → Prop
  | 0, _ => True
  | n + 1, v => AdaptiveValid ok n v.tail ∧ ok v.tail.toList v.head

def AdaptiveList {α : Type*} (ok : List α → α → Prop) : List α → Prop
  | [] => True
  | a :: rest => AdaptiveList ok rest ∧ ok rest a

theorem adaptiveList_congr_pred {α : Type*}
    (ok₁ ok₂ : List α → α → Prop) (xs : List α)
    (h : ∀ history choice, ok₁ history choice ↔ ok₂ history choice) :
    AdaptiveList ok₁ xs ↔ AdaptiveList ok₂ xs := by
  induction xs with
  | nil => simp [AdaptiveList]
  | cons a rest ih =>
      simp only [AdaptiveList]
      exact and_congr ih (h rest a)

theorem adaptiveList_function_subtype_card_eq_of_iff {β : Type*} [Fintype β]
    (n : ℕ) (ok₁ ok₂ : List β → β → Prop)
    (h : ∀ f : Fin n → β,
      AdaptiveList ok₁ ((List.ofFn f).reverse) ↔
        AdaptiveList ok₂ ((List.ofFn f).reverse)) :
    letI : DecidablePred (fun f : Fin n → β =>
      AdaptiveList ok₁ ((List.ofFn f).reverse)) := Classical.decPred _
    letI : DecidablePred (fun f : Fin n → β =>
      AdaptiveList ok₂ ((List.ofFn f).reverse)) := Classical.decPred _
    Fintype.card {f : Fin n → β //
      AdaptiveList ok₁ ((List.ofFn f).reverse)} =
    Fintype.card {f : Fin n → β //
      AdaptiveList ok₂ ((List.ofFn f).reverse)} := by
  classical
  letI : DecidablePred (fun f : Fin n → β =>
      AdaptiveList ok₁ ((List.ofFn f).reverse)) := Classical.decPred _
  letI : DecidablePred (fun f : Fin n → β =>
      AdaptiveList ok₂ ((List.ofFn f).reverse)) := Classical.decPred _
  let equiv : {f : Fin n → β // AdaptiveList ok₁ ((List.ofFn f).reverse)} ≃
      {f : Fin n → β // AdaptiveList ok₂ ((List.ofFn f).reverse)} := {
    toFun := fun f => ⟨f.val, (h f.val).mp f.property⟩
    invFun := fun f => ⟨f.val, (h f.val).mpr f.property⟩
    left_inv := by intro f; cases f; rfl
    right_inv := by intro f; cases f; rfl }
  exact Fintype.card_congr equiv

/-- The cardinality of a subtype is independent of the chosen decidability
instance; this explicit form is useful when a predicate is elaborated through
local aliases in different proofs. -/
theorem subtype_card_eq_of_decidable_pred {α : Type*} [Fintype α]
    (P : α → Prop) (d₁ d₂ : DecidablePred P) :
    @Fintype.card {x // P x} (@Subtype.fintype α P d₁ inferInstance) =
      @Fintype.card {x // P x} (@Subtype.fintype α P d₂ inferInstance) := by
  exact @Fintype.card_congr _ _
    (@Subtype.fintype α P d₁ inferInstance)
    (@Subtype.fintype α P d₂ inferInstance)
    (Equiv.refl {x // P x})

theorem adaptiveList_function_subtype_card_eq {β : Type*} [Fintype β]
    (n : ℕ) (ok₁ ok₂ : List β → β → Prop)
    (h : ∀ history choice, ok₁ history choice ↔ ok₂ history choice) :
    letI : DecidablePred (fun f : Fin n → β =>
      AdaptiveList ok₁ ((List.ofFn f).reverse)) := Classical.decPred _
    letI : DecidablePred (fun f : Fin n → β =>
      AdaptiveList ok₂ ((List.ofFn f).reverse)) := Classical.decPred _
    Fintype.card {f : Fin n → β //
      AdaptiveList ok₁ ((List.ofFn f).reverse)} =
    Fintype.card {f : Fin n → β //
      AdaptiveList ok₂ ((List.ofFn f).reverse)} := by
  apply adaptiveList_function_subtype_card_eq_of_iff
  intro f
  exact adaptiveList_congr_pred ok₁ ok₂ ((List.ofFn f).reverse) h

theorem intModEq_mul_assoc (a b c d e m : ℤ) :
    (a + b * c * d ≡ e [ZMOD m]) ↔ (a + b * (c * d) ≡ e [ZMOD m]) := by
  have h : a + b * c * d = a + b * (c * d) := by ring
  rw [h]

theorem adaptiveList_phase_combine {α : Type*} (j : ℕ)
    (okP okQ : List α → α → Prop) (xs : List α)
    (hP : AdaptiveList okP xs) (hQ : AdaptiveList okQ xs) :
    AdaptiveList (fun history choice =>
      if history.length < j then okQ history choice else okP history choice) xs := by
  induction xs with
  | nil => simp [AdaptiveList]
  | cons a rest ih =>
      simp only [AdaptiveList] at hP hQ ⊢
      exact ⟨ih hP.1 hQ.1, by
        by_cases hlen : rest.length < j
        · simpa [hlen] using hQ.2
        · simpa [hlen] using hP.2⟩

theorem adaptiveList_weaken_after {α : Type*} (cutoff : ℕ)
    (ok : List α → α → Prop) (xs : List α) (h : AdaptiveList ok xs) :
    AdaptiveList (fun history choice =>
      if history.length < cutoff then ok history choice else True) xs := by
  induction xs with
  | nil => simp [AdaptiveList]
  | cons a rest ih =>
      simp only [AdaptiveList] at h ⊢
      refine ⟨ih h.1, ?_⟩
      by_cases hlen : rest.length < cutoff
      · simpa [hlen] using h.2
      · simp [hlen]

/-- If a sequential predicate changes phase once, its second phase can be
weakened after a later cutoff without disturbing the first phase. -/
theorem adaptiveList_weaken_second_phase {α : Type*} (firstCut secondCut : ℕ)
    (hcut : firstCut ≤ secondCut) (ok₁ ok₂ : List α → α → Prop)
    (xs : List α)
    (h : AdaptiveList (fun history choice =>
      if history.length < firstCut then ok₁ history choice else ok₂ history choice) xs) :
    AdaptiveList (fun history choice =>
      if history.length < firstCut then ok₁ history choice
      else if history.length < secondCut then ok₂ history choice else True) xs := by
  have hweak := adaptiveList_weaken_after secondCut
    (fun history choice =>
      if history.length < firstCut then ok₁ history choice else ok₂ history choice)
    xs h
  have hpred :
      (fun history choice =>
        if history.length < secondCut then
          if history.length < firstCut then ok₁ history choice else ok₂ history choice
        else True) =
      (fun history choice =>
        if history.length < firstCut then ok₁ history choice
        else if history.length < secondCut then ok₂ history choice else True) := by
    funext history choice
    by_cases hfirst : history.length < firstCut
    · have hsecond : history.length < secondCut := lt_of_lt_of_le hfirst hcut
      simp [hfirst, hsecond]
    · by_cases hsecond : history.length < secondCut
      · simp [hfirst, hsecond]
      · simp [hfirst, hsecond]
  rw [← hpred]
  exact hweak

theorem subtype_card_le_of_common_witness
    {α β ρ : Type*} [Fintype α] [Fintype β]
    (event : α → Prop) [DecidablePred event]
    (admissible : ρ → β → Prop) [DecidableRel (fun r b => admissible r b)]
    (encode : α → β) (hinj : Function.Injective encode)
    (hcommon : ∃ r, ∀ a, event a → admissible r (encode a)) :
    ∃ r, Fintype.card {a // event a} ≤
      Fintype.card {b : β // admissible r b} := by
  classical
  obtain ⟨r, hr⟩ := hcommon
  let f : {a // event a} → {b : β // admissible r b} :=
    fun a => ⟨encode a.1, hr a.1 a.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact hinj (congrArg Subtype.val hab)
  exact ⟨r, Fintype.card_le_of_injective f hf⟩

theorem subtype_card_le_of_nonempty_event_reference
    {α β : Type*} [Fintype α] [Fintype β]
    (event : α → Prop) [DecidablePred event]
    (admissible : α → β → Prop) [DecidableRel (fun r b => admissible r b)]
    (encode : α → β) (hinj : Function.Injective encode)
    (hne : ∃ a, event a)
    (htransfer : ∀ r, event r → ∀ a, event a → admissible r (encode a)) :
    ∃ r, Fintype.card {a // event a} ≤
      Fintype.card {b : β // admissible r b} := by
  apply subtype_card_le_of_common_witness event admissible encode hinj
  obtain ⟨r, hr⟩ := hne
  exact ⟨r, fun a ha => htransfer r hr a ha⟩

def adaptivePrefixRev {α : Type*} {n : ℕ} (f : Fin n → α) (a : Fin n) : List α :=
  List.ofFn (fun i : Fin a => f (i.rev.castLE (Nat.le_of_lt a.isLt)))

/-- The lower-digit contribution encoded by a newest-first history. -/
def adaptiveHistoryWeightedSum {M : ℕ} (p B : ℤ)
    (history : List (Fin 2 → Fin M)) (default : Fin 2 → Fin M) (i : Fin 2) : ℤ :=
  ∑ u : Fin history.length,
    p ^ (u.val + 1) *
      (history.getD (history.length - 1 - u.val) default i).val * B ^ u.val

theorem adaptivePrefixRev_get {α : Type*} {n : ℕ} (f : Fin n → α)
    (a : Fin n) (u : Fin a) :
    (adaptivePrefixRev f a).get ⟨u.rev.val, by
      simp only [adaptivePrefixRev, List.length_ofFn]
      exact u.rev.isLt⟩ = f (u.castLE (Nat.le_of_lt a.isLt)) := by
  unfold adaptivePrefixRev
  rw [List.get_ofFn]
  congr 1
  apply Fin.ext
  simp only [Fin.val_castLE, Fin.val_cast, Fin.val_rev]
  omega

theorem adaptivePrefixRev_getD {α : Type*} {n : ℕ} (f : Fin n → α)
    (a : Fin n) (u : ℕ) (hu : u < a.val) (default : α) :
    (adaptivePrefixRev f a).getD (a.val - 1 - u) default =
      f ((⟨u, hu⟩ : Fin a).castLE (Nat.le_of_lt a.isLt)) := by
  have huv : a.val - 1 - u = (⟨u, hu⟩ : Fin a).rev.val := by
    simp only [Fin.val_rev]
    omega
  have hbound : (⟨u, hu⟩ : Fin a).rev.val < (adaptivePrefixRev f a).length := by
    simpa [adaptivePrefixRev] using (⟨u, hu⟩ : Fin a).rev.isLt
  rw [huv, List.getD_eq_getElem _ _ hbound]
  change (adaptivePrefixRev f a).get ⟨(⟨u, hu⟩ : Fin a).rev.val, hbound⟩ = _
  exact adaptivePrefixRev_get f a ⟨u, hu⟩

/-- Reindex a sum over `Fin a` as a natural range sum, retaining a default
value outside the range so the summand remains a total function. -/
theorem sum_fin_eq_range_with_default {a : ℕ} (F : Fin a → ℤ) :
    (∑ u : Fin a, F u) =
      ∑ u ∈ Finset.range a, if hu : u < a then F ⟨u, hu⟩ else 0 := by
  let g : ℕ → ℤ := fun u => if hu : u < a then F ⟨u, hu⟩ else 0
  calc
    (∑ u : Fin a, F u) = ∑ u : Fin a, g u.val := by
      apply Finset.sum_congr rfl
      intro u hu
      simp [g]
    _ = ∑ u ∈ Finset.range a, g u := Fin.sum_univ_eq_sum_range g a
    _ = ∑ u ∈ Finset.range a, if hu : u < a then F ⟨u, hu⟩ else 0 := by rfl

/-- Expand a source-position sum over a `Fin` prefix into the corresponding
natural range, with values taken from the original sampled function. -/
theorem sampled_prefix_sum_eq_range {n M : ℕ} (f : Fin n → Fin 2 → Fin M)
    (a : Fin n) (i : Fin 2) (default : Fin 2 → Fin M) (p B : ℤ) :
    (∑ u : Fin a,
      p ^ (u.val + 1) * (f (u.castLE (Nat.le_of_lt a.isLt)) i).val * B ^ u.val) =
      ∑ u ∈ Finset.range a.val,
        p ^ (u + 1) *
          ((if hu : u < n then f ⟨u, hu⟩ i else default i).val : ℤ) * B ^ u := by
  let F : Fin a → ℤ := fun u =>
    p ^ (u.val + 1) * (f (u.castLE (Nat.le_of_lt a.isLt)) i).val * B ^ u.val
  rw [show (∑ u : Fin a, F u) = _ from sum_fin_eq_range_with_default F]
  apply Finset.sum_congr rfl
  intro u hu
  have hua : u < a.val := Finset.mem_range.mp hu
  have hun : u < n := lt_of_lt_of_le hua (Nat.le_of_lt a.isLt)
  simp [F, hua, hun]

theorem adaptivePrefixRev_weighted_sum {n M : ℕ} (f : Fin n → Fin 2 → Fin M)
    (a : Fin n) (default : Fin 2 → Fin M) (i : Fin 2) (p B : ℤ) :
    (∑ u : Fin a,
      p ^ (u.val + 1) *
        ((adaptivePrefixRev f a).getD (a.val - 1 - u.val) default i).val * B ^ u.val) =
      ∑ u : Fin a,
        p ^ (u.val + 1) *
          (f (u.castLE (Nat.le_of_lt a.isLt) ) i).val * B ^ u.val := by
  apply Finset.sum_congr rfl
  intro u hu
  rw [adaptivePrefixRev_getD f a u.val u.isLt default]

/-- For a genuine adaptive prefix, the history-weighted sum is exactly the
weighted source-position sum. -/
theorem adaptivePrefixRev_historyWeightedSum {n M : ℕ}
    (f : Fin n → Fin 2 → Fin M) (a : Fin n)
    (default : Fin 2 → Fin M) (i : Fin 2) (p B : ℤ) :
    adaptiveHistoryWeightedSum p B (adaptivePrefixRev f a) default i =
      ∑ u : Fin a,
        p ^ (u.val + 1) * (f (u.castLE (Nat.le_of_lt a.isLt) ) i).val * B ^ u.val := by
  unfold adaptiveHistoryWeightedSum
  rw [show (adaptivePrefixRev f a).length = a.val by simp [adaptivePrefixRev]]
  exact adaptivePrefixRev_weighted_sum f a default i p B

/-- Turn source-indexed fresh-digit congruences into local conditions whose
constant is computed from the reversed adaptive history. -/
theorem adaptivePrefixRev_fresh_ok_of_source
    {n M p : ℕ} (B : ℤ) (f : Fin n → Fin 2 → Fin M)
    (default : Fin 2 → Fin M) (base target : Fin 2 → ℤ)
    (hsource : ∀ a : Fin n, ∀ i : Fin 2,
      base i +
          (∑ u : Fin a,
            (p : ℤ) ^ (u.val + 1) *
              (f (u.castLE (Nat.le_of_lt a.isLt)) i).val * B ^ u.val) +
          (f a i).val * (p : ℤ) ^ (a.val + 1) * B ^ a.val ≡
        target i [ZMOD (p : ℤ) ^ (a.val + 2)]) :
    ∀ a : Fin n, ∀ i : Fin 2,
      (base i + adaptiveHistoryWeightedSum (p : ℤ) B (adaptivePrefixRev f a) default i) +
          (f a i).val * (p : ℤ) ^ (a.val + 1) * B ^ a.val ≡
        target i [ZMOD (p : ℤ) ^ (a.val + 2)] := by
  intro a i
  rw [adaptivePrefixRev_historyWeightedSum]
  exact hsource a i

theorem adaptiveValid_iff_adaptiveList {α : Type*} (ok : List α → α → Prop) :
    ∀ n (v : List.Vector α n), AdaptiveValid ok n v ↔ AdaptiveList ok v.toList := by
  intro n
  induction n with
  | zero =>
      intro v
      simp [AdaptiveValid, AdaptiveList]
  | succ n ih =>
      intro v
      cases v using List.Vector.casesOn with
      | cons a rest =>
          simpa [AdaptiveValid, AdaptiveList] using
            (and_congr (ih rest) (Iff.rfl))

def adaptiveFunctionVectorEquiv (α : Type*) (n : ℕ) :
    (Fin n → α) ≃ List.Vector α n where
  toFun f := List.Vector.ofFn (fun i => f i.rev)
  invFun v := fun i => (Equiv.vectorEquivFin α n v) i.rev
  left_inv f := by
    funext i
    simp [Equiv.vectorEquivFin]
  right_inv v := by
    apply List.Vector.ext
    intro i
    simp [Equiv.vectorEquivFin]

theorem vector_reverse_ofFn_toList {α : Type*} :
    ∀ n (f : Fin n → α),
      (List.Vector.ofFn (fun i => f i.rev)).toList = (List.ofFn f).reverse := by
  intro n
  induction n with
  | zero => intro f; simp
  | succ n ih =>
      intro f
      rw [List.Vector.toList_ofFn, List.ofFn_succ, List.ofFn_succ_last]
      simp only [Fin.rev_zero, Fin.rev_succ]
      have h := ih (fun i => f i.castSucc)
      simp only [List.Vector.toList_ofFn] at h
      rw [h]
      simp

theorem adaptiveValid_reverse_ofFn_iff {α : Type*}
    (ok : List α → α → Prop) (n : ℕ) (f : Fin n → α) :
    AdaptiveValid ok n (List.Vector.ofFn (fun i => f i.rev)) ↔
      AdaptiveList ok ((List.ofFn f).reverse) := by
  rw [adaptiveValid_iff_adaptiveList, vector_reverse_ofFn_toList]

theorem adaptiveFunctionVectorEquiv_valid_iff {α : Type*}
    (ok : List α → α → Prop) (n : ℕ) (f : Fin n → α) :
    AdaptiveValid ok n (adaptiveFunctionVectorEquiv α n f) ↔
      AdaptiveList ok ((List.ofFn f).reverse) := by
  simpa [adaptiveFunctionVectorEquiv] using adaptiveValid_reverse_ofFn_iff ok n f

theorem adaptiveFunctionVector_card {α : Type*} [Fintype α]
    (ok : List α → α → Prop) (n : ℕ) :
    letI : DecidablePred (fun f : Fin n → α =>
      AdaptiveList ok ((List.ofFn f).reverse)) := Classical.decPred _
    letI : Fintype (List.Vector α n) :=
      Fintype.ofEquiv (Fin n → α) (Equiv.vectorEquivFin α n).symm
    letI : DecidablePred (fun v : List.Vector α n => AdaptiveValid ok n v) :=
      Classical.decPred _
    Fintype.card {f : Fin n → α // AdaptiveList ok ((List.ofFn f).reverse)} =
      Fintype.card {v : List.Vector α n // AdaptiveValid ok n v} := by
  classical
  exact Fintype.card_congr (Equiv.subtypeEquiv
    (adaptiveFunctionVectorEquiv α n)
    (fun f => (adaptiveFunctionVectorEquiv_valid_iff ok n f).symm))

theorem adaptiveList_reverse_ofFn_of_positional {α : Type*}
    (ok : List α → α → Prop) :
    ∀ n (f : Fin n → α),
      (∀ a, ok (adaptivePrefixRev f a) (f a)) →
        AdaptiveList ok ((List.ofFn f).reverse) := by
  intro n
  induction n with
  | zero =>
      intro f _
      simp [AdaptiveList]
  | succ n ih =>
      intro f h
      let g : Fin n → α := fun i => f i.castSucc
      have htail : AdaptiveList ok ((List.ofFn g).reverse) := by
        apply ih g
        intro a
        have ha := h a.castSucc
        simpa [g, adaptivePrefixRev] using ha
      have hlast := h (Fin.last n)
      have hrev := vector_reverse_ofFn_toList (f := g)
      simp only [List.Vector.toList_ofFn] at hrev
      have hprefix : adaptivePrefixRev f (Fin.last n) = (List.ofFn g).reverse := by
        calc
          adaptivePrefixRev f (Fin.last n) = List.ofFn (fun i : Fin n => g i.rev) := by
            unfold adaptivePrefixRev
            apply congrArg List.ofFn
            funext i
            apply congrArg f
            apply Fin.ext
            rfl
          _ = (List.ofFn g).reverse := hrev
      rw [List.ofFn_succ_last, List.reverse_append]
      simp only [List.reverse_singleton]
      exact ⟨htail, by simpa [hprefix] using hlast⟩

/-- A valid sequence of length `n+1` is a valid length-`n` tail together
with its admissible first choice. -/
def adaptiveValidConsEquiv {α : Type*} (ok : List α → α → Prop)
    (n : ℕ) :
    {v : List.Vector α (n + 1) // AdaptiveValid ok (n + 1) v} ≃
      Σ t : {v : List.Vector α n // AdaptiveValid ok n v},
        {a : α // ok t.val.toList a} := by
  classical
  refine Equiv.mk (fun v => ⟨⟨v.val.tail, ?_⟩, ⟨v.val.head, ?_⟩⟩)
    (fun s => ⟨List.Vector.cons s.2.val s.1.val, ?_⟩) ?_ ?_
  · exact v.property.1
  · change ok v.val.tail.toList v.val.head
    exact v.property.2
  · simp [AdaptiveValid, s.1.property, s.2.property]
  · intro v
    apply Subtype.ext
    rcases List.Vector.exists_eq_cons v.val with ⟨a, t, hv⟩
    change v.val.head ::ᵥ v.val.tail = v.val
    rw [hv]
    simp
  · intro s
    cases s with
    | mk t a =>
      cases t with
      | mk tail htail =>
        cases a with
        | mk head hhead =>
          rfl

/-- If every prior history has at most one allowed next choice, there is at
most one valid sequence of every fixed length. -/
theorem adaptive_valid_unique {α : Type*} (ok : List α → α → Prop)
    (hchild : ∀ xs a b, ok xs a → ok xs b → a = b) :
    ∀ n (u v : List.Vector α n), AdaptiveValid ok n u →
      AdaptiveValid ok n v → u = v := by
  intro n
  induction n with
  | zero =>
      intro u v hu hv
      exact Subsingleton.elim u v
  | succ n ih =>
      intro u v hu hv
      rcases List.Vector.exists_eq_cons u with ⟨a, us, rfl⟩
      rcases List.Vector.exists_eq_cons v with ⟨b, vs, rfl⟩
      simp only [AdaptiveValid, List.Vector.tail_cons, List.Vector.head_cons] at hu hv
      have ht := ih us vs hu.1 hv.1
      subst vs
      have hh := hchild us.toList a b hu.2 hv.2
      subst b
      rfl

/-- There are exactly `M^(2n)` equally likely sequences of two independent
`Fin M` digits at `n` successive positions. -/
theorem adaptive_pair_space_card (M n : ℕ) :
    letI : Fintype (List.Vector (Fin 2 → Fin M) n) :=
      Fintype.ofEquiv (Fin n → (Fin 2 → Fin M))
        (Equiv.vectorEquivFin (Fin 2 → Fin M) n).symm
    Fintype.card (List.Vector (Fin 2 → Fin M) n) = M ^ (2 * n) := by
  classical
  rw [Fintype.card_congr (Equiv.vectorEquivFin (Fin 2 → Fin M) n)]
  simp [pow_mul]

/-- A history-dependent transition relation with at most `C` choices after
any history has at most `C^n` valid sequences of length `n`. -/
theorem adaptive_valid_card_le_pow {α : Type*} [Fintype α]
    (ok : List α → α → Prop) [∀ h a, Decidable (ok h a)]
    (n C : ℕ) (vectorInst : ∀ m, Fintype (List.Vector α m))
    (hlocal : ∀ history, Fintype.card {a : α // ok history a} ≤ C) :
    letI : Fintype (List.Vector α n) := vectorInst n
    letI : DecidablePred (fun v : List.Vector α n => AdaptiveValid ok n v) :=
      Classical.decPred _
    Fintype.card {v : List.Vector α n // AdaptiveValid ok n v} ≤ C ^ n := by
  classical
  induction n with
  | zero =>
      letI : Fintype (List.Vector α 0) := vectorInst 0
      letI : DecidablePred
          (fun v : List.Vector α 0 => AdaptiveValid ok 0 v) := Classical.decPred _
      have hone : Fintype.card {v : List.Vector α 0 // AdaptiveValid ok 0 v} ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        apply Subtype.ext
        exact Subsingleton.elim _ _
      simpa using hone
  | succ n ih =>
      letI : Fintype (List.Vector α n) := vectorInst n
      letI : Fintype (List.Vector α (n + 1)) := vectorInst (n + 1)
      letI : DecidablePred
          (fun v : List.Vector α n => AdaptiveValid ok n v) := Classical.decPred _
      letI : DecidablePred
          (fun v : List.Vector α (n + 1) => AdaptiveValid ok (n + 1) v) :=
        Classical.decPred _
      rw [Fintype.card_congr (adaptiveValidConsEquiv ok n), Fintype.card_sigma]
      calc
        (∑ t : {v : List.Vector α n // AdaptiveValid ok n v},
            Fintype.card {a : α // ok t.val.toList a}) ≤
            ∑ _t : {v : List.Vector α n // AdaptiveValid ok n v}, C := by
              apply Finset.sum_le_sum
              intro t ht
              exact hlocal t.val.toList
        _ = Fintype.card {v : List.Vector α n // AdaptiveValid ok n v} * C := by simp
        _ ≤ C ^ n * C := Nat.mul_le_mul_right C ih
        _ = C ^ (n + 1) := by rw [pow_succ]

/-- The same adaptive counting argument allows the number of available
next choices to vary with the history length; the total bound is the product
of the per-position fiber bounds. -/
theorem adaptive_valid_card_le_prod {α : Type*} [Fintype α]
    (ok : List α → α → Prop) [∀ h a, Decidable (ok h a)]
    (n : ℕ) (vectorInst : ∀ m, Fintype (List.Vector α m))
    (C : ℕ → ℕ)
    (hlocal : ∀ history, Fintype.card {a : α // ok history a} ≤ C history.length) :
    letI : Fintype (List.Vector α n) := vectorInst n
    letI : DecidablePred (fun v : List.Vector α n => AdaptiveValid ok n v) :=
      Classical.decPred _
    Fintype.card {v : List.Vector α n // AdaptiveValid ok n v} ≤
      ∏ i ∈ Finset.range n, C i := by
  classical
  induction n with
  | zero =>
      letI : Fintype (List.Vector α 0) := vectorInst 0
      letI : DecidablePred
          (fun v : List.Vector α 0 => AdaptiveValid ok 0 v) := Classical.decPred _
      have hone : Fintype.card {v : List.Vector α 0 // AdaptiveValid ok 0 v} ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        apply Subtype.ext
        exact Subsingleton.elim _ _
      simpa using hone
  | succ n ih =>
      letI : Fintype (List.Vector α n) := vectorInst n
      letI : Fintype (List.Vector α (n + 1)) := vectorInst (n + 1)
      letI : DecidablePred
          (fun v : List.Vector α n => AdaptiveValid ok n v) := Classical.decPred _
      letI : DecidablePred
          (fun v : List.Vector α (n + 1) => AdaptiveValid ok (n + 1) v) :=
        Classical.decPred _
      rw [Fintype.card_congr (adaptiveValidConsEquiv ok n), Fintype.card_sigma]
      calc
        (∑ t : {v : List.Vector α n // AdaptiveValid ok n v},
            Fintype.card {a : α // ok t.val.toList a}) ≤
            ∑ _t : {v : List.Vector α n // AdaptiveValid ok n v}, C n := by
              apply Finset.sum_le_sum
              intro t ht
              simpa using hlocal t.val.toList
        _ = Fintype.card {v : List.Vector α n // AdaptiveValid ok n v} * C n := by simp
        _ ≤ (∏ i ∈ Finset.range n, C i) * C n := Nat.mul_le_mul_right _ ih
        _ = ∏ i ∈ Finset.range (n + 1), C i := by rw [Finset.prod_range_succ]

/-- The valid histories form a finite set of cardinality at most one. -/
theorem adaptive_valid_card_le_one {α : Type*} [Fintype α]
    (ok : List α → α → Prop) (n : ℕ)
    (hchild : ∀ xs a b, ok xs a → ok xs b → a = b) :
    letI : Fintype (List.Vector α n) :=
      Fintype.ofEquiv (Fin n → α) (Equiv.vectorEquivFin α n).symm
    letI : DecidablePred (fun v : List.Vector α n => AdaptiveValid ok n v) :=
      Classical.decPred _
    Fintype.card {v : List.Vector α n // AdaptiveValid ok n v} ≤ 1 := by
  classical
  rw [Fintype.card_le_one_iff]
  intro u v
  apply Subtype.ext
  exact adaptive_valid_unique ok hchild n u.val v.val u.property v.property

/-- A dependent extension with at most one admissible next state above each
history cannot increase the number of histories. This finite-sum lemma is the
counting step needed to iterate the local digit-fiber estimates. -/
theorem card_sigma_le_card_base_of_fibers_le_one
    {α : Type*} [Fintype α] (β : α → Type*) [∀ a, Fintype (β a)]
    (hfiber : ∀ a, Fintype.card (β a) ≤ 1) :
    Fintype.card (Σ a, β a) ≤ Fintype.card α := by
  rw [Fintype.card_sigma]
  calc
    (∑ a : α, Fintype.card (β a)) ≤ ∑ _a : α, 1 := by
      apply Finset.sum_le_sum
      intro a ha
      exact hfiber a
    _ = Fintype.card α := by simp

/-- If every extension fiber has cardinality at most `C`, the sigma space of
extensions has cardinality at most `C` times the base-space cardinality. This
is the iteration principle for the `r`-adic two-entry digit losses. -/
theorem card_sigma_le_card_base_mul
    {α : Type*} [Fintype α] (β : α → Type*) [∀ a, Fintype (β a)]
    (C : ℕ) (hfiber : ∀ a, Fintype.card (β a) ≤ C) :
    Fintype.card (Σ a, β a) ≤ Fintype.card α * C := by
  rw [Fintype.card_sigma]
  calc
    (∑ a : α, Fintype.card (β a)) ≤ ∑ _a : α, C := by
      apply Finset.sum_le_sum
      intro a ha
      exact hfiber a
    _ = Fintype.card α * C := by simp

/-- Count a predicate on a finite product by conditioning on the base: if
all fibers over a fixed base have at most `C` elements, the predicate has at
most `C` times the number of bases. The equivalence formulation makes this
usable for splitting one or several coordinates out of a sampled digit array. -/
theorem card_subtype_le_card_base_mul_of_equiv_fibers
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ≃ β × γ) (P : α → Prop) [DecidablePred P] (C : ℕ)
    (hfiber : ∀ b, Fintype.card {c : γ // P (e.symm (b, c))} ≤ C) :
    Fintype.card {a : α // P a} ≤ Fintype.card β * C := by
  classical
  let fiber : β → Type _ := fun b => {c : γ // P (e.symm (b, c))}
  let f : {a : α // P a} → Σ b, fiber b := fun a =>
    ⟨(e a.val).1, ⟨(e a.val).2, by simpa [fiber] using a.property⟩⟩
  have hf : Function.Injective f := by
    intro a a' h
    apply Subtype.ext
    apply e.injective
    have hb := congrArg Sigma.fst h
    have hc := congrArg (fun z : Σ b, fiber b => z.2.val) h
    exact Prod.ext hb hc
  calc
    Fintype.card {a : α // P a} ≤ Fintype.card (Σ b, fiber b) :=
      Fintype.card_le_of_injective f hf
    _ ≤ Fintype.card β * C :=
      card_sigma_le_card_base_mul fiber C (by intro b; exact hfiber b)

/-- Split a two-column digit array into its pair of digits at one position
and all remaining digits. The complement coordinates are represented by a
subtype, so no dummy sample choices are introduced at the removed position. -/
def giraudin_split_rest_at_position (M : ℕ) (a : Fin 1260) :
    (Fin 2 → Fin 1260 → Fin M) ≃
      (Fin 2 → Fin M) × (Fin 2 → {v : Fin 1260 // v ≠ a} → Fin M) where
  toFun rest := (fun i => rest i a, fun i v => rest i v.val)
  invFun split i v := if h : v = a then split.1 i else split.2 i ⟨v, h⟩
  left_inv rest := by
    funext i v
    by_cases h : v = a
    · subst v
      simp
    · simp [h]
  right_inv split := by
    apply Prod.ext
    · funext i
      simp
    · funext i v
      have h : v.val ≠ a := v.property
      simp [h]

/-- At any `B₂`-adic position, a fixed value of the scaled row-three digit
has at most one sample choice. This is the local fiber estimate used at each
step after the lower digits have been conditioned on. -/
theorem sourceThirdDigit_scaled_fiber_card_le_one {p M q e : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 3) (v : ℕ)
    (hM : 0 < M) (hwidth : p * M < q) (target : ZMod q) :
    Fintype.card {m : Fin M //
      (p : ZMod q)^e * (sourceThirdDigit x j v m : ZMod q) = target} ≤ 1 := by
  rw [Fintype.card_le_one_iff]
  intro a b
  apply Subtype.ext
  exact sourceThirdDigit_scaled_modEq_injective x j v hM hwidth a.val b.val
    (a.property.trans b.property.symm)

/-- For the two independent bottom entries, a fixed pair of scaled
`B₂`-adic digit targets has at most one pair of sample choices. This is the
local two-entry `M⁻²` loss in the auxiliary-prime part of the moment bound. -/
theorem sourceThirdDigit_two_scaled_fiber_card_le_one {p M q e : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 2 → Fin 3) (v : ℕ)
    (hM : 0 < M) (hwidth : p * M < q) (target : Fin 2 → ZMod q) :
    Fintype.card {u : Fin 2 → Fin M // ∀ i,
      (p : ZMod q)^e * (sourceThirdDigit x (j i) v (u i) : ZMod q) = target i} ≤ 1 := by
  rw [Fintype.card_le_one_iff]
  intro a b
  apply Subtype.ext
  funext i
  exact sourceThirdDigit_scaled_modEq_injective x (j i) v hM hwidth
    (a.1 i) (b.1 i) ((a.2 i).trans (b.2 i).symm)

/-- Iterating the two-entry auxiliary-prime digit-fiber estimate through
an arbitrary adaptive sequence of lower-digit histories leaves at most one
full length-`n` history for any prescribed history-dependent targets. -/
theorem sourceThirdDigit_adaptive_two_fiber_card_le_one {p M q n e : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (j : Fin 2 → Fin 3)
    (hM : 0 < M) (hwidth : p * M < q)
    (target : List (Fin 2 → Fin M) → Fin 2 → ZMod q) :
    letI : Fintype (List.Vector (Fin 2 → Fin M) n) :=
      Fintype.ofEquiv (Fin n → (Fin 2 → Fin M))
        (Equiv.vectorEquivFin (Fin 2 → Fin M) n).symm
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop :=
      fun history choice => ∀ i,
        (p : ZMod q)^e *
          (sourceThirdDigit x (j i) history.length (choice i) : ZMod q) =
            target history i
    letI : DecidablePred (fun choices : List.Vector (Fin 2 → Fin M) n =>
      AdaptiveValid ok n choices) := Classical.decPred _
    Fintype.card {choices : List.Vector (Fin 2 → Fin M) n //
      AdaptiveValid ok n choices} ≤ 1 := by
  apply adaptive_valid_card_le_one
  intro history a b ha hb
  funext i
  exact sourceThirdDigit_scaled_modEq_injective x (j i) history.length hM hwidth
    (a i) (b i) ((ha i).trans (hb i).symm)

/-- Independent digit coordinates satisfying separate nonconstant affine
congruences have exactly the product number of solutions. This packages
one-digit uniformity into the finite-product independence used by the source's
sequential conditioning argument. -/
theorem independent_affine_digit_constraints_card
    {α : Type*} [Fintype α] [DecidableEq α]
    (p M : ℕ) [Fact p.Prime] (h : p ∣ M)
    (a b y : α → ZMod p) (ha : ∀ i, a i ≠ 0) :
    Fintype.card {u : α → Fin M // ∀ i,
      a i * (u i).val + b i = y i} = (M / p) ^ Fintype.card α := by
  classical
  let e : {u : α → Fin M // ∀ i, a i * (u i).val + b i = y i} ≃
      (∀ i, {m : Fin M // a i * m.val + b i = y i}) := {
    toFun := fun u i => ⟨u.1 i, u.2 i⟩
    invFun := fun v => ⟨fun i => (v i).1, fun i => (v i).2⟩
    left_inv := by
      intro u
      apply Subtype.ext
      funext i
      rfl
    right_inv := by
      intro v
      funext i
      apply Subtype.ext
      rfl }
  calc
    Fintype.card {u : α → Fin M // ∀ i, a i * (u i).val + b i = y i} =
        Fintype.card (∀ i, {m : Fin M // a i * m.val + b i = y i}) :=
      Fintype.card_congr e
    _ = ∏ i : α, Fintype.card {m : Fin M // a i * m.val + b i = y i} :=
      Fintype.card_pi
    _ = ∏ _i : α, M / p := by
      apply Finset.prod_congr rfl
      intro i hi
      exact affine_mod_fiber_card p M h (a i) (b i) (y i) (ha i)
    _ = (M / p) ^ Fintype.card α := by simp

/-- The actual pair of sampled source expansions has at most `(M/p)^2`
choices for two specified fresh digits when all other digits are fixed. The
proof compares quotient targets using the common lower history, then counts
the resulting independent affine residue constraints. -/
theorem sourceThirdDigit_two_sample_r_full_event_fresh_fiber_card_le
    {p M k K : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (base : Fin 2 → Fin k → Fin M) (a : ℕ) (hak : a < k)
    (hscale : a + 2 ≤ K) (hM : 0 < M) (hdiv : p ∣ M)
    (B₂ : ℕ) (hB₂ : ¬ p ∣ B₂) (target : Fin 2 → ℤ) :
    Fintype.card {u : Fin 2 → Fin M // ∀ i,
      (∑ v ∈ Finset.range k,
        sourceThirdDigit x (labels i) v
          (if hv : v < k then
            (if (⟨v, hv⟩ : Fin k).val = a then u i else base i ⟨v, hv⟩)
           else ⟨0, hM⟩) * ((p : ℤ) * (B₂ : ℤ))^v) ≡
        target i [ZMOD (p : ℤ)^K]} ≤ (M / p)^2 := by
  classical
  let update (u : Fin 2 → Fin M) (i : Fin 2) (v : Fin k) : Fin M :=
    if v.val = a then u i else base i v
  let event (u : Fin 2 → Fin M) : Prop := ∀ i,
    (∑ v ∈ Finset.range k,
      sourceThirdDigit x (labels i) v
        (if hv : v < k then update u i ⟨v, hv⟩ else ⟨0, hM⟩) *
        ((p : ℤ) * (B₂ : ℤ))^v) ≡ target i [ZMOD (p : ℤ)^K]
  let choice (u : Fin 2 → Fin M) (i : Fin 2) (v : ℕ) : Fin M :=
    if hv : v < k then update u i ⟨v, hv⟩ else ⟨0, hM⟩
  by_cases hnonempty : ∃ u : Fin 2 → Fin M, event u
  · obtain ⟨u₀, hu₀⟩ := hnonempty
    let affine (u : Fin 2 → Fin M) : Prop := ∀ i,
      (B₂ : ZMod p)^a * (u i).val =
        (B₂ : ZMod p)^a * (u₀ i).val
    have hpow : ∀ _i : Fin 2, (B₂ : ZMod p)^a ≠ 0 := by
      intro _
      exact nat_power_zmod_ne_zero p B₂ a hB₂
    have himp : ∀ u, event u → affine u := by
      intro u hu i
      have hlow₀ := sourceThirdDigit_lower_prefix_update_eq (p := p) hM a hak base u i (B₂ : ℤ)
      have hlow₁ := sourceThirdDigit_lower_prefix_update_eq (p := p) hM a hak base u₀ i (B₂ : ℤ)
      have hl0 : (∑ v ∈ Finset.range a,
          (p : ℤ)^(v+1) * (choice u i v).val * (B₂ : ℤ)^v) =
        ∑ v ∈ Finset.range a,
          (p : ℤ)^(v+1) * (if hv : v < k then base i ⟨v, hv⟩ else ⟨0, hM⟩).val * (B₂ : ℤ)^v := by
        simpa [choice] using hlow₀
      have hl1 : (∑ v ∈ Finset.range a,
          (p : ℤ)^(v+1) * (choice u₀ i v).val * (B₂ : ℤ)^v) =
        ∑ v ∈ Finset.range a,
          (p : ℤ)^(v+1) * (if hv : v < k then base i ⟨v, hv⟩ else ⟨0, hM⟩).val * (B₂ : ℤ)^v := by
        simpa [choice] using hlow₁
      have hlow : (∑ v ∈ Finset.range a,
          (p : ℤ)^(v+1) * (choice u i v).val * (B₂ : ℤ)^v) =
        ∑ v ∈ Finset.range a,
          (p : ℤ)^(v+1) * (choice u₀ i v).val * (B₂ : ℤ)^v := hl0.trans hl1.symm
      have hloc₀ := Int.ModEq.of_dvd
        (pow_dvd_pow (p : ℤ) (by omega : a + 2 ≤ K)) (hu i)
      have hloc₁ := Int.ModEq.of_dvd
        (pow_dvd_pow (p : ℤ) (by omega : a + 2 ≤ K)) (hu₀ i)
      have hsame := sourceThirdDigit_fresh_residue_equal_of_common_history
        x (labels i) a hak (B₂ : ℤ) (target i)
        (choice u i) (choice u₀ i) hloc₀ hloc₁ hlow
      simpa [affine, choice, update, hak] using hsame
    letI : DecidablePred event := Classical.decPred _
    letI : DecidablePred affine := Classical.decPred _
    have hcard := subtype_card_le_of_imp event affine himp
    have hcount : Fintype.card {u : Fin 2 → Fin M // affine u} = (M / p)^2 := by
      simpa [affine, mul_comm] using
        independent_affine_digit_constraints_card p M hdiv
          (fun _ => (B₂ : ZMod p)^a) (fun _ => 0)
          (fun i => (B₂ : ZMod p)^a * (u₀ i).val) hpow
    simpa [event, update, Fin.val_mk] using hcard.trans_eq hcount
  · have hempty : IsEmpty {u : Fin 2 → Fin M // ∀ i,
        (∑ v ∈ Finset.range k,
          sourceThirdDigit x (labels i) v
            (if hv : v < k then
              (if (⟨v, hv⟩ : Fin k).val = a then u i else base i ⟨v, hv⟩)
             else ⟨0, hM⟩) * ((p : ℤ) * (B₂ : ℤ))^v) ≡
          target i [ZMOD (p : ℤ)^K]} :=
      ⟨fun z => hnonempty ⟨z.val, by simpa [event, update, Fin.val_mk] using z.property⟩⟩
    have hzero := Fintype.card_eq_zero_iff.mpr hempty
    rw [hzero]
    exact Nat.zero_le _

/-- At one step in the `r`-adic conditioning argument, the two bottom
entries use independent fresh digits. For any fixed offsets determined by the
previous history, the two simultaneous affine constraints have exactly
`(M/r)^2` solutions. -/
theorem two_power_digit_constraints_card (p M B e : ℕ) [Fact p.Prime]
    (hdiv : p ∣ M) (hB : ¬ p ∣ B) (b y : Fin 2 → ZMod p) :
    Fintype.card {u : Fin 2 → Fin M // ∀ i,
      (B : ZMod p)^e * (u i).val + b i = y i} = (M / p)^2 := by
  simpa using independent_affine_digit_constraints_card p M hdiv
    (fun _ => (B : ZMod p)^e) b y
    (fun _ => nat_power_zmod_ne_zero p B e hB)

/-- Exact one-step fiber count for the integer congruence appearing in the
source: after the old digits fix the residue modulo `p^a`, the fresh digit has
exactly `M/p` choices satisfying the next congruence. -/
theorem giraudin_fresh_digit_fiber_card (p M B a : ℕ) [Fact p.Prime]
    (hdiv : p ∣ M) (hB : ¬ p ∣ B)
    (c y d : ℤ) (hy : y - c = (p : ℤ) ^ a * d) :
    Fintype.card {m : Fin M //
      c + (m.val : ℤ) * ((p : ℤ) ^ a * (B : ℤ) ^ (a - 1)) ≡ y
        [ZMOD (p : ℤ) ^ (a + 1)]} = M / p := by
  have hp : (p : ℤ) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hpred : ∀ m : Fin M,
      (c + (m.val : ℤ) * ((p : ℤ) ^ a * (B : ℤ) ^ (a - 1)) ≡ y
        [ZMOD (p : ℤ) ^ (a + 1)]) ↔
      (B : ZMod p) ^ (a - 1) * (m.val : ZMod p) + 0 = (d : ZMod p) := by
    intro m
    rw [giraudin_fresh_digit_modEq_iff a hp hy]
    constructor
    · intro hm
      have heq : (((m.val : ℤ) * (B : ℤ) ^ (a - 1) : ℤ) : ZMod p) =
          (d : ZMod p) := (ZMod.intCast_eq_intCast_iff _ _ p).2 hm
      simpa [mul_comm] using heq
    · intro hm
      have heq : (((m.val : ℤ) * (B : ℤ) ^ (a - 1) : ℤ) : ZMod p) =
          (d : ZMod p) := by simpa [mul_comm] using hm
      exact (ZMod.intCast_eq_intCast_iff _ _ p).1 heq
  calc
    Fintype.card {m : Fin M //
        c + (m.val : ℤ) * ((p : ℤ) ^ a * (B : ℤ) ^ (a - 1)) ≡ y
          [ZMOD (p : ℤ) ^ (a + 1)]} =
        Fintype.card {m : Fin M //
          (B : ZMod p) ^ (a - 1) * (m.val : ZMod p) + 0 = (d : ZMod p)} :=
      Fintype.card_congr ((Equiv.refl (Fin M)).subtypeEquiv hpred)
    _ = M / p := affine_mod_fiber_card p M hdiv
      ((B : ZMod p) ^ (a - 1)) 0 (d : ZMod p)
      (nat_power_zmod_ne_zero p B (a - 1) hB)

/-- Two independent fresh digits satisfy two source-format next-power
congruences in exactly `(M/p)^2` ways when the lower-history offsets agree
with the target modulo `p^a`. -/
theorem giraudin_two_fresh_digit_fiber_card (p M B a : ℕ) [Fact p.Prime]
    (hdiv : p ∣ M) (hB : ¬ p ∣ B)
    (c y d : Fin 2 → ℤ)
    (hy : ∀ i, y i - c i = (p : ℤ) ^ a * d i) :
    Fintype.card {u : Fin 2 → Fin M // ∀ i,
      c i + (u i).val * ((p : ℤ) ^ a * (B : ℤ) ^ (a - 1)) ≡ y i
        [ZMOD (p : ℤ) ^ (a + 1)]} = (M / p)^2 := by
  have hp : (p : ℤ) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hcoord : ∀ i (m : Fin M),
      (c i + (m.val : ℤ) * ((p : ℤ) ^ a * (B : ℤ) ^ (a - 1)) ≡ y i
        [ZMOD (p : ℤ) ^ (a + 1)]) ↔
      (B : ZMod p) ^ (a - 1) * (m.val : ZMod p) + 0 = (d i : ZMod p) := by
    intro i m
    rw [giraudin_fresh_digit_modEq_iff a hp (hy i)]
    constructor
    · intro hm
      have heq : (((m.val : ℤ) * (B : ℤ) ^ (a - 1) : ℤ) : ZMod p) =
          (d i : ZMod p) := (ZMod.intCast_eq_intCast_iff _ _ p).2 hm
      simpa [mul_comm] using heq
    · intro hm
      have heq : (((m.val : ℤ) * (B : ℤ) ^ (a - 1) : ℤ) : ZMod p) =
          (d i : ZMod p) := by simpa [mul_comm] using hm
      exact (ZMod.intCast_eq_intCast_iff _ _ p).1 heq
  have hpred : ∀ u : Fin 2 → Fin M,
      (∀ i, c i + (u i).val * ((p : ℤ) ^ a * (B : ℤ) ^ (a - 1)) ≡ y i
        [ZMOD (p : ℤ) ^ (a + 1)]) ↔
      ∀ i, (B : ZMod p) ^ (a - 1) * (u i).val + 0 = (d i : ZMod p) := by
    intro u
    constructor
    · intro hu i
      exact (hcoord i (u i)).mp (hu i)
    · intro hu i
      exact (hcoord i (u i)).mpr (hu i)
  calc
    Fintype.card {u : Fin 2 → Fin M // ∀ i,
        c i + (u i).val * ((p : ℤ) ^ a * (B : ℤ) ^ (a - 1)) ≡ y i
          [ZMOD (p : ℤ) ^ (a + 1)]} =
        Fintype.card {u : Fin 2 → Fin M // ∀ i,
          (B : ZMod p) ^ (a - 1) * (u i).val + 0 = (d i : ZMod p)} :=
      Fintype.card_congr ((Equiv.refl (Fin 2 → Fin M)).subtypeEquiv hpred)
    _ = (M / p)^2 := by
      simpa using independent_affine_digit_constraints_card p M hdiv
        (fun _ : Fin 2 => (B : ZMod p) ^ (a - 1)) (fun _ => 0)
        (fun i => (d i : ZMod p))
        (fun _ => nat_power_zmod_ne_zero p B (a - 1) hB)

/-- Without assuming the quotient targets in advance, a two-digit
next-power fiber is either empty or has the exact `(M/p)^2` size. -/
theorem giraudin_two_fresh_digit_fiber_card_le (p M B a : ℕ) [Fact p.Prime]
    (hdiv : p ∣ M) (hB : ¬ p ∣ B) (c y : Fin 2 → ℤ) :
    Fintype.card {u : Fin 2 → Fin M // ∀ i,
      c i + (u i).val * ((p : ℤ) ^ a * (B : ℤ) ^ (a - 1)) ≡ y i
        [ZMOD (p : ℤ) ^ (a + 1)]} ≤ (M / p)^2 := by
  classical
  by_cases hquot : ∀ i, ∃ d : ℤ, y i - c i = (p : ℤ)^a * d
  · choose d hd using hquot
    rw [giraudin_two_fresh_digit_fiber_card p M B a hdiv hB c y d hd]
  · have hempty : IsEmpty {u : Fin 2 → Fin M // ∀ i,
        c i + (u i).val * ((p : ℤ) ^ a * (B : ℤ) ^ (a - 1)) ≡ y i
          [ZMOD (p : ℤ) ^ (a + 1)]} := by
      refine ⟨?_⟩
      intro u
      apply hquot
      intro i
      have hpowdiv : (p : ℤ)^a ∣ (p : ℤ)^(a + 1) := by
        exact ⟨(p : ℤ), by rw [pow_succ]⟩
      have hsmall := Int.ModEq.of_dvd hpowdiv (u.property i)
      have hterm : (p : ℤ)^a ∣
          (u.val i).val * ((p : ℤ)^a * (B : ℤ)^(a - 1)) := by
        exact ⟨(u.val i).val * (B : ℤ)^(a - 1), by ring⟩
      have hdiv : (p : ℤ)^a ∣ y i - c i := by
        have h := dvd_add hsmall.dvd hterm
        convert h using 1
        · rfl
        · ring
      rcases hdiv with ⟨d, hd⟩
      exact ⟨d, hd⟩
    have hzero : Fintype.card {u : Fin 2 → Fin M // ∀ i,
        c i + (u i).val * ((p : ℤ) ^ a * (B : ℤ) ^ (a - 1)) ≡ y i
          [ZMOD (p : ℤ) ^ (a + 1)]} = 0 := Fintype.card_eq_zero_iff.mpr hempty
    rw [hzero]
    exact Nat.zero_le _

/-- Adaptive two-entry congruences modulo successive powers of a prime
have the expected product count when their offsets depend on all lower-digit
choices: each new pair contributes exactly `(M/p)^2` possibilities. -/
theorem giraudin_adaptive_two_fresh_digit_fiber_card_le
    (p M B a n : ℕ) [Fact p.Prime] (hdiv : p ∣ M) (hB : ¬ p ∣ B)
    (c y d : List (Fin 2 → Fin M) → Fin 2 → ℤ)
    (hy : ∀ history i, y history i - c history i = (p : ℤ) ^ a * d history i) :
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      ∀ i, c history i + (choice i).val *
        ((p : ℤ) ^ a * (B : ℤ) ^ (a - 1)) ≡ y history i
          [ZMOD (p : ℤ) ^ (a + 1)]
    letI : Fintype (List.Vector (Fin 2 → Fin M) n) :=
      Fintype.ofEquiv (Fin n → (Fin 2 → Fin M))
        (Equiv.vectorEquivFin (Fin 2 → Fin M) n).symm
    letI : DecidablePred (fun v : List.Vector (Fin 2 → Fin M) n =>
      AdaptiveValid ok n v) := Classical.decPred _
    Fintype.card {choices : List.Vector (Fin 2 → Fin M) n //
      AdaptiveValid ok n choices} ≤ (M / p) ^ (2 * n) := by
  classical
  let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    ∀ i, c history i + (choice i).val *
      ((p : ℤ) ^ a * (B : ℤ) ^ (a - 1)) ≡ y history i
        [ZMOD (p : ℤ) ^ (a + 1)]
  let vectorInst : ∀ m, Fintype (List.Vector (Fin 2 → Fin M) m) := fun m =>
    Fintype.ofEquiv (Fin m → (Fin 2 → Fin M))
      (Equiv.vectorEquivFin (Fin 2 → Fin M) m).symm
  have hlocal : ∀ history, Fintype.card {choice : Fin 2 → Fin M // ok history choice} ≤
      (M / p) ^ 2 := by
    intro history
    rw [giraudin_two_fresh_digit_fiber_card p M B a hdiv hB
      (c history) (y history) (d history) (hy history)]
  have hcount := adaptive_valid_card_le_pow ok n ((M / p) ^ 2) vectorInst hlocal
  simpa [ok, pow_mul] using hcount

/-- A mixed adaptive digit estimate: the first `j` positions have a
unique choice modulo the auxiliary prime, the next `ell` positions obey the
fresh-power congruences modulo `p`, and later positions are unrestricted.
This packages the two distinct local losses in the prime-stage count. -/
theorem sourceThirdDigit_mixed_adaptive_fiber_card_le
    (p q M B n j ell : ℕ) [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hM : 0 < M) (hwidth : p * M < q) (hdiv : p ∣ M) (hB : ¬ p ∣ B)
    (qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q)
    (c y : List (Fin 2 → Fin M) → Fin 2 → ℤ) :
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
            qTarget history i
      else if history.length < j + ell then
        ∀ i, c history i + (choice i).val *
          ((p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length) ≡
          y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True
    let C : ℕ → ℕ := fun t =>
      if t < j then 1 else if t < j + ell then (M / p) ^ 2 else M ^ 2
    letI : Fintype (List.Vector (Fin 2 → Fin M) n) :=
      Fintype.ofEquiv (Fin n → (Fin 2 → Fin M))
        (Equiv.vectorEquivFin (Fin 2 → Fin M) n).symm
    letI : DecidablePred (fun v : List.Vector (Fin 2 → Fin M) n =>
      AdaptiveValid ok n v) := Classical.decPred _
    Fintype.card {choices : List.Vector (Fin 2 → Fin M) n //
      AdaptiveValid ok n choices} ≤ ∏ t ∈ Finset.range n, C t := by
  classical
  let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
          qTarget history i
    else if history.length < j + ell then
      ∀ i, c history i + (choice i).val *
        ((p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length) ≡
        y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
    else True
  let C : ℕ → ℕ := fun t =>
    if t < j then 1 else if t < j + ell then (M / p) ^ 2 else M ^ 2
  let vectorInst : ∀ m, Fintype (List.Vector (Fin 2 → Fin M) m) := fun m =>
    Fintype.ofEquiv (Fin m → (Fin 2 → Fin M))
      (Equiv.vectorEquivFin (Fin 2 → Fin M) m).symm
  have hlocal : ∀ history,
      Fintype.card {choice : Fin 2 → Fin M // ok history choice} ≤ C history.length := by
    intro history
    by_cases hq : history.length < j
    · have hcard := sourceThirdDigit_two_scaled_fiber_card_le_one
        (p := p) (M := M) (q := q) (e := history.length + 1)
        x labels history.length hM hwidth (qTarget history)
      simpa [ok, C, hq] using hcard
    · by_cases hr : history.length < j + ell
      · have hcard := giraudin_two_fresh_digit_fiber_card_le p M B
          (history.length + 1) hdiv hB (c history) (y history)
        have hexp : history.length + 1 - 1 = history.length := by omega
        simpa [ok, C, hq, hr, hexp] using hcard
      · simp [ok, C, hq, hr]
  have hcount := adaptive_valid_card_le_prod ok n vectorInst C hlocal
  simpa [ok] using hcount

/-- For a prefix of length `j`, a fresh-prime phase of length `ell`, and
an unrestricted tail, the mixed adaptive fiber bound has the expected closed
form. -/
theorem sourceThirdDigit_mixed_adaptive_fiber_card_le_explicit
    (p q M B n j ell : ℕ) [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hM : 0 < M) (hwidth : p * M < q) (hdiv : p ∣ M) (hB : ¬ p ∣ B)
    (hphase : j + ell ≤ n)
    (qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q)
    (c y : List (Fin 2 → Fin M) → Fin 2 → ℤ) :
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
            qTarget history i
      else if history.length < j + ell then
        ∀ i, c history i + (choice i).val *
          ((p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length) ≡
          y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True
    letI : Fintype (List.Vector (Fin 2 → Fin M) n) :=
      Fintype.ofEquiv (Fin n → (Fin 2 → Fin M))
        (Equiv.vectorEquivFin (Fin 2 → Fin M) n).symm
    letI : DecidablePred (fun v : List.Vector (Fin 2 → Fin M) n =>
      AdaptiveValid ok n v) := Classical.decPred _
    Fintype.card {choices : List.Vector (Fin 2 → Fin M) n //
      AdaptiveValid ok n choices} ≤
        (M / p) ^ (2 * ell) * M ^ (2 * (n - (j + ell))) := by
  classical
  let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
          qTarget history i
    else if history.length < j + ell then
      ∀ i, c history i + (choice i).val *
        ((p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length) ≡
        y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
    else True
  let C : ℕ → ℕ := fun t =>
    if t < j then 1 else if t < j + ell then (M / p) ^ 2 else M ^ 2
  let vectorInst : ∀ m, Fintype (List.Vector (Fin 2 → Fin M) m) := fun m =>
    Fintype.ofEquiv (Fin m → (Fin 2 → Fin M))
      (Equiv.vectorEquivFin (Fin 2 → Fin M) m).symm
  have hcount := sourceThirdDigit_mixed_adaptive_fiber_card_le
    p q M B n j ell x labels hM hwidth hdiv hB qTarget c y
  have hprod : (∏ t ∈ Finset.range n, C t) =
      (M / p) ^ (2 * ell) * M ^ (2 * (n - (j + ell))) := by
    rw [← Nat.add_sub_of_le hphase, Finset.prod_range_add]
    have hprefix : (∏ t ∈ Finset.range (j + ell), C t) = (M / p) ^ (2 * ell) := by
      rw [Finset.prod_range_add]
      have hfirst : (∏ t ∈ Finset.range j, C t) = 1 := by
        apply Finset.prod_eq_one
        intro t ht
        simp [C, Finset.mem_range.mp ht]
      have hmiddle : (∏ t ∈ Finset.range ell, C (j + t)) = (M / p) ^ (2 * ell) := by
        calc
          (∏ t ∈ Finset.range ell, C (j + t)) =
              ∏ _t ∈ Finset.range ell, (M / p) ^ 2 := by
            apply Finset.prod_congr rfl
            intro t ht
            simp [C, Finset.mem_range.mp ht]
          _ = (M / p) ^ (2 * ell) := by
            simp [Finset.prod_const, Finset.card_range, ← pow_mul]
      rw [hfirst, hmiddle, one_mul]
    have htail : (∏ t ∈ Finset.range (n - (j + ell)), C (j + ell + t)) =
        M ^ (2 * (n - (j + ell))) := by
      calc
        (∏ t ∈ Finset.range (n - (j + ell)), C (j + ell + t)) =
            ∏ _t ∈ Finset.range (n - (j + ell)), M ^ 2 := by
          apply Finset.prod_congr rfl
          intro t ht
          have ht' := Finset.mem_range.mp ht
          simp [C]
          omega
        _ = M ^ (2 * (n - (j + ell))) := by
          simp [Finset.prod_const, Finset.card_range, ← pow_mul]
    rw [hprefix, htail]
    simp
  simpa [ok, C, hprod] using hcount

/-- Probability form of the mixed phase count in the uniform two-column digit
space: the auxiliary-prime phase costs `M⁻²` per position, and the fresh
source-prime phase costs `p⁻²` per position. -/
theorem sourceThirdDigit_mixed_adaptive_probability_le
    (p q M B n j ell : ℕ) [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hM : 0 < M) (hwidth : p * M < q) (hdiv : p ∣ M) (hB : ¬ p ∣ B)
    (hphase : j + ell ≤ n)
    (qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q)
    (c y : List (Fin 2 → Fin M) → Fin 2 → ℤ) :
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
            qTarget history i
      else if history.length < j + ell then
        ∀ i, c history i + (choice i).val *
          ((p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length) ≡
          y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True
    letI : Fintype (List.Vector (Fin 2 → Fin M) n) :=
      Fintype.ofEquiv (Fin n → (Fin 2 → Fin M))
        (Equiv.vectorEquivFin (Fin 2 → Fin M) n).symm
    letI : DecidablePred (fun v : List.Vector (Fin 2 → Fin M) n =>
      AdaptiveValid ok n v) := Classical.decPred _
    (Fintype.card {choices : List.Vector (Fin 2 → Fin M) n //
      AdaptiveValid ok n choices} : ℚ) / (M : ℚ) ^ (2 * n) ≤
        (1 / (M : ℚ)) ^ (2 * j) * (1 / (p : ℚ)) ^ (2 * ell) := by
  classical
  let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
          qTarget history i
    else if history.length < j + ell then
      ∀ i, c history i + (choice i).val *
        ((p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length) ≡
        y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
    else True
  letI : Fintype (List.Vector (Fin 2 → Fin M) n) :=
    Fintype.ofEquiv (Fin n → (Fin 2 → Fin M))
      (Equiv.vectorEquivFin (Fin 2 → Fin M) n).symm
  letI : DecidablePred (fun v : List.Vector (Fin 2 → Fin M) n =>
    AdaptiveValid ok n v) := Classical.decPred _
  have hcount := sourceThirdDigit_mixed_adaptive_fiber_card_le_explicit
    p q M B n j ell x labels hM hwidth hdiv hB hphase qTarget c y
  have hnum : (Fintype.card {choices : List.Vector (Fin 2 → Fin M) n //
      AdaptiveValid ok n choices} : ℚ) ≤
      ((M / p : ℕ) : ℚ) ^ (2 * ell) * (M : ℚ) ^ (2 * (n - (j + ell))) := by
    norm_cast
  have hdenpos : (0 : ℚ) < (M : ℚ) ^ (2 * n) := by positivity
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hMQ : (M : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  have hdivcast : ((M / p : ℕ) : ℚ) = (M : ℚ) / p :=
    Nat.cast_div hdiv hpQ
  have hphase' : n = j + ell + (n - (j + ell)) := by omega
  have hexact : ((M / p : ℕ) : ℚ) ^ (2 * ell) * (M : ℚ) ^
      (2 * (n - (j + ell))) =
      ((1 / (M : ℚ)) ^ (2 * j) * (1 / (p : ℚ)) ^ (2 * ell)) *
        (M : ℚ) ^ (2 * n) := by
    rw [hdivcast, hphase']
    have hsub : j + ell + (n - (j + ell)) - (j + ell) = n - (j + ell) := by omega
    rw [hsub]
    have hexp : 2 * (j + ell + (n - (j + ell))) =
        2 * j + 2 * ell + 2 * (n - (j + ell)) := by omega
    rw [hexp, div_pow, one_div_pow, one_div_pow, pow_add, pow_add]
    field_simp
  rw [show (Fintype.card {choices : List.Vector (Fin 2 → Fin M) n //
      AdaptiveValid ok n choices} : ℚ) / (M : ℚ) ^ (2 * n) ≤ _ ↔
      (Fintype.card {choices : List.Vector (Fin 2 → Fin M) n //
        AdaptiveValid ok n choices} : ℚ) ≤
        ((1 / (M : ℚ)) ^ (2 * j) * (1 / (p : ℚ)) ^ (2 * ell)) *
          (M : ℚ) ^ (2 * n) by
        rw [div_le_iff₀ hdenpos]]
  exact hnum.trans_eq hexact

/-- The adaptive digit estimate in the indexing used by the divisor-moment
argument. If the auxiliary-prime phase fixes `j` positions and the source-prime
condition runs through exponent `j'`, then the latter imposes exactly
`max (j' - (j + 1)) 0` fresh positions, matching the joint-tail exponent in
Lemma 3.3. This is the probabilistic bound for the staged digit predicates;
the separate Smith-minor-to-predicate implication is still required to apply
it to the actual matrix event. -/
theorem giraudin_adaptive_joint_tail_probability_le
    (p q M B n j j' : ℕ) [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hM : 0 < M) (hwidth : p * M < q) (hdiv : p ∣ M) (hB : ¬ p ∣ B)
    (hj : j ≤ n) (hj' : j' ≤ n + 1)
    (qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q)
    (c y : List (Fin 2 → Fin M) → Fin 2 → ℤ) :
    let ell := max (j' - (j + 1)) 0
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
            qTarget history i
      else if history.length < j + ell then
        ∀ i, c history i + (choice i).val *
          ((p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length) ≡
          y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True
    letI : Fintype (List.Vector (Fin 2 → Fin M) n) :=
      Fintype.ofEquiv (Fin n → (Fin 2 → Fin M))
        (Equiv.vectorEquivFin (Fin 2 → Fin M) n).symm
    letI : DecidablePred (fun v : List.Vector (Fin 2 → Fin M) n =>
      AdaptiveValid ok n v) := Classical.decPred _
    (Fintype.card {choices : List.Vector (Fin 2 → Fin M) n //
      AdaptiveValid ok n choices} : ℚ) / (M : ℚ) ^ (2 * n) ≤
        (1 / (M : ℚ)) ^ (2 * j) *
          (1 / (p : ℚ)) ^ (2 * max (j' - (j + 1)) 0) := by
  classical
  let ell := max (j' - (j + 1)) 0
  have hphase : j + ell ≤ n := by
    dsimp [ell]
    omega
  simpa [ell] using sourceThirdDigit_mixed_adaptive_probability_le
    p q M B n j ell x labels hM hwidth hdiv hB hphase qTarget c y

/-- The joint-tail probability estimate in function indexing, transported
from the vector subtype by the checked adaptive function/vector equivalence. -/
theorem giraudin_adaptive_joint_tail_function_probability_le
    (p q M B n j j' : ℕ) [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hM : 0 < M) (hwidth : p * M < q) (hdiv : p ∣ M) (hB : ¬ p ∣ B)
    (hj : j ≤ n) (hj' : j' ≤ n + 1)
    (qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q)
    (c y : List (Fin 2 → Fin M) → Fin 2 → ℤ) :
    let ell := max (j' - (j + 1)) 0
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
            qTarget history i
      else if history.length < j + ell then
        ∀ i, c history i + (choice i).val *
          ((p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length) ≡
          y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True
    letI : DecidablePred (fun f : Fin n → (Fin 2 → Fin M) =>
      AdaptiveList ok ((List.ofFn f).reverse)) := Classical.decPred _
    (Fintype.card {f : Fin n → (Fin 2 → Fin M) //
      AdaptiveList ok ((List.ofFn f).reverse)} : ℚ) / (M : ℚ) ^ (2 * n) ≤
        (1 / (M : ℚ)) ^ (2 * j) *
          (1 / (p : ℚ)) ^ (2 * max (j' - (j + 1)) 0) := by
  classical
  let ell := max (j' - (j + 1)) 0
  let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
          qTarget history i
    else if history.length < j + ell then
      ∀ i, c history i + (choice i).val *
        ((p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length) ≡
        y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
    else True
  letI : DecidablePred (fun f : Fin n → (Fin 2 → Fin M) =>
    AdaptiveList ok ((List.ofFn f).reverse)) := Classical.decPred _
  letI : Fintype (List.Vector (Fin 2 → Fin M) n) :=
    Fintype.ofEquiv (Fin n → (Fin 2 → Fin M))
      (Equiv.vectorEquivFin (Fin 2 → Fin M) n).symm
  letI : DecidablePred (fun v : List.Vector (Fin 2 → Fin M) n =>
    AdaptiveValid ok n v) := Classical.decPred _
  have hcard := adaptiveFunctionVector_card ok n
  have hprob := giraudin_adaptive_joint_tail_probability_le
    p q M B n j j' x labels hM hwidth hdiv hB hj hj' qTarget c y
  change (Fintype.card {f : Fin n → (Fin 2 → Fin M) //
      AdaptiveList ok ((List.ofFn f).reverse)} : ℚ) / (M : ℚ) ^ (2 * n) ≤ _
  rw [hcard]
  exact hprob

/-- Integer-cardinality form of the joint-tail estimate in function indexing.
This preserves the exact finite count needed when averaging conditioned event
fibers, rather than only its normalized probability bound. -/
theorem giraudin_adaptive_joint_tail_function_card_le
    (p q M B n j j' : ℕ) [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hM : 0 < M) (hwidth : p * M < q) (hdiv : p ∣ M) (hB : ¬ p ∣ B)
    (hj : j ≤ n) (hj' : j' ≤ n + 1)
    (qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q)
    (c y : List (Fin 2 → Fin M) → Fin 2 → ℤ) :
    let ell := max (j' - (j + 1)) 0
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
            qTarget history i
      else if history.length < j + ell then
        ∀ i, c history i + (choice i).val *
          ((p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length) ≡
          y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True
    letI : DecidablePred (fun f : Fin n → (Fin 2 → Fin M) =>
      AdaptiveList ok ((List.ofFn f).reverse)) := Classical.decPred _
    Fintype.card {f : Fin n → (Fin 2 → Fin M) //
      AdaptiveList ok ((List.ofFn f).reverse)} ≤
        (M / p) ^ (2 * max (j' - (j + 1)) 0) *
          M ^ (2 * (n - (j + max (j' - (j + 1)) 0))) := by
  classical
  let ell := max (j' - (j + 1)) 0
  let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
          qTarget history i
    else if history.length < j + ell then
      ∀ i, c history i + (choice i).val *
        ((p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length) ≡
        y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
    else True
  letI : DecidablePred (fun f : Fin n → (Fin 2 → Fin M) =>
    AdaptiveList ok ((List.ofFn f).reverse)) := Classical.decPred _
  letI : Fintype (List.Vector (Fin 2 → Fin M) n) :=
    Fintype.ofEquiv (Fin n → (Fin 2 → Fin M))
      (Equiv.vectorEquivFin (Fin 2 → Fin M) n).symm
  letI : DecidablePred (fun v : List.Vector (Fin 2 → Fin M) n =>
    AdaptiveValid ok n v) := Classical.decPred _
  have hcard := adaptiveFunctionVector_card ok n
  have hcount := sourceThirdDigit_mixed_adaptive_fiber_card_le_explicit
    p q M B n j ell x labels hM hwidth hdiv hB (by dsimp [ell]; omega)
    qTarget c y
  dsimp only at hcard ⊢
  rw [hcard]
  simpa [ell, ok] using hcount

#print axioms Heilbronn.Giraudin.giraudin_adaptive_joint_tail_function_card_le

/- The joint-tail estimate in the left-associated coefficient layout used
by the actual mixed adaptive condition. It is equivalent to the factored
layout in the generic probability theorem. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem giraudin_adaptive_joint_tail_function_probability_le_left_assoc
    (p q M B n j j' : ℕ) [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hM : 0 < M) (hwidth : p * M < q) (hdiv : p ∣ M) (hB : ¬ p ∣ B)
    (hj : j ≤ n) (hj' : j' ≤ n + 1)
    (qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q)
    (c y : List (Fin 2 → Fin M) → Fin 2 → ℤ) :
    let ell := max (j' - (j + 1)) 0
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) = qTarget history i
      else if history.length < j + ell then
        ∀ i, c history i + (choice i).val *
          (p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length ≡
          y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True
    letI : DecidablePred (fun f : Fin n → (Fin 2 → Fin M) =>
      AdaptiveList ok ((List.ofFn f).reverse)) := Classical.decPred _
    (Fintype.card {f : Fin n → (Fin 2 → Fin M) //
      AdaptiveList ok ((List.ofFn f).reverse)} : ℚ) / (M : ℚ) ^ (2 * n) ≤
        (1 / (M : ℚ)) ^ (2 * j) *
          (1 / (p : ℚ)) ^ (2 * max (j' - (j + 1)) 0) := by
  classical
  let ell := max (j' - (j + 1)) 0
  let ok₁ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) = qTarget history i
    else if history.length < j + ell then
      ∀ i, c history i + (choice i).val *
        (p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length ≡
        y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
    else True
  let ok₂ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) = qTarget history i
    else if history.length < j + ell then
      ∀ i, c history i + (choice i).val *
        ((p : ℤ) ^ (history.length + 1) * (B : ℤ) ^ history.length) ≡
        y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
    else True
  letI : DecidablePred (fun f : Fin n → (Fin 2 → Fin M) =>
    AdaptiveList ok₁ ((List.ofFn f).reverse)) := Classical.decPred _
  letI : DecidablePred (fun f : Fin n → (Fin 2 → Fin M) =>
    AdaptiveList ok₂ ((List.ofFn f).reverse)) := Classical.decPred _
  have hpoint : ∀ history choice, ok₁ history choice ↔ ok₂ history choice := by
    intro history choice
    by_cases hq : history.length < j
    · simp [ok₁, ok₂, hq]
    · by_cases hp : history.length < j + ell
      · simp only [ok₁, ok₂, hq, hp]
        constructor <;> intro h i
        · exact (intModEq_mul_assoc _ _ _ _ _ _).mp (h i)
        · exact (intModEq_mul_assoc _ _ _ _ _ _).mpr (h i)
      · simp [ok₁, ok₂, hq, hp]
  have hcardEq := adaptiveList_function_subtype_card_eq n ok₁ ok₂ hpoint
  have hprob := giraudin_adaptive_joint_tail_function_probability_le
    p q M B n j j' x labels hM hwidth hdiv hB hj hj' qTarget c y
  change (Fintype.card {f : Fin n → (Fin 2 → Fin M) //
    AdaptiveList ok₁ ((List.ofFn f).reverse)} : ℚ) / (M : ℚ) ^ (2 * n) ≤ _
  rw [hcardEq]
  exact hprob

/-- Join one conditioned column of sample digits to two independent
remaining columns. -/
def giraudinJoinFirst {M : ℕ} (first : Fin 1260 → Fin M)
    (rest : Fin 2 → Fin 1260 → Fin M) : Fin 3 → Fin 1260 → Fin M :=
  fun col v => if h : col.val = 0 then first v else
    rest ⟨col.val - 1, by have := col.isLt; omega⟩ v

@[simp]
theorem giraudinJoinFirst_zero {M : ℕ} (first : Fin 1260 → Fin M)
    (rest : Fin 2 → Fin 1260 → Fin M) (v : Fin 1260) :
    giraudinJoinFirst first rest 0 v = first v := by
  simp [giraudinJoinFirst]

@[simp]
theorem giraudinJoinFirst_succ {M : ℕ} (first : Fin 1260 → Fin M)
    (rest : Fin 2 → Fin 1260 → Fin M) (i : Fin 2) (v : Fin 1260) :
    giraudinJoinFirst first rest i.succ v = rest i v := by
  simp [giraudinJoinFirst]

theorem giraudinJoinFirst_of_split {M : ℕ}
    (u : Fin 3 → Fin 1260 → Fin M) :
    giraudinJoinFirst (u 0) (fun i => u i.succ) = u := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · funext v
    simp [giraudinJoinFirst]
  · funext v
    simp [giraudinJoinFirst]

def giraudin_split_first (M : ℕ) :
    (Fin 3 → Fin 1260 → Fin M) ≃
      (Fin 1260 → Fin M) × (Fin 2 → Fin 1260 → Fin M) where
  toFun u := (u 0, fun i => u i.succ)
  invFun z := giraudinJoinFirst z.1 z.2
  left_inv := giraudinJoinFirst_of_split
  right_inv z := by
    rcases z with ⟨first, rest⟩
    apply Prod.ext
    · funext v
      rfl
    · funext i v
      rfl

/-- A sample of the paper's column digits: rows one and two use their unique
least-positive representatives, while each row-three position has an
independent `Fin M` choice. -/
noncomputable def giraudinSampleDigits {p M : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3)
    (u : Fin 3 → Fin 1260 → Fin M) : Fin 3 → Fin 3 → ℕ → ℤ :=
  fun i j v => if hv : v < 1260 then
    if i = 2 then sourceThirdDigit x j v (u j ⟨v, hv⟩)
    else positiveSourceDigits x i j v else 0

/-- The sampled integer evaluation matrix reduced modulo an auxiliary
prime-power modulus. The underlying three columns are indexed by the ordered
labels, and one column may be fixed while the other two vary independently. -/
noncomputable def giraudinResidueMatrix {p M q : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M) :
    Matrix (Fin 3) (Fin 3) (ZMod q) :=
  (integerDigitEvaluationMatrix 1260 B
    (giraudinSampleDigits x (giraudinJoinFirst first rest))).map
      (Int.castRingHom (ZMod q))

@[simp]
theorem giraudinResidueMatrix_apply {p M q : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (i j : Fin 3) :
    giraudinResidueMatrix x B first rest i j =
      ((∑ v ∈ Finset.range 1260,
        giraudinSampleDigits x (giraudinJoinFirst first rest) i j v * B^v : ℤ) : ZMod q) := by
  simp [giraudinResidueMatrix, integerDigitEvaluationMatrix,
    integerDigitPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/- The joint-tail probability estimate with the concrete q-reference and
p-pivot targets arising in the mixed Giraudin predicate. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem giraudin_mixed_actual_tail_function_probability_le
    {p q M K j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (pivotInvP : ZMod (p ^ K))
    (hM : 0 < M) (hj : j ≤ 1260) (hphase : j + ell ≤ 1260)
    (hwidth : p * M < q) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂)
    (reference : Fin 2 → Fin 1260 → Fin M) :
    let base : Fin 2 → ℤ := fun i =>
      ∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * (B₂ : ℤ)) ^ u
    let target : Fin 2 → ℤ := fun i =>
      (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * (B₂ : ℤ)) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * (B₂ : ℤ))
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
    let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
    let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
      if hlen : history.length < j then
        (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length
            (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
      else 0
    let c : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun history i =>
      base i + adaptiveHistoryWeightedSum (p : ℤ) (B₂ : ℤ) history default i
    let y : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun _ i => target i
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
      else if history.length < j + ell then
        ∀ i, c history i + (choice i).val *
          ((p : ℤ) ^ (history.length + 1) * (B₂ : ℤ) ^ history.length) ≡
          y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True
    letI : DecidablePred (fun f : Fin 1260 → (Fin 2 → Fin M) =>
      AdaptiveList ok ((List.ofFn f).reverse)) := Classical.decPred _
    (Fintype.card {f : Fin 1260 → (Fin 2 → Fin M) //
      AdaptiveList ok ((List.ofFn f).reverse)} : ℚ) / (M : ℚ) ^ 2520 ≤
        (1 / (M : ℚ)) ^ (2 * j) * (1 / (p : ℚ)) ^ (2 * ell) := by
  classical
  let j' := j + ell + 1
  have hmax : max (j' - (j + 1)) 0 = ell := by
    dsimp [j']
    omega
  let base : Fin 2 → ℤ := fun i =>
    ∑ u ∈ Finset.range 1260,
      positiveSourceDigits x 2 i.succ u * ((p : ℤ) * (B₂ : ℤ)) ^ u
  let target : Fin 2 → ℤ := fun i =>
    (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * (B₂ : ℤ)) first (fun _ _ => ⟨0, hM⟩) 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * (B₂ : ℤ))
        first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
  let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
  let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
    if hlen : history.length < j then
      (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length
          (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
    else 0
  let c : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun history i =>
    base i + adaptiveHistoryWeightedSum (p : ℤ) (B₂ : ℤ) history default i
  let y : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun _ i => target i
  let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
    else if history.length < j + ell then
      ∀ i, c history i + (choice i).val *
        ((p : ℤ) ^ (history.length + 1) * (B₂ : ℤ) ^ history.length) ≡
        y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
    else True
  letI : DecidablePred (fun f : Fin 1260 → (Fin 2 → Fin M) =>
    AdaptiveList ok ((List.ofFn f).reverse)) := Classical.decPred _
  have hprob := giraudin_adaptive_joint_tail_function_probability_le
    p q M B₂ 1260 j j' x Fin.succ hM hwidth hdiv hB hj (by dsimp [j']; omega)
    qTarget c y
  change (Fintype.card {f : Fin 1260 → (Fin 2 → Fin M) //
      AdaptiveList ok ((List.ofFn f).reverse)} : ℚ) / (M : ℚ) ^ 2520 ≤ _
  simpa only [hmax] using hprob

/- The concrete mixed-tail subtype has an exact integer cardinality bound.
This exposes the adaptive fiber count before normalization, for use in
conditioning and averaging over the first sampled column. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem giraudin_mixed_actual_tail_function_card_le
    {p q M K j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (pivotInvP : ZMod (p ^ K))
    (hM : 0 < M) (hj : j ≤ 1260) (hphase : j + ell ≤ 1260)
    (hwidth : p * M < q) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂)
    (reference : Fin 2 → Fin 1260 → Fin M) :
    let base : Fin 2 → ℤ := fun i =>
      ∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * (B₂ : ℤ)) ^ u
    let target : Fin 2 → ℤ := fun i =>
      (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * (B₂ : ℤ)) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * (B₂ : ℤ))
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
    let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
    let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
      if hlen : history.length < j then
        (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length
            (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
      else 0
    let c : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun history i =>
      base i + adaptiveHistoryWeightedSum (p : ℤ) (B₂ : ℤ) history default i
    let y : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun _ i => target i
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
      else if history.length < j + ell then
        ∀ i, c history i + (choice i).val *
          ((p : ℤ) ^ (history.length + 1) * (B₂ : ℤ) ^ history.length) ≡
          y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True
    letI : DecidablePred (fun f : Fin 1260 → (Fin 2 → Fin M) =>
      AdaptiveList ok ((List.ofFn f).reverse)) := Classical.decPred _
    Fintype.card {f : Fin 1260 → (Fin 2 → Fin M) //
      AdaptiveList ok ((List.ofFn f).reverse)} ≤
        (M / p) ^ (2 * ell) * M ^ (2 * (1260 - (j + ell))) := by
  classical
  let ell' : ℕ := j + ell + 1
  have hmax : max (ell' - (j + 1)) 0 = ell := by
    dsimp [ell']
    omega
  let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
    if hlen : history.length < j then
      (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length
          (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
    else 0
  let base : Fin 2 → ℤ := fun i =>
    ∑ u ∈ Finset.range 1260,
      positiveSourceDigits x 2 i.succ u * ((p : ℤ) * (B₂ : ℤ)) ^ u
  let target : Fin 2 → ℤ := fun i =>
    (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * (B₂ : ℤ)) first (fun _ _ => ⟨0, hM⟩) 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * (B₂ : ℤ))
        first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
  let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
  let c : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun history i =>
    base i + adaptiveHistoryWeightedSum (p : ℤ) (B₂ : ℤ) history default i
  let y : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun _ i => target i
  let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
    else if history.length < j + ell then
      ∀ i, c history i + (choice i).val *
        ((p : ℤ) ^ (history.length + 1) * (B₂ : ℤ) ^ history.length) ≡
        y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
    else True
  have hcount := giraudin_adaptive_joint_tail_function_card_le
    p q M B₂ 1260 j ell' x Fin.succ hM hwidth hdiv hB hj
    (by dsimp [ell']; omega) qTarget c y
  simpa only [hmax] using hcount

#print axioms Heilbronn.Giraudin.giraudin_mixed_actual_tail_function_card_le

/-- Every entry in the first sampled column depends only on that conditioned
column; changing either remaining sample column leaves it unchanged. -/
theorem giraudin_first_column_independent_rest {p M q : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B : ℤ)
    (first : Fin 1260 → Fin M) (rest₁ rest₂ : Fin 2 → Fin 1260 → Fin M)
    (i : Fin 3) :
    giraudinResidueMatrix (q := q) x B first rest₁ i 0 =
      giraudinResidueMatrix (q := q) x B first rest₂ i 0 := by
  simp [giraudinResidueMatrix_apply, giraudinSampleDigits]

/-- The `(0,0)` pivot entry depends only on the conditioned first sampled
column; changing either of the remaining columns cannot invalidate its unit
witness. -/
theorem giraudin_pivot_entry_independent_rest {p M q : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B : ℤ)
    (first : Fin 1260 → Fin M) (rest₁ rest₂ : Fin 2 → Fin 1260 → Fin M) :
    giraudinResidueMatrix (q := q) x B first rest₁ 0 0 =
      giraudinResidueMatrix (q := q) x B first rest₂ 0 0 := by
  exact giraudin_first_column_independent_rest x B first rest₁ rest₂ 0

/-- Simultaneously relabeling the source labels and sampled columns only
relabels the columns of the digit array. -/
theorem giraudinSampleDigits_relabel_columns {p M : ℕ} [Fact p.Prime]
    (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → GaloisField p 3)
    (u : Fin 3 → Fin 1260 → Fin M) (i j : Fin 3) (v : ℕ) :
    giraudinSampleDigits (fun k => x (σ k)) (fun k => u (σ k)) i j v =
      giraudinSampleDigits x u i (σ j) v := by
  by_cases hv : v < 1260
  · simp [giraudinSampleDigits, sourceThirdDigit, hv, positiveSourceDigits,
      sourcePositionPolynomialMatrix, row2OptionTerm, row2OptionPosition]
  · simp [giraudinSampleDigits, hv]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The sampled matrix from simultaneously relabeled sources and digit
columns is obtained by the same column permutation. -/
theorem giraudinResidueMatrix_relabel_columns {p M q : ℕ} [Fact p.Prime]
    (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → GaloisField p 3)
    (u : Fin 3 → Fin 1260 → Fin M) (B : ℤ) (r c : Fin 3) :
    giraudinResidueMatrix (q := q) (fun k => x (σ k)) B
      ((fun k => u (σ k)) 0) (fun i => (fun k => u (σ k)) i.succ) r c =
    giraudinResidueMatrix (q := q) x B (u 0) (fun i => u i.succ) r (σ c) := by
  rw [giraudinResidueMatrix_apply, giraudinResidueMatrix_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  rw [giraudinJoinFirst_of_split (fun k => u (σ k)),
    giraudinJoinFirst_of_split u,
    giraudinSampleDigits_relabel_columns]

/-- The all-minors rank-one condition is invariant under relabeling columns. -/
theorem giraudin_allMinors_relabel_columns {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) (σ : Equiv.Perm (Fin 3)) :
    (∀ r s u v, r ≠ s → u ≠ v →
      A r (σ u) * A s (σ v) = A r (σ v) * A s (σ u)) ↔
    (∀ r s u v, r ≠ s → u ≠ v →
      A r u * A s v = A r v * A s u) := by
  constructor
  · intro h r s u v hrs huv
    have hh := h r s (σ.symm u) (σ.symm v) hrs (by
      intro heq
      exact huv (σ.symm.injective heq))
    simpa using hh
  · intro h r s u v hrs huv
    exact h r s (σ u) (σ v) hrs (by
      intro heq
      exact huv (σ.injective heq))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The actual all-minors event on the three independently sampled columns. -/
def giraudinActualEvent {p M K : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B : ℤ)
    (u : Fin 3 → Fin 1260 → Fin M) : Prop :=
  ∀ r s v w, r ≠ s → v ≠ w →
    giraudinResidueMatrix (q := p ^ K) x B (u 0) (fun i => u i.succ) r v *
      giraudinResidueMatrix (q := p ^ K) x B (u 0) (fun i => u i.succ) s w =
    giraudinResidueMatrix (q := p ^ K) x B (u 0) (fun i => u i.succ) r w *
      giraudinResidueMatrix (q := p ^ K) x B (u 0) (fun i => u i.succ) s v

/-- For the actual sampled matrix, simultaneous relabeling of labels and
sampled columns preserves the all-minors event. -/
theorem giraudin_actual_event_relabel_columns {p M K : ℕ} [Fact p.Prime]
    (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → GaloisField p 3)
    (u : Fin 3 → Fin 1260 → Fin M) (B : ℤ) :
    (∀ r s v w, r ≠ s → v ≠ w →
      giraudinResidueMatrix (q := p ^ K) (fun k => x (σ k)) B
        ((fun k => u (σ k)) 0) (fun i => (fun k => u (σ k)) i.succ) r v *
      giraudinResidueMatrix (q := p ^ K) (fun k => x (σ k)) B
        ((fun k => u (σ k)) 0) (fun i => (fun k => u (σ k)) i.succ) s w =
      giraudinResidueMatrix (q := p ^ K) (fun k => x (σ k)) B
        ((fun k => u (σ k)) 0) (fun i => (fun k => u (σ k)) i.succ) r w *
      giraudinResidueMatrix (q := p ^ K) (fun k => x (σ k)) B
        ((fun k => u (σ k)) 0) (fun i => (fun k => u (σ k)) i.succ) s v) ↔
    (∀ r s v w, r ≠ s → v ≠ w →
      giraudinResidueMatrix (q := p ^ K) x B (u 0) (fun i => u i.succ) r v *
      giraudinResidueMatrix (q := p ^ K) x B (u 0) (fun i => u i.succ) s w =
      giraudinResidueMatrix (q := p ^ K) x B (u 0) (fun i => u i.succ) r w *
      giraudinResidueMatrix (q := p ^ K) x B (u 0) (fun i => u i.succ) s v) := by
  let A : Matrix (Fin 3) (Fin 3) (ZMod (p ^ K)) := fun r c =>
    giraudinResidueMatrix (q := p ^ K) x B (u 0) (fun i => u i.succ) r c
  have h := giraudin_allMinors_relabel_columns A σ
  simpa only [A, giraudinResidueMatrix_relabel_columns] using h

/-- Reindexing sampled columns preserves the cardinality of the actual
all-minors event under the corresponding relabeling of source labels. -/
theorem giraudin_actual_event_card_relabel_columns {p M K : ℕ} [Fact p.Prime]
    (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → GaloisField p 3) (B : ℤ) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop :=
      giraudinActualEvent (K := K) x B
    let Event' : (Fin 3 → Fin 1260 → Fin M) → Prop :=
      giraudinActualEvent (K := K) (fun k => x (σ k)) B
    letI : DecidablePred Event := Classical.decPred _
    letI : DecidablePred Event' := Classical.decPred _
    Fintype.card {u // Event u} = Fintype.card {u // Event' u} := by
  classical
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop :=
    giraudinActualEvent (K := K) x B
  let Event' : (Fin 3 → Fin 1260 → Fin M) → Prop :=
    giraudinActualEvent (K := K) (fun k => x (σ k)) B
  let e : (Fin 3 → Fin 1260 → Fin M) ≃ (Fin 3 → Fin 1260 → Fin M) := {
    toFun := fun u i => u (σ i)
    invFun := fun u i => u (σ.symm i)
    left_inv := by intro u; funext i v; simp
    right_inv := by intro u; funext i v; simp }
  have hpred : ∀ u, Event u ↔ Event' (e u) := by
    intro u
    exact (giraudin_actual_event_relabel_columns σ x u B).symm
  exact Fintype.card_congr (e.subtypeEquiv hpred)

/-- The two entries defining the rank-one target are independent of the
remaining random columns: the pivot-column entry uses the fixed first column,
and the top-row entry uses deterministic source digits. -/
theorem giraudin_rank_one_target_rest_independent
    {p M q : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B : ℤ)
    (first : Fin 1260 → Fin M) (rest rest' : Fin 2 → Fin 1260 → Fin M)
    (i : Fin 2) :
    (giraudinResidueMatrix (q := q) x B first rest 2 0,
      giraudinResidueMatrix (q := q) x B first rest 0 i.succ) =
    (giraudinResidueMatrix (q := q) x B first rest' 2 0,
      giraudinResidueMatrix (q := q) x B first rest' 0 i.succ) := by
  simp [giraudinResidueMatrix, integerDigitEvaluationMatrix,
    integerDigitPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, giraudinSampleDigits, giraudinJoinFirst]

set_option maxRecDepth 10000 in
/-- For the actual sampled evaluation matrix, the all-minors event and a unit
upper-left pivot force each row-three evaluation to its fixed rank-one target.
The right side depends only on the fixed first sampled column and the source
rows, not on either of the remaining random columns. -/
theorem giraudin_actual_minor_event_fixes_bottom_entries
    {p M q : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (pivotInv : ZMod q)
    (hinv : pivotInv * giraudinResidueMatrix (q := q) x B first rest 0 0 = 1)
    (hminor : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := q) x B first rest r u *
        giraudinResidueMatrix (q := q) x B first rest s v =
      giraudinResidueMatrix (q := q) x B first rest r v *
        giraudinResidueMatrix (q := q) x B first rest s u) :
    ∀ i : Fin 2, giraudinResidueMatrix (q := q) x B first rest 2 i.succ =
      (pivotInv * giraudinResidueMatrix (q := q) x B first rest 2 0) *
        giraudinResidueMatrix (q := q) x B first rest 0 i.succ := by
  intro i
  exact matrix_factorization_of_all_two_by_two_minors_zero
    (giraudinResidueMatrix (q := q) x B first rest) pivotInv hinv hminor 2 i.succ

set_option maxRecDepth 10000 in
/-- In expanded-sum form, the sampled row-three congruences forced by the
actual all-minors event. This is the deterministic entry-to-digit-expansion
bridge needed before applying the adaptive source-prime count. -/
theorem giraudin_actual_minor_event_fixes_expansions
    {p M q : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (pivotInv : ZMod q)
    (hinv : pivotInv * giraudinResidueMatrix (q := q) x B first rest 0 0 = 1)
    (hminor : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := q) x B first rest r u *
        giraudinResidueMatrix (q := q) x B first rest s v =
      giraudinResidueMatrix (q := q) x B first rest r v *
        giraudinResidueMatrix (q := q) x B first rest s u) :
    ∀ i : Fin 2,
      ((∑ v ∈ Finset.range 1260,
        giraudinSampleDigits x (giraudinJoinFirst first rest) 2 i.succ v * B^v : ℤ) : ZMod q) =
        (pivotInv * giraudinResidueMatrix (q := q) x B first rest 2 0) *
          giraudinResidueMatrix (q := q) x B first rest 0 i.succ := by
  intro i
  rw [← giraudinResidueMatrix_apply]
  exact giraudin_actual_minor_event_fixes_bottom_entries
    x B first rest pivotInv hinv hminor i

set_option maxRecDepth 10000 in
/-- A high source-prime-power all-minors event for the actual sampled matrix
implies both fresh-digit congruences at every position. This composes the
rank-one matrix bridge with the full-expansion-to-adaptive-local-condition
lemma. -/
theorem giraudin_actual_minor_event_implies_fresh_digits
    {p M K a : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (pivotInv : ZMod (p ^ K))
    (hinv : pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first rest 0 0 = 1)
    (hminor : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r u *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s v =
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r v *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s u)
    (hM : 0 < M) (ha : a < 1260) (hscale : a + 2 ≤ K) :
    ∀ i : Fin 2,
      (∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u) +
        (∑ u ∈ Finset.range a,
          (p : ℤ) ^ (u + 1) *
            ((if hu : u < 1260 then rest i ⟨u, hu⟩ else ⟨0, hM⟩).val : ℤ) *
              B₂ ^ u) +
        (rest i ⟨a, ha⟩).val * (p : ℤ) ^ (a + 1) * B₂ ^ a ≡
          (((pivotInv * giraudinResidueMatrix (q := p ^ K) x
            ((p : ℤ) * B₂) first rest 2 0) *
            giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
              first rest 0 i.succ).val : ℤ)
            [ZMOD (p : ℤ) ^ (a + 2)] := by
  have hfull := giraudin_actual_minor_event_fixes_expansions
    x ((p : ℤ) * B₂) first rest pivotInv hinv hminor
  intro i
  let target : ZMod (p ^ K) :=
    (pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first rest 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first rest 0 i.succ
  have hmod := int_modEq_zmod_val
    (pow_ne_zero K (Fact.out : Nat.Prime p).ne_zero)
    (∑ v ∈ Finset.range 1260,
      giraudinSampleDigits x (giraudinJoinFirst first rest) 2 i.succ v *
        ((p : ℤ) * B₂)^v) target (by simpa [target] using hfull i)
  have hexp :
      (∑ v ∈ Finset.range 1260,
        giraudinSampleDigits x (giraudinJoinFirst first rest) 2 i.succ v *
          ((p : ℤ) * B₂)^v) =
      ∑ v ∈ Finset.range 1260,
        sourceThirdDigit x i.succ v
          (if hv : v < 1260 then rest i ⟨v, hv⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * B₂)^v := by
    apply Finset.sum_congr rfl
    intro v hv
    simp [giraudinSampleDigits, giraudinJoinFirst, Finset.mem_range.mp hv]
  have hmod' :
      (∑ v ∈ Finset.range 1260,
        sourceThirdDigit x i.succ v
          (if hv : v < 1260 then rest i ⟨v, hv⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * B₂)^v) ≡ (target.val : ℤ) [ZMOD (p : ℤ) ^ K] := by
    rw [← hexp]
    exact hmod
  have hlocal := sourceThirdDigit_sample_r_fresh_of_full_event
    x i.succ (fun v => rest i v) a ha hscale hM B₂ (target.val : ℤ) hmod'
  simpa [target, giraudinSampleDigits, giraudinJoinFirst] using hlocal

set_option maxRecDepth 10000 in
/-- The actual all-minors event imposes the local fresh-digit congruence at
 every admissible position, with one target chosen once from the fixed first
 column (rather than a target varying with the sampled remaining columns).
 This packages the uniform-target bridge needed before the adaptive count. -/
theorem giraudin_actual_minor_event_implies_uniform_fresh_digits
    {p M K : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (pivotInv : ZMod (p ^ K))
    (hinv : pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first rest 0 0 = 1)
    (hminor : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r u *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s v =
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r v *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s u)
    (hM : 0 < M) :
    ∀ i : Fin 2, ∀ (a : ℕ) (ha : a < 1260) (_hscale : a + 2 ≤ K),
      (∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u) +
        (∑ u ∈ Finset.range a,
          (p : ℤ) ^ (u + 1) *
            ((if hu : u < 1260 then rest i ⟨u, hu⟩ else ⟨0, hM⟩).val : ℤ) * B₂ ^ u) +
        (rest i ⟨a, by omega⟩).val * (p : ℤ) ^ (a + 1) * B₂ ^ a ≡
          (((pivotInv * giraudinResidueMatrix (q := p ^ K) x
            ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
            giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
              first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
            [ZMOD (p : ℤ) ^ (a + 2)] := by
  intro i a ha _hscale
  have hlocal := giraudin_actual_minor_event_implies_fresh_digits
    x B₂ first rest pivotInv hinv hminor hM ha _hscale
  have htargets := giraudin_rank_one_target_rest_independent (q := p ^ K)
    x ((p : ℤ) * B₂) first rest (fun _ _ => ⟨0, hM⟩) i
  have hfst := congrArg Prod.fst htargets
  have hsnd := congrArg Prod.snd htargets
  have hfixed :
      (pivotInv * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first rest 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first rest 0 i.succ =
      (pivotInv * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ := by
    change giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
      first rest 2 0 = _ at hfst
    change giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
      first rest 0 i.succ = _ at hsnd
    rw [hfst, hsnd]
  have hlocal' := hlocal i
  have hcast := congrArg (fun z : ZMod (p ^ K) => (z.val : ℤ)) hfixed
  change _ ≡ _ [ZMOD (p : ℤ) ^ (a + 2)] at hlocal'
  rw [hcast] at hlocal'
  exact hlocal'

set_option maxRecDepth 10000 in
/-- The actual minor event gives source-prime adaptive admissibility for the
two sampled columns. The auxiliary-prime phase is still handled separately. -/
theorem giraudin_actual_minor_event_implies_source_adaptive
    {p M K : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (pivotInv : ZMod (p ^ K))
    (hinv : pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first rest 0 0 = 1)
    (hminor : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r u *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s v =
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r v *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s u)
    (hM : 0 < M) (hK : 1262 ≤ K) :
    let f : Fin 1260 → Fin 2 → Fin M := fun a i => rest i a
    let base : Fin 2 → ℤ := fun i =>
      ∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
    let target : Fin 2 → ℤ := fun i =>
      (((pivotInv * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
    let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
        (choice i).val * (p : ℤ) ^ (history.length + 1) * B₂ ^ history.length ≡
          target i [ZMOD (p : ℤ) ^ (history.length + 2)]
    AdaptiveList ok ((List.ofFn f).reverse) := by
  classical
  let f : Fin 1260 → Fin 2 → Fin M := fun a i => rest i a
  let base : Fin 2 → ℤ := fun i =>
    ∑ u ∈ Finset.range 1260,
      positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
  let target : Fin 2 → ℤ := fun i =>
    (((pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
  let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
  let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
      (choice i).val * (p : ℤ) ^ (history.length + 1) * B₂ ^ history.length ≡
        target i [ZMOD (p : ℤ) ^ (history.length + 2)]
  have hsource : ∀ a : Fin 1260, ∀ i : Fin 2,
      base i +
          (∑ u : Fin a,
            (p : ℤ) ^ (u.val + 1) *
              (f (u.castLE (Nat.le_of_lt a.isLt)) i).val * B₂ ^ u.val) +
          (f a i).val * (p : ℤ) ^ (a.val + 1) * B₂ ^ a.val ≡
        target i [ZMOD (p : ℤ) ^ (a.val + 2)] := by
    intro a i
    have hlocal := giraudin_actual_minor_event_implies_uniform_fresh_digits
      x B₂ first rest pivotInv hinv hminor hM i a.val a.isLt (by omega)
    have hsum := sampled_prefix_sum_eq_range f a i default (p : ℤ) B₂
    have hlocal' := hlocal
    rw [← hsum] at hlocal'
    simpa [base, target, f, default] using hlocal'
  have hpos := adaptivePrefixRev_fresh_ok_of_source
    (p := p) B₂ f default base target hsource
  exact adaptiveList_reverse_ofFn_of_positional ok 1260 f (by
    intro a i
    simpa [ok, base, target, f, default, adaptivePrefixRev] using hpos a i)

/-- The source-prime fresh-digit targets can be chosen uniformly over the
remaining-column fiber: they depend only on the fixed first column. -/
theorem giraudin_actual_fresh_digit_target_fixed_on_fiber
    {p M K : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (pivotInv : ZMod (p ^ K)) (hM : 0 < M) (i : Fin 2) :
    (pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first rest 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first rest 0 i.succ =
    (pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first (fun _ _ => ⟨0, hM⟩) 0 i.succ := by
  have h := giraudin_rank_one_target_rest_independent (q := p ^ K)
    x ((p : ℤ) * B₂) first rest (fun _ _ => ⟨0, hM⟩) i
  exact congrArg (fun z : ZMod (p ^ K) × ZMod (p ^ K) =>
    pivotInv * z.1 * z.2) h

set_option maxRecDepth 10000 in
/-- The actual all-minors event fixes each complete sampled row-three
expansion to a residue chosen solely from the fixed first column. This is the
full-residue form of the uniform-target bridge, before extracting individual
fresh digits. -/
theorem giraudin_actual_minor_event_fixes_uniform_expansions
    {p M K : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (pivotInv : ZMod (p ^ K)) (hM : 0 < M)
    (hinv : pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first rest 0 0 = 1)
    (hminor : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r u *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s v =
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r v *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s u) :
    ∀ i : Fin 2,
      (∑ v ∈ Finset.range 1260,
        sourceThirdDigit x i.succ v
          (if hv : v < 1260 then rest i ⟨v, hv⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * B₂)^v) ≡
        (((pivotInv * giraudinResidueMatrix (q := p ^ K) x
          ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
            first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
          [ZMOD (p : ℤ)^K] := by
  have hfull := giraudin_actual_minor_event_fixes_expansions
    x ((p : ℤ) * B₂) first rest pivotInv hinv hminor
  intro i
  have hfixed := giraudin_actual_fresh_digit_target_fixed_on_fiber
    x B₂ first rest pivotInv hM i
  have hmod := int_modEq_zmod_val
    (pow_ne_zero K (Fact.out : Nat.Prime p).ne_zero)
    (∑ v ∈ Finset.range 1260,
      giraudinSampleDigits x (giraudinJoinFirst first rest) 2 i.succ v *
        ((p : ℤ) * B₂)^v)
    ((pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first (fun _ _ => ⟨0, hM⟩) 0 i.succ)
    ((hfull i).trans hfixed)
  have hexp :
      (∑ v ∈ Finset.range 1260,
        giraudinSampleDigits x (giraudinJoinFirst first rest) 2 i.succ v *
          ((p : ℤ) * B₂)^v) =
      ∑ v ∈ Finset.range 1260,
        sourceThirdDigit x i.succ v
          (if hv : v < 1260 then rest i ⟨v, hv⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * B₂)^v := by
    apply Finset.sum_congr rfl
    intro v hv
    simp [giraudinSampleDigits, giraudinJoinFirst, Finset.mem_range.mp hv]
  rw [← hexp]
  simpa using hmod

set_option maxRecDepth 10000 in
/-- At a fixed position, the genuine sampled source-prime all-minors event
has at most `(M/p)^2` completions in the two varying row-three digits, with
all other digits held fixed. This is the local fiber estimate needed to
combine the source-prime event with the auxiliary-prime prefix condition. -/
theorem giraudin_actual_source_event_fresh_fiber_card_le
    {p M K a : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (base : Fin 2 → Fin 1260 → Fin M)
    (pivotInv : ZMod (p ^ K)) (hM : 0 < M) (ha : a < 1260)
    (hscale : a + 2 ≤ K) (hdiv : p ∣ M) (hB₂ : ¬ p ∣ B₂)
    (hinv : pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first base 0 0 = 1) :
    let update : (Fin 2 → Fin M) → Fin 2 → Fin 1260 → Fin M := fun u i v =>
      if v.val = a then u i else base i v
    let Event : (Fin 2 → Fin M) → Prop := fun u =>
      ∀ r s u₁ v₁, r ≠ s → u₁ ≠ v₁ →
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first
          (update u) r u₁ *
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first
            (update u) s v₁ =
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first
          (update u) r v₁ *
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first
            (update u) s u₁;
    Fintype.card {u : Fin 2 → Fin M // Event u} ≤ (M / p)^2 := by
  classical
  let update : (Fin 2 → Fin M) → Fin 2 → Fin 1260 → Fin M := fun u i v =>
    if v.val = a then u i else base i v
  let Event : (Fin 2 → Fin M) → Prop := fun u =>
    ∀ r s u₁ v₁, r ≠ s → u₁ ≠ v₁ →
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first
        (update u) r u₁ *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first
          (update u) s v₁ =
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first
        (update u) r v₁ *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first
          (update u) s u₁
  let target : Fin 2 → ℤ := fun i =>
    (((pivotInv * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first base 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first base 0 i.succ).val : ℤ)
  let targetZ : Fin 2 → ZMod (p ^ K) := fun i =>
    (pivotInv * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first base 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first base 0 i.succ
  let FullEvent : (Fin 2 → Fin M) → Prop := fun u => ∀ i,
    (∑ v ∈ Finset.range 1260,
      sourceThirdDigit x i.succ v
        (if hv : v < 1260 then update u i ⟨v, hv⟩ else ⟨0, hM⟩) *
        ((p : ℤ) * B₂)^v) ≡ target i [ZMOD (p : ℤ)^K]
  letI : DecidablePred Event := Classical.decPred _
  letI : DecidablePred FullEvent := Classical.decPred _
  have hcard := sourceThirdDigit_two_sample_r_full_event_fresh_fiber_card_le
    x Fin.succ base a ha hscale hM hdiv B₂ hB₂ target
  have hsubset : ∀ u, Event u → FullEvent u := by
    intro u hevent i
    have hinv' : pivotInv * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first (update u) 0 0 = 1 := by
      simpa [update, giraudinResidueMatrix_apply, giraudinSampleDigits] using hinv
    have hfixed := giraudin_actual_minor_event_fixes_expansions
      x ((p : ℤ) * B₂) first (update u) pivotInv hinv' hevent
    have htargets := giraudin_rank_one_target_rest_independent (q := p ^ K)
      x ((p : ℤ) * B₂) first (update u) base i
    have htarget :
        (pivotInv * giraudinResidueMatrix (q := p ^ K) x
          ((p : ℤ) * B₂) first (update u) 2 0) *
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
            first (update u) 0 i.succ = targetZ i := by
      have hfst := congrArg Prod.fst htargets
      have hsnd := congrArg Prod.snd htargets
      change giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first (update u) 2 0 =
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first base 2 0 at hfst
      change giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first (update u) 0 i.succ =
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first base 0 i.succ at hsnd
      rw [hfst, hsnd]
    have hmod := int_modEq_zmod_val
      (pow_ne_zero K (Fact.out : Nat.Prime p).ne_zero)
      (∑ v ∈ Finset.range 1260,
        giraudinSampleDigits x (giraudinJoinFirst first (update u))
          2 i.succ v * ((p : ℤ) * B₂)^v)
      (targetZ i) (by
        have hcast :
            ((∑ v ∈ Finset.range 1260,
              giraudinSampleDigits x (giraudinJoinFirst first (update u))
                2 i.succ v * ((p : ℤ) * B₂)^v : ℤ) : ZMod (p ^ K)) =
              (pivotInv * giraudinResidueMatrix (q := p ^ K) x
                ((p : ℤ) * B₂) first (update u) 2 0) *
                giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
                  first (update u) 0 i.succ := hfixed i
        exact hcast.trans htarget)
    have hexp :
        (∑ v ∈ Finset.range 1260,
          giraudinSampleDigits x (giraudinJoinFirst first (update u))
            2 i.succ v * ((p : ℤ) * B₂)^v) =
        ∑ v ∈ Finset.range 1260,
          sourceThirdDigit x i.succ v
            (if hv : v < 1260 then update u i ⟨v, hv⟩ else ⟨0, hM⟩) *
            ((p : ℤ) * B₂)^v := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [giraudinSampleDigits, giraudinJoinFirst, Finset.mem_range.mp hv]
    have hmod' :
        (∑ v ∈ Finset.range 1260,
          sourceThirdDigit x i.succ v
            (if hv : v < 1260 then update u i ⟨v, hv⟩ else ⟨0, hM⟩) *
            ((p : ℤ) * B₂)^v) ≡ (targetZ i).val [ZMOD (p : ℤ)^K] := by
      rw [← hexp]
      exact hmod
    simpa [target, targetZ] using hmod'
  let f : {u : Fin 2 → Fin M // Event u} →
      {u : Fin 2 → Fin M // FullEvent u} := fun z =>
    ⟨z.val, hsubset z.val z.property⟩
  have hf : Function.Injective f := by
    intro z w h
    have hval := congrArg (fun t : {u : Fin 2 → Fin M // FullEvent u} => t.val) h
    exact Subtype.ext hval
  have hcalc : Fintype.card {u : Fin 2 → Fin M // Event u} ≤ (M / p)^2 := by
    calc
      Fintype.card {u : Fin 2 → Fin M // Event u} ≤
          Fintype.card {u : Fin 2 → Fin M // FullEvent u} :=
        Fintype.card_le_of_injective f hf
      _ ≤ (M / p)^2 := by simpa [FullEvent, update] using hcard
  simpa [Event, update] using hcalc

/-- Normalize a two-digit conditional fiber bound by the full independent
sample space. When `p ∣ M`, a fiber of size at most `(M/p)^2` has probability
at most `p⁻²`. This is the rational form of the single-position loss used in
the source-prime phase. -/
theorem probability_le_inv_prime_sq_of_card_le
    (p M : ℕ) (hp : 0 < p) (hM : 0 < M) (hdiv : p ∣ M)
    (α : Type*) [Fintype α]
    (hcard : Fintype.card α ≤ (M / p)^2) :
    (Fintype.card α : ℚ) / (M : ℚ)^2 ≤ (1 / (p : ℚ))^2 := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hMpos : (0 : ℚ) < M := by exact_mod_cast hM
  have hquot : ((M / p : ℕ) : ℚ) * p = M := by
    have hnat : p * (M / p) = M := Nat.mul_div_cancel' hdiv
    have hnat' : (M / p) * p = M := by simpa [Nat.mul_comm] using hnat
    exact_mod_cast hnat'
  have hquot_ne : ((M / p : ℕ) : ℚ) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hquot
    exact hMpos.ne' hquot.symm
  have hcardQ : (Fintype.card α : ℚ) ≤ ((M / p : ℕ) : ℚ)^2 := by
    exact_mod_cast hcard
  calc
    (Fintype.card α : ℚ) / (M : ℚ)^2 ≤
        ((M / p : ℕ) : ℚ)^2 / (M : ℚ)^2 :=
      div_le_div_of_nonneg_right hcardQ (sq_nonneg (M : ℚ))
    _ = (1 / (p : ℚ))^2 := by
      rw [← hquot]
      field_simp [hpQ.ne', hquot_ne]

set_option maxRecDepth 10000 in
/-- A single actual source-prime minor event loses a factor `(M/p)^2`
when counted over the entire two-column sample, after conditioning on every
other digit. This is the one-position global count obtained by integrating
the verified conditional fiber estimate. -/
theorem giraudin_actual_source_event_one_position_global_card_le
    {p M K a : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (pivotInv : ZMod (p ^ K))
    (hM : 0 < M) (ha : a < 1260) (hscale : a + 2 ≤ K)
    (hdiv : p ∣ M) (hB₂ : ¬ p ∣ B₂)
    (hinv : pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1) :
    let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      ∀ r s u v, r ≠ s → u ≠ v →
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r u *
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s v =
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r v *
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s u;
    Fintype.card {rest : Fin 2 → Fin 1260 → Fin M // Event rest} ≤
      (M ^ 1259)^2 * (M / p)^2 := by
  classical
  let pos : Fin 1260 := ⟨a, ha⟩
  let β := Fin 2 → {v : Fin 1260 // v ≠ pos} → Fin M
  let splitRest := giraudin_split_rest_at_position M pos
  let split := splitRest.trans (Equiv.prodComm _ _)
  let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r u *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s v =
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r v *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s u
  let Fiber (b : β) := {u : Fin 2 → Fin M // Event (split.symm (b, u))}
  letI : DecidablePred Event := inferInstance
  have hlocal : ∀ b, Fintype.card (Fiber b) ≤ (M / p)^2 := by
    intro b
    let base : Fin 2 → Fin 1260 → Fin M := splitRest.symm ((fun _ => ⟨0, hM⟩), b)
    have hinvBase : pivotInv * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first base 0 0 = 1 := by
      rw [giraudin_pivot_entry_independent_rest x ((p : ℤ) * B₂)
        first base (fun _ _ => ⟨0, hM⟩)]
      exact hinv
    have hcard := giraudin_actual_source_event_fresh_fiber_card_le
      x B₂ first base pivotInv hM ha hscale hdiv hB₂ hinvBase
    have hupdate (u : Fin 2 → Fin M) :
        (fun i v => if v.val = a then u i else base i v) = splitRest.symm (u, b) := by
      funext i v
      by_cases hv : v = pos
      · subst v
        simp [pos, base, splitRest, giraudin_split_rest_at_position]
      · have hv' : v.val ≠ a := by
          intro hvval
          apply hv
          apply Fin.ext
          simpa [pos] using hvval
        have hnotpos : v ≠ pos := by
          intro h
          apply hv'
          simpa [pos] using congrArg Fin.val h
        simp [pos, base, splitRest, giraudin_split_rest_at_position, hnotpos, hv']
    simpa [Fiber, Event, split, Equiv.prodComm, hupdate] using hcard
  have hcount := card_subtype_le_card_base_mul_of_equiv_fibers
    split Event ((M / p)^2) hlocal
  have hbase : Fintype.card β = (M ^ 1259)^2 := by
    simp [β]
  change Fintype.card {rest : Fin 2 → Fin 1260 → Fin M // Event rest} ≤
    (M ^ 1259)^2 * (M / p)^2
  calc
    _ ≤ Fintype.card β * (M / p)^2 := hcount
    _ = (M ^ 1259)^2 * (M / p)^2 := by rw [hbase]

/-- In the uniform two-digit sample space, the conditional probability of the
actual source-prime all-minors event at a fixed fresh position is at most
`p⁻²`. This combines the event-specific fiber theorem with rational
normalization, without replacing the matrix event by an abstract predicate. -/
theorem giraudin_actual_source_event_fresh_fiber_probability_le
    {p M K a : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (base : Fin 2 → Fin 1260 → Fin M)
    (pivotInv : ZMod (p ^ K)) (hM : 0 < M) (ha : a < 1260)
    (hscale : a + 2 ≤ K) (hdiv : p ∣ M) (hB₂ : ¬ p ∣ B₂)
    (hinv : pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first base 0 0 = 1) :
    let update : (Fin 2 → Fin M) → Fin 2 → Fin 1260 → Fin M := fun u i v =>
      if v.val = a then u i else base i v
    let Event : (Fin 2 → Fin M) → Prop := fun u =>
      ∀ r s u₁ v₁, r ≠ s → u₁ ≠ v₁ →
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first
          (update u) r u₁ *
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first
            (update u) s v₁ =
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first
          (update u) r v₁ *
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first
            (update u) s u₁;
    (Fintype.card {u : Fin 2 → Fin M // Event u} : ℚ) /
        (M : ℚ)^2 ≤ (1 / (p : ℚ))^2 := by
  classical
  have hcard := giraudin_actual_source_event_fresh_fiber_card_le
    x B₂ first base pivotInv hM ha hscale hdiv hB₂ hinv
  exact probability_le_inv_prime_sq_of_card_le p M
    (Nat.Prime.pos (Fact.out : Nat.Prime p)) hM hdiv _ hcard

set_option maxRecDepth 10000 in
/-- Normalize the one-position global source-prime count by the full
`M^2520` two-column sample space. This turns the fixed-first-column global
cardinality estimate into an unconditional probability loss of `p⁻²` over
all row-three digits. -/
theorem giraudin_actual_source_event_one_position_global_probability_le
    {p M K a : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (pivotInv : ZMod (p ^ K))
    (hM : 0 < M) (ha : a < 1260) (hscale : a + 2 ≤ K)
    (hdiv : p ∣ M) (hB₂ : ¬ p ∣ B₂)
    (hinv : pivotInv * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1) :
    let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      ∀ r s u v, r ≠ s → u ≠ v →
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r u *
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s v =
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r v *
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s u;
    (Fintype.card {rest : Fin 2 → Fin 1260 → Fin M // Event rest} : ℚ) /
        (M : ℚ) ^ (2 * 1260) ≤ (1 / (p : ℚ)) ^ 2 := by
  classical
  let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r u *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s v =
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r v *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s u
  have hcard := giraudin_actual_source_event_one_position_global_card_le
    x B₂ first pivotInv hM ha hscale hdiv hB₂ hinv
  have hcountQ :
      (Fintype.card {rest : Fin 2 → Fin 1260 → Fin M //
        (∀ r s u v, r ≠ s → u ≠ v →
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r u *
            giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s v =
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r v *
            giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s u)} : ℚ) ≤
        ((M : ℚ) ^ 1259)^2 * ((M / p : ℕ) : ℚ)^2 := by
    exact_mod_cast hcard
  have hMpos : (0 : ℚ) < M := by exact_mod_cast hM
  have hpQ : (0 : ℚ) < p := by exact_mod_cast (Nat.Prime.pos (Fact.out : Nat.Prime p))
  have hdivcast : ((M / p : ℕ) : ℚ) = (M : ℚ) / p :=
    Nat.cast_div hdiv (by exact_mod_cast (Nat.Prime.ne_zero (Fact.out : Nat.Prime p)) )
  have hden : (0 : ℚ) < (M : ℚ) ^ (2 * 1260) := pow_pos hMpos _
  change (Fintype.card {rest : Fin 2 → Fin 1260 → Fin M // Event rest} : ℚ) /
      (M : ℚ) ^ (2 * 1260) ≤ (1 / (p : ℚ)) ^ 2
  rw [div_le_iff₀ hden]
  calc
    (Fintype.card {rest : Fin 2 → Fin 1260 → Fin M // Event rest} : ℚ) ≤
        ((M : ℚ) ^ 1259)^2 * ((M / p : ℕ) : ℚ)^2 := hcountQ
    _ = ((1 / (p : ℚ)) ^ 2) * (M : ℚ) ^ (2 * 1260) := by
      rw [hdivcast]
      field_simp [hpQ.ne']

set_option maxRecDepth 10000 in
/-- Average the fixed-first-column source-prime count over all three sampled
columns. The per-first-column pivot condition allows the one-position
`p⁻²` loss to be carried over the complete digit sample. -/
theorem giraudin_actual_source_event_three_column_card_le
    {p M K a : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (hM : 0 < M) (ha : a < 1260) (hscale : a + 2 ≤ K)
    (hdiv : p ∣ M) (hB₂ : ¬ p ∣ B₂)
    (pivot : ∀ first : Fin 1260 → Fin M,
      ∃ pivotInv : ZMod (p ^ K),
        pivotInv * giraudinResidueMatrix (q := p ^ K) x
          ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
      ∀ r s v w, r ≠ s → v ≠ w →
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          (u 0) (fun i t => u i.succ t) r v *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          (u 0) (fun i t => u i.succ t) s w =
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          (u 0) (fun i t => u i.succ t) r w *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          (u 0) (fun i t => u i.succ t) s v;
    letI : DecidablePred Event := Classical.decPred _
    Fintype.card {u : Fin 3 → Fin 1260 → Fin M // Event u} ≤
      M ^ 1260 * ((M ^ 1259)^2 * (M / p)^2) := by
  classical
  let split := giraudin_split_first M
  let β := Fin 1260 → Fin M
  let γ := Fin 2 → Fin 1260 → Fin M
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
    ∀ r s v w, r ≠ s → v ≠ w →
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        (u 0) (fun i t => u i.succ t) r v *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        (u 0) (fun i t => u i.succ t) s w =
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        (u 0) (fun i t => u i.succ t) r w *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        (u 0) (fun i t => u i.succ t) s v
  let Fiber (first : β) := {rest : γ // Event (split.symm (first, rest))}
  letI : DecidablePred Event := Classical.decPred _
  have hfiber : ∀ first, Fintype.card (Fiber first) ≤
      (M ^ 1259)^2 * (M / p)^2 := by
    intro first
    obtain ⟨pivotInv, hinv⟩ := pivot first
    have h := giraudin_actual_source_event_one_position_global_card_le
      x B₂ first pivotInv hM ha hscale hdiv hB₂ hinv
    simpa [Fiber, Event, split, giraudin_split_first,
      giraudinJoinFirst_of_split] using h
  have hcount := card_subtype_le_card_base_mul_of_equiv_fibers
    split Event ((M ^ 1259)^2 * (M / p)^2) hfiber
  have hbase : Fintype.card β = M ^ 1260 := by simp [β]
  have hresult : Fintype.card {u : Fin 3 → Fin 1260 → Fin M // Event u} ≤
      M ^ 1260 * ((M ^ 1259)^2 * (M / p)^2) := by
    calc
      _ ≤ Fintype.card β * ((M ^ 1259)^2 * (M / p)^2) := hcount
      _ = M ^ 1260 * ((M ^ 1259)^2 * (M / p)^2) := by rw [hbase]
  simpa [Event] using hresult

set_option maxRecDepth 10000 in
/-- After averaging over all three independent columns, the actual
source-prime all-minors event at one fixed fresh position has probability at
most `p⁻²`. -/
theorem giraudin_actual_source_event_three_column_probability_le
    {p M K a : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (hM : 0 < M) (ha : a < 1260) (hscale : a + 2 ≤ K)
    (hdiv : p ∣ M) (hB₂ : ¬ p ∣ B₂)
    (pivot : ∀ first : Fin 1260 → Fin M,
      ∃ pivotInv : ZMod (p ^ K),
        pivotInv * giraudinResidueMatrix (q := p ^ K) x
          ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
      ∀ r s v w, r ≠ s → v ≠ w →
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          (u 0) (fun i t => u i.succ t) r v *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          (u 0) (fun i t => u i.succ t) s w =
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          (u 0) (fun i t => u i.succ t) r w *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          (u 0) (fun i t => u i.succ t) s v;
    (Fintype.card {u : Fin 3 → Fin 1260 → Fin M // Event u} : ℚ) /
      (M : ℚ) ^ (3 * 1260) ≤ (1 / (p : ℚ)) ^ 2 := by
  classical
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
    ∀ r s v w, r ≠ s → v ≠ w →
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        (u 0) (fun i t => u i.succ t) r v *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        (u 0) (fun i t => u i.succ t) s w =
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        (u 0) (fun i t => u i.succ t) r w *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        (u 0) (fun i t => u i.succ t) s v
  have hcard := giraudin_actual_source_event_three_column_card_le
    x B₂ hM ha hscale hdiv hB₂ pivot
  have hcountNat : Fintype.card {u : Fin 3 → Fin 1260 → Fin M // Event u} ≤
      M ^ 1260 * (M ^ 1259)^2 * (M / p)^2 := by
    simpa [Event, Nat.mul_assoc] using hcard
  have hcountQ :
      (Fintype.card {u : Fin 3 → Fin 1260 → Fin M // Event u} : ℚ) ≤
        (M : ℚ) ^ 1260 * ((M : ℚ) ^ 1259)^2 *
          ((M / p : ℕ) : ℚ)^2 := by
    exact_mod_cast hcountNat
  have hMpos : (0 : ℚ) < M := by exact_mod_cast hM
  have hpQ : (0 : ℚ) < p := by exact_mod_cast (Nat.Prime.pos (Fact.out : Nat.Prime p))
  have hdivcast : ((M / p : ℕ) : ℚ) = (M : ℚ) / p :=
    Nat.cast_div hdiv (by exact_mod_cast (Nat.Prime.ne_zero (Fact.out : Nat.Prime p)))
  have hden : (0 : ℚ) < (M : ℚ) ^ (3 * 1260) := pow_pos hMpos _
  have hresult : (Fintype.card {u : Fin 3 → Fin 1260 → Fin M // Event u} : ℚ) /
      (M : ℚ) ^ (3 * 1260) ≤ (1 / (p : ℚ)) ^ 2 := by
    rw [div_le_iff₀ hden]
    calc
      (Fintype.card {u : Fin 3 → Fin 1260 → Fin M // Event u} : ℚ) ≤
          (M : ℚ) ^ 1260 * ((M : ℚ) ^ 1259)^2 *
            ((M / p : ℕ) : ℚ)^2 := hcountQ
      _ = ((1 / (p : ℚ)) ^ 2) * (M : ℚ) ^ (3 * 1260) := by
        rw [hdivcast]
        field_simp [hpQ.ne']
  simpa [Event] using hresult

set_option maxRecDepth 10000 in
/-- The concrete auxiliary-prime-power all-minors event is exactly a family
of integer minor divisibilities. This transports the sampled evaluation
matrix's modular cross-product identities back to the integer determinants
used to define the Giraudin Smith-minor valuations. -/
theorem giraudin_auxiliary_event_minor_dvd
    {p M q : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (hevent : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := q) x B first rest r u *
        giraudinResidueMatrix (q := q) x B first rest s v =
      giraudinResidueMatrix (q := q) x B first rest r v *
        giraudinResidueMatrix (q := q) x B first rest s u) :
    ∀ r s u v, r ≠ s → u ≠ v →
      (q : ℤ) ∣ (integerDigitEvaluationMatrix 1260 B
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) r u *
        integerDigitEvaluationMatrix 1260 B
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) s v -
        integerDigitEvaluationMatrix 1260 B
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) r v *
        integerDigitEvaluationMatrix 1260 B
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) s u) := by
  intro r s u v hrs huv
  have heq := hevent r s u v hrs huv
  let A := integerDigitEvaluationMatrix 1260 B
    (giraudinSampleDigits x (giraudinJoinFirst first rest))
  have heq' : (A r u : ZMod q) * (A s v : ZMod q) =
      (A r v : ZMod q) * (A s u : ZMod q) := by
    simpa [A, giraudinResidueMatrix_apply, integerDigitEvaluationMatrix,
      integerDigitPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      using heq
  have hzero : ((A r u * A s v - A r v * A s u : ℤ) : ZMod q) = 0 := by
    simp only [Int.cast_sub, Int.cast_mul]
    exact sub_eq_zero.mpr heq'
  change (q : ℤ) ∣ (A r u * A s v - A r v * A s u)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero

set_option maxRecDepth 10000 in
/-- Conversely, divisibility of every integer evaluation minor by the
auxiliary modulus gives the all-minors event in the residue matrix. Together
with `giraudin_auxiliary_event_minor_dvd`, this identifies the concrete event
exactly with the integer Smith-minor divisibility conditions. -/
theorem giraudin_auxiliary_event_of_minor_dvd
    {p M q : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M)
    (hdiv : ∀ r s u v, r ≠ s → u ≠ v →
      (q : ℤ) ∣ (integerDigitEvaluationMatrix 1260 B
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) r u *
        integerDigitEvaluationMatrix 1260 B
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) s v -
        integerDigitEvaluationMatrix 1260 B
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) r v *
        integerDigitEvaluationMatrix 1260 B
          (giraudinSampleDigits x (giraudinJoinFirst first rest)) s u)) :
    ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := q) x B first rest r u *
        giraudinResidueMatrix (q := q) x B first rest s v =
      giraudinResidueMatrix (q := q) x B first rest r v *
        giraudinResidueMatrix (q := q) x B first rest s u := by
  intro r s u v hrs huv
  let A := integerDigitEvaluationMatrix 1260 B
    (giraudinSampleDigits x (giraudinJoinFirst first rest))
  have hzero : ((A r u * A s v - A r v * A s u : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hdiv r s u v hrs huv)
  have hcast : (A r u : ZMod q) * (A s v : ZMod q) =
      (A r v : ZMod q) * (A s u : ZMod q) := by
    exact sub_eq_zero.mp (by simpa only [Int.cast_sub, Int.cast_mul] using hzero)
  simpa [A, giraudinResidueMatrix_apply, integerDigitEvaluationMatrix,
    integerDigitPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    using hcast

/-- A residue nonzero modulo a prime remains a unit modulo every positive
power of that prime. This is the unit-lifting step needed for the conditioned
pivot in the auxiliary-prime digit count. -/
theorem zmod_unit_of_cast_prime_ne_zero {q j : ℕ} [Fact q.Prime]
    (hj : 0 < j) (a : ZMod (q ^ j))
    (ha : (a.cast : ZMod q) ≠ 0) : IsUnit a := by
  rw [← ZMod.natCast_zmod_val a]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow
    (Fact.out : Nat.Prime q) hj).2
  intro hdiv
  have hz : (a.val : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdiv
  have hcast : (a.cast : ZMod q) = (a.val : ZMod q) := ZMod.cast_eq_val a
  exact ha (hcast.trans hz)

set_option maxRecDepth 10000 in
/-- Modulo the auxiliary prime, the sampled upper-left evaluation entry is
its positive constant coefficient: every higher digit term vanishes because
the evaluation base is divisible by the auxiliary prime. -/
theorem giraudin_pivot_mod_aux_prime
    {p q M : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (hM : 0 < M) :
    giraudinResidueMatrix (q := q) x ((p : ℤ) * (q : ℤ)) first
      (fun _ _ => ⟨0, hM⟩) 0 0 =
      (positiveSourceDigits x 0 0 0 : ZMod q) := by
  rw [giraudinResidueMatrix_apply]
  simp only [Int.cast_sum]
  have hbase : (((p : ℤ) * (q : ℤ)) : ZMod q) = 0 := by
    simp
  rw [Finset.sum_eq_single 0]
  · simp [giraudinSampleDigits]
  · intro v hv hne
    have hvpos : 0 < v := Nat.pos_of_ne_zero hne
    simp only [Int.cast_mul, Int.cast_pow, hbase,
      zero_pow (Nat.ne_of_gt hvpos), mul_zero]
  · simp

/-- The upper-left sampled entry is nonzero modulo the auxiliary prime when
that prime exceeds the source prime: it is the positive constant coefficient,
which lies strictly between zero and `p`. -/
theorem giraudin_pivot_ne_zero_aux_prime
    {p q M : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (hM : 0 < M) (hpq : p < q) :
    giraudinResidueMatrix (q := q) x ((p : ℤ) * (q : ℤ)) first
      (fun _ _ => ⟨0, hM⟩) 0 0 ≠ 0 := by
  rw [giraudin_pivot_mod_aux_prime]
  have hpos := positiveSourceDigits_pos x 0 0 0
  have hbound := positiveSourceDigits_abs_le x 0 0 0
  have hle : positiveSourceDigits x 0 0 0 ≤ (p : ℤ) := by
    have habs := abs_of_pos hpos
    rw [habs] at hbound
    exact hbound
  intro hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨k, hk⟩ := hz
  have hpqZ : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  rcases lt_trichotomy k 0 with hkneg | hkeq | hkpos
  · nlinarith
  · subst k
    simp at hk
    linarith
  · have hkone : 1 ≤ k := by omega
    nlinarith

/-- The auxiliary-prime pivot is compatible with reduction from `q^j` to
`q`, since both entries are casts of the same integer evaluation. -/
theorem giraudin_pivot_cast_aux_prime
    {p q M j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (hM : 0 < M) (hj : 0 < j) :
    ZMod.castHom (show q ∣ q ^ j from dvd_pow_self q (Nat.ne_zero_of_lt hj))
      (ZMod q)
      (giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first
        (fun _ _ => ⟨0, hM⟩) 0 0) =
      giraudinResidueMatrix (q := q) x ((p : ℤ) * (q : ℤ)) first
        (fun _ _ => ⟨0, hM⟩) 0 0 := by
  rw [giraudinResidueMatrix_apply, giraudinResidueMatrix_apply]
  simp only [map_intCast]

/-- The conditioned pivot is a unit modulo every positive power of `q`:
its reduction modulo `q` is the positive constant source coefficient. -/
theorem giraudin_auxiliary_pivot_isUnit
    {p q M j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (hM : 0 < M) (hj : 0 < j) (hpq : p < q) :
    IsUnit (giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first
      (fun _ _ => ⟨0, hM⟩) 0 0) := by
  let a := giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first
    (fun _ _ => ⟨0, hM⟩) 0 0
  have hcast : ZMod.castHom
      (show q ∣ q ^ j from dvd_pow_self q (Nat.ne_zero_of_lt hj)) (ZMod q) a ≠ 0 := by
    rw [show a = giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first
      (fun _ _ => ⟨0, hM⟩) 0 0 from rfl,
      giraudin_pivot_cast_aux_prime x first hM hj]
    exact giraudin_pivot_ne_zero_aux_prime x first hM hpq
  have ha : (a.cast : ZMod q) ≠ 0 := by
    simpa only [ZMod.castHom_apply] using hcast
  exact zmod_unit_of_cast_prime_ne_zero hj a ha

/-- Modulo the source prime, the upper-left sampled entry is its positive
zero-position source coefficient. -/
theorem giraudin_pivot_mod_source_prime
    {p M B₂ : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (j : Fin 3) (hM : 0 < M) :
    giraudinResidueMatrix (q := p) x ((p : ℤ) * (B₂ : ℤ)) first
      (fun _ _ => ⟨0, hM⟩) 0 j =
      (positiveSourceDigits x 0 j 0 : ZMod p) := by
  rw [giraudinResidueMatrix_apply]
  simp only [Int.cast_sum]
  have hbase : (((p : ℤ) * (B₂ : ℤ)) : ZMod p) = 0 := by simp
  rw [Finset.sum_eq_single 0]
  · simp [giraudinSampleDigits]
  · intro v hv hne
    have hvpos : 0 < v := Nat.pos_of_ne_zero hne
    simp only [Int.cast_mul, Int.cast_pow, hbase,
      zero_pow (Nat.ne_of_gt hvpos), mul_zero]
  · simp

/-- Reduction of the sampled upper-left entry modulo `p` commutes with the
canonical reduction from `p^K`, for the source-prime evaluation base. -/
theorem giraudin_pivot_cast_source_prime
    {p M K B₂ : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (j : Fin 3) (hM : 0 < M) (hK : 0 < K) :
    ZMod.castHom (show p ∣ p ^ K from dvd_pow_self p (Nat.ne_zero_of_lt hK))
      (ZMod p)
      (giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * (B₂ : ℤ)) first
        (fun _ _ => ⟨0, hM⟩) 0 j) =
      giraudinResidueMatrix (q := p) x ((p : ℤ) * (B₂ : ℤ)) first
        (fun _ _ => ⟨0, hM⟩) 0 j := by
  rw [giraudinResidueMatrix_apply, giraudinResidueMatrix_apply]
  simp only [map_intCast]

/-- If the first source label is nonzero, the upper-left pivot of the
actual sampled matrix is a unit modulo every positive power of the source
prime. -/
theorem giraudin_source_pivot_isUnit
    {p M K B₂ : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M) (j : Fin 3)
    (hM : 0 < M) (hK : 0 < K) (hx : x j ≠ 0) :
    IsUnit (giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * (B₂ : ℤ)) first
      (fun _ _ => ⟨0, hM⟩) 0 j) := by
  let a := giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * (B₂ : ℤ)) first
    (fun _ _ => ⟨0, hM⟩) 0 j
  have hcast : ZMod.castHom
      (show p ∣ p ^ K from dvd_pow_self p (Nat.ne_zero_of_lt hK)) (ZMod p) a ≠ 0 := by
    rw [show a = giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * (B₂ : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 j from rfl,
      giraudin_pivot_cast_source_prime x first j hM hK,
      giraudin_pivot_mod_source_prime x first j hM]
    exact positiveSourceDigits_pivot_coeff_ne_zero x j hx
  have ha : (a.cast : ZMod p) ≠ 0 := by
    simpa only [ZMod.castHom_apply] using hcast
  exact zmod_unit_of_cast_prime_ne_zero hK a ha

/-- If the first source label is nonzero, both the source-prime and
auxiliary-prime upper-left pivots are units for every conditioned first
column. Thus the mixed conditioned-fiber estimate can be applied without
separate pivot assumptions in this case. -/
theorem giraudin_source_auxiliary_pivots_for_nonzero_first
    {p q M K j B₂ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) (hK : 0 < K)
    (hj : 0 < j) (hpq : p < q) (hx : x 0 ≠ 0) :
    ∀ first : Fin 1260 → Fin M,
      ∃ pivotInvP : ZMod (p ^ K),
        pivotInvP * giraudinResidueMatrix (q := p ^ K) x
          ((p : ℤ) * (B₂ : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1 ∧
      ∃ pivotInvQ : ZMod (q ^ j),
        pivotInvQ * giraudinResidueMatrix (q := q ^ j) x
          ((p : ℤ) * (q : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1 := by
  intro first
  obtain ⟨pivotInvP, hinvP⟩ :=
    (giraudin_source_pivot_isUnit (B₂ := B₂) x first 0 hM hK hx).exists_left_inv
  obtain ⟨pivotInvQ, hinvQ⟩ :=
    (giraudin_auxiliary_pivot_isUnit x first hM hj hpq).exists_left_inv
  exact ⟨pivotInvP, hinvP, pivotInvQ, hinvQ⟩

/-- Any two distinct source labels determine a column whose actual sampled
upper-row entry is a unit modulo the source-prime power. -/
theorem exists_giraudin_source_pivot_isUnit
    {p M K B₂ : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (hM : 0 < M) (hK : 0 < K) (h01 : x 0 ≠ x 1) :
    ∃ j : Fin 3, IsUnit (giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * (B₂ : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 j) := by
  obtain ⟨j, hj⟩ := exists_nonzero_source_pivot_column x h01
  have hxj : x j ≠ 0 := by
    intro hxzero
    apply hj
    rw [positiveSourceDigits_pivot_coeff]
    simp [hxzero]
  exact ⟨j, giraudin_source_pivot_isUnit x first j hM hK hxj⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- The fixed-first-column estimate extends to any pair of distinct source
labels: relabel the full three-column sample space so a nonzero source label
is first, apply the fixed-pivot count, and transfer the global event count
back by the simultaneous column symmetry. -/
theorem giraudin_actual_source_event_three_column_card_le_of_distinct
    {p M K a : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (hM : 0 < M) (ha : a < 1260) (hscale : a + 2 ≤ K)
    (hdiv : p ∣ M) (hB₂ : ¬ p ∣ B₂) (h01 : x 0 ≠ x 1) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop :=
      giraudinActualEvent (K := K) x ((p : ℤ) * B₂)
    letI : DecidablePred Event := Classical.decPred _
    Fintype.card {u // Event u} ≤ M ^ 1260 * ((M ^ 1259)^2 * (M / p)^2) := by
  classical
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop :=
    giraudinActualEvent (K := K) x ((p : ℤ) * B₂)
  letI : DecidablePred Event := Classical.decPred _
  obtain ⟨j, hj⟩ := exists_nonzero_source_pivot_column x h01
  have hxj : x j ≠ 0 := by
    intro hxzero
    apply hj
    rw [positiveSourceDigits_pivot_coeff]
    simp [hxzero]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 j
  let x' : Fin 3 → GaloisField p 3 := fun k => x (σ k)
  have hs : σ 0 = j := by
    by_cases hj0 : j = 0
    · subst j
      simp [σ]
    · simp [σ]
  have hx' : x' 0 ≠ 0 := by
    dsimp [x']
    rw [hs]
    exact hxj
  have hpivot : ∀ first : Fin 1260 → Fin M,
      ∃ pivotInv : ZMod (p ^ K),
        pivotInv * giraudinResidueMatrix (q := p ^ K) x'
          ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1 := by
    intro first
    have hu := giraudin_source_pivot_isUnit (p := p) (M := M) (K := K)
      (B₂ := B₂) x' first 0 hM (by omega) hx'
    obtain ⟨u, huval⟩ := hu
    refine ⟨↑(u⁻¹), ?_⟩
    rw [← huval]
    simp
  have hbound := giraudin_actual_source_event_three_column_card_le
    (x := x') B₂ hM ha hscale hdiv hB₂ hpivot
  have hcard := giraudin_actual_event_card_relabel_columns
    (M := M) (K := K) σ x ((p : ℤ) * B₂)
  have hEq : Fintype.card {u : Fin 3 → Fin 1260 → Fin M //
        giraudinActualEvent (K := K) x ((p : ℤ) * B₂) u} =
      Fintype.card {u : Fin 3 → Fin 1260 → Fin M //
        giraudinActualEvent (K := K) x' ((p : ℤ) * B₂) u} := by
    simpa [x'] using hcard
  change Fintype.card {u : Fin 3 → Fin 1260 → Fin M //
    giraudinActualEvent (K := K) x ((p : ℤ) * B₂) u} ≤ _
  rw [hEq]
  exact hbound

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- The arbitrary-pivot one-position count, normalized by the full sample
space, gives the same `p⁻²` probability estimate as the fixed-pivot case. -/
theorem giraudin_actual_source_event_three_column_probability_le_of_distinct
    {p M K a : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (hM : 0 < M) (ha : a < 1260) (hscale : a + 2 ≤ K)
    (hdiv : p ∣ M) (hB₂ : ¬ p ∣ B₂) (h01 : x 0 ≠ x 1) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop :=
      giraudinActualEvent (K := K) x ((p : ℤ) * B₂)
    letI : DecidablePred Event := Classical.decPred _
    (Fintype.card {u // Event u} : ℚ) / (M : ℚ) ^ (3 * 1260) ≤
      (1 / (p : ℚ)) ^ 2 := by
  classical
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop :=
    giraudinActualEvent (K := K) x ((p : ℤ) * B₂)
  letI : DecidablePred Event := Classical.decPred _
  have hcard := giraudin_actual_source_event_three_column_card_le_of_distinct
    x B₂ hM ha hscale hdiv hB₂ h01
  have hcountNat : Fintype.card {u // Event u} ≤
      M ^ 1260 * (M ^ 1259)^2 * (M / p)^2 := by
    simpa [Event, Nat.mul_assoc] using hcard
  have hcountQ :
      (Fintype.card {u // Event u} : ℚ) ≤
        (M : ℚ) ^ 1260 * ((M : ℚ) ^ 1259)^2 *
          ((M / p : ℕ) : ℚ)^2 := by
    exact_mod_cast hcountNat
  have hMpos : (0 : ℚ) < M := by exact_mod_cast hM
  have hpQ : (0 : ℚ) < p := by exact_mod_cast (Nat.Prime.pos (Fact.out : Nat.Prime p))
  have hdivcast : ((M / p : ℕ) : ℚ) = (M : ℚ) / p :=
    Nat.cast_div hdiv (by exact_mod_cast (Nat.Prime.ne_zero (Fact.out : Nat.Prime p)))
  have hden : (0 : ℚ) < (M : ℚ) ^ (3 * 1260) := pow_pos hMpos _
  have hresult : (Fintype.card {u // Event u} : ℚ) /
      (M : ℚ) ^ (3 * 1260) ≤ (1 / (p : ℚ)) ^ 2 := by
    rw [div_le_iff₀ hden]
    calc
      (Fintype.card {u // Event u} : ℚ) ≤
          (M : ℚ) ^ 1260 * ((M : ℚ) ^ 1259)^2 *
            ((M / p : ℕ) : ℚ)^2 := hcountQ
      _ = ((1 / (p : ℚ)) ^ 2) * (M : ℚ) ^ (3 * 1260) := by
        rw [hdivcast]
        field_simp [hpQ.ne']
  simpa [Event] using hresult

set_option maxRecDepth 10000 in
/-- Every all-minors event for a fixed first column gives the same
auxiliary-prime expansion residue in each of the two remaining entries. This
is the explicit algebraic bridge from the actual matrix event to its
history-by-history prefix constraints. -/
theorem giraudin_auxiliary_minor_event_fixes_expansions
    {p q M j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (hM : 0 < M) (pivotInv : ZMod (q ^ j))
    (hinv : pivotInv * giraudinResidueMatrix (q := q ^ j) x
      ((p : ℤ) * (q : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (rest : Fin 2 → Fin 1260 → Fin M)
    (hevent : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest r u *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest s v =
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest r v *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest s u) :
    ∀ i : Fin 2,
      ((∑ v ∈ Finset.range 1260,
        sourceThirdDigit x i.succ v
          (if hv : v < 1260 then rest i ⟨v, hv⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * q) ^ v : ℤ) : ZMod (q ^ j)) =
        (pivotInv * giraudinResidueMatrix (q := q ^ j) x
          ((p : ℤ) * (q : ℤ)) first (fun _ _ => ⟨0, hM⟩) 2 0) *
          giraudinResidueMatrix (q := q ^ j) x
            ((p : ℤ) * (q : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 i.succ := by
  let rest₀ : Fin 2 → Fin 1260 → Fin M := fun _ _ => ⟨0, hM⟩
  let C : (Fin 2 → Fin 1260 → Fin M) →
      Matrix (Fin 3) (Fin 3) (ZMod (q ^ j)) := fun digits =>
    giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first digits
  let expansion : (Fin 2 → Fin 1260 → Fin M) → Fin 2 → ℤ := fun digits i =>
    ∑ v ∈ Finset.range 1260,
      sourceThirdDigit x i.succ v
        (if hv : v < 1260 then digits i ⟨v, hv⟩ else ⟨0, hM⟩) *
        ((p : ℤ) * q) ^ v
  have hpivot : C rest 0 0 = C rest₀ 0 0 := by
    simp [C, rest₀, giraudinResidueMatrix_apply, giraudinSampleDigits]
  have hbottom : C rest 2 0 = C rest₀ 2 0 := by
    simp [C, rest₀, giraudinResidueMatrix_apply, giraudinSampleDigits]
  have htop : ∀ i : Fin 2, C rest 0 i.succ = C rest₀ 0 i.succ := by
    intro i
    simp [C, rest₀, giraudinResidueMatrix_apply, giraudinSampleDigits]
  have hexp : ∀ i : Fin 2, C rest 2 i.succ = (expansion rest i : ZMod (q ^ j)) := by
    intro i
    change giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ))
      first rest 2 i.succ = _
    rw [giraudinResidueMatrix_apply]
    apply congrArg (fun z : ℤ => (z : ZMod (q ^ j)))
    apply Finset.sum_congr rfl
    intro v hv
    have hvlt : v < 1260 := Finset.mem_range.mp hv
    simp [giraudinSampleDigits, hvlt]
  have hinv' : pivotInv * C rest₀ 0 0 = 1 := by
    simpa [C, rest₀] using hinv
  have hminor := pivot_minors_of_all_two_by_two_minors_zero (C rest) hevent
  intro i
  have hminor' : C rest₀ 0 0 * C rest 2 i.succ =
      C rest₀ 2 0 * C rest 0 i.succ := by
    simpa [hpivot, hbottom, htop i] using hminor i
  have hrow := rowThreeEntries_of_vanishing_pivot_minors
    (C rest₀ 0 0) pivotInv (C rest₀ 2 0)
    (fun i => C rest₀ 0 i.succ) (fun i => C rest 2 i.succ)
    hinv' (by intro i; simpa [hpivot, hbottom, htop i] using hminor i)
  have hentry := hrow i
  rw [hexp i] at hentry
  simpa [C, rest₀, expansion] using hentry

set_option maxRecDepth 10000 in
/-- Two actual auxiliary-prime all-minors events with the same conditioned
first column agree on the first `j` samples in each remaining column. -/
theorem giraudin_auxiliary_minor_event_same_prefix
    {p q M j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (hM : 0 < M) (hwidth : p * M < q) (hj : j ≤ 1260)
    (pivotInv : ZMod (q ^ j))
    (hinv : pivotInv * giraudinResidueMatrix (q := q ^ j) x
      ((p : ℤ) * (q : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (rest₁ rest₂ : Fin 2 → Fin 1260 → Fin M)
    (hevent₁ : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest₁ r u *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest₁ s v =
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest₁ r v *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest₁ s u)
    (hevent₂ : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest₂ r u *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest₂ s v =
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest₂ r v *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest₂ s u) :
    ∀ i : Fin 2, ∀ v : Fin j, rest₁ i ⟨v.val, by omega⟩ = rest₂ i ⟨v.val, by omega⟩ := by
  intro i v
  let choice₁ : ℕ → Fin M := fun a =>
    if ha : a < 1260 then rest₁ i ⟨a, ha⟩ else ⟨0, hM⟩
  let choice₂ : ℕ → Fin M := fun a =>
    if ha : a < 1260 then rest₂ i ⟨a, ha⟩ else ⟨0, hM⟩
  have h₁ := giraudin_auxiliary_minor_event_fixes_expansions
    x first hM pivotInv hinv rest₁ hevent₁ i
  have h₂ := giraudin_auxiliary_minor_event_fixes_expansions
    x first hM pivotInv hinv rest₂ hevent₂ i
  have hcast :
      ((∑ a ∈ Finset.range 1260,
        sourceThirdDigit x i.succ a (choice₁ a) * ((p : ℤ) * q) ^ a : ℤ) : ZMod (q ^ j)) =
      ((∑ a ∈ Finset.range 1260,
        sourceThirdDigit x i.succ a (choice₂ a) * ((p : ℤ) * q) ^ a : ℤ) : ZMod (q ^ j)) := by
    simpa [choice₁, choice₂] using h₁.trans h₂.symm
  have hmod := (ZMod.intCast_eq_intCast_iff _ _ (q ^ j)).1 hcast
  have hprefix := sourceThirdDigit_sample_prefix_injective
    (x := x) (label := i.succ) (hjk := hj) hM hwidth choice₁ choice₂
    (∑ a ∈ Finset.range 1260,
      sourceThirdDigit x i.succ a (choice₁ a) * ((p : ℤ) * q) ^ a)
    (Int.ModEq.refl _) hmod.symm
  have hsame := hprefix v.val v.isLt
  have hlt : v.val < 1260 := by omega
  simpa [choice₁, choice₂, hlt] using hsame

set_option maxRecDepth 10000 in
/-- If two two-column samples have the same first `j` digits, the actual
sample is admissible for the first (auxiliary-prime) phase of the mixed
adaptive count, using the reference sample to define its history-dependent
targets. -/
theorem sourceThirdDigit_fixed_prefix_implies_auxiliary_adaptive
    {p q M j : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (labels : Fin 2 → Fin 3)
    (hj : j ≤ 1260) (rest reference : Fin 2 → Fin 1260 → Fin M)
    (hprefix : ∀ i a (ha : a < j),
      rest i ⟨a, Nat.lt_of_lt_of_le ha hj⟩ =
        reference i ⟨a, Nat.lt_of_lt_of_le ha hj⟩) :
    let f : Fin 1260 → Fin 2 → Fin M := fun a i => rest i a
    let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
      if h : history.length < j then
        (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x (labels i) history.length
            (reference i ⟨history.length,
              Nat.lt_of_lt_of_le h hj⟩) : ZMod q)
      else 0
    let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
            qTarget history i
      else True
    AdaptiveList ok ((List.ofFn f).reverse) := by
  let f : Fin 1260 → Fin 2 → Fin M := fun a i => rest i a
  let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
    if h : history.length < j then
      (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x (labels i) history.length
          (reference i ⟨history.length, Nat.lt_of_lt_of_le h hj⟩) : ZMod q)
    else 0
  let ok : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x (labels i) history.length (choice i) : ZMod q) =
          qTarget history i
    else True
  apply adaptiveList_reverse_ofFn_of_positional ok 1260 f
  intro a
  have hlen : (adaptivePrefixRev f a).length = a.val := by
    simp [adaptivePrefixRev]
  dsimp [ok]
  rw [hlen]
  by_cases ha : a.val < j
  · simp only [ha]
    intro i
    have hsame := hprefix i a.val ha
    simp [qTarget, hlen, ha]
    simpa [f] using congrArg
      (fun m : Fin M => (p : ZMod q) ^ (a.val + 1) *
        (sourceThirdDigit x (labels i) a.val m : ZMod q)) hsame
  · simp only [ha]
    trivial

/-- The mixed source/auxiliary adaptive condition on a rest sample. The
reference sample fixes the auxiliary-prime prefix targets; the source-prime
part is computed from the conditioned first column and the valuation pivot. -/
def giraudinMixedAdaptiveCondition {p q M K j : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (pivotInvP : ZMod (p ^ K))
    (hM : 0 < M) (hj : j ≤ 1260)
    (reference : Fin 2 → Fin 1260 → Fin M)
    (f : Fin 1260 → Fin 2 → Fin M) : Prop :=
  let base : Fin 2 → ℤ := fun i =>
    ∑ u ∈ Finset.range 1260,
      positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
  let target : Fin 2 → ℤ := fun i =>
    (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
  let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
  let okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
      (choice i).val * (p : ℤ) ^ (history.length + 1) * B₂ ^ history.length ≡
        target i [ZMOD (p : ℤ) ^ (history.length + 2)]
  let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
    if h : history.length < j then
      (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length
          (reference i ⟨history.length, Nat.lt_of_lt_of_le h hj⟩) : ZMod q)
    else 0
  let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) =
          qTarget history i
    else True
  let f' : Fin 1260 → Fin 2 → Fin M := f
  AdaptiveList (fun history choice =>
    if history.length < j then okQ history choice else okP history choice)
    ((List.ofFn f').reverse)

/- The two coefficient parenthesizations of the mixed tail test define the
same adaptive event. This is the syntactic bridge to the tail-probability
bound, whose fresh coefficient is grouped as a product. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem giraudin_mixed_tail_parenthesization_card_eq
    {p q M K j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (pivotInvP : ZMod (p ^ K))
    (hM : 0 < M) (hj : j ≤ 1260)
    (reference : Fin 2 → Fin 1260 → Fin M) :
    let base : Fin 2 → ℤ := fun i =>
      ∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
    let target : Fin 2 → ℤ := fun i =>
      (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
    let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
    let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
      if hlen : history.length < j then
        (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length
            (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
      else 0
    let c : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun history i =>
      base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i
    let y : List (Fin 2 → Fin M) → Fin 2 → ℤ := fun _ i => target i
    let ok₁ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
      else if history.length < j + ell then
        ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
          (choice i).val * ((p : ℤ) ^ (history.length + 1) * B₂ ^ history.length) ≡
          target i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True
    let ok₂ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
      else if history.length < j + ell then
        ∀ i, c history i + (choice i).val *
          ((p : ℤ) ^ (history.length + 1) * B₂ ^ history.length) ≡
          y history i [ZMOD (p : ℤ) ^ (history.length + 2)]
      else True
    letI : DecidablePred (fun f : Fin 1260 → (Fin 2 → Fin M) =>
      AdaptiveList ok₁ ((List.ofFn f).reverse)) := Classical.decPred _
    letI : DecidablePred (fun f : Fin 1260 → (Fin 2 → Fin M) =>
      AdaptiveList ok₂ ((List.ofFn f).reverse)) := Classical.decPred _
    Fintype.card {f : Fin 1260 → (Fin 2 → Fin M) //
      AdaptiveList ok₁ ((List.ofFn f).reverse)} =
    Fintype.card {f : Fin 1260 → (Fin 2 → Fin M) //
      AdaptiveList ok₂ ((List.ofFn f).reverse)} := by
  classical
  dsimp only

/- Truncate the source phase of the mixed adaptive condition at the later
cutoff used by the joint-tail estimate, while retaining its auxiliary prefix. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem giraudinMixedAdaptiveCondition_truncate
    {p q M K j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (pivotInvP : ZMod (p ^ K))
    (hM : 0 < M) (hj : j ≤ 1260)
    (reference : Fin 2 → Fin 1260 → Fin M)
    (f : Fin 1260 → Fin 2 → Fin M)
    (h : giraudinMixedAdaptiveCondition (p := p) (q := q)
      x B₂ first pivotInvP hM hj reference f) :
    let base : Fin 2 → ℤ := fun i =>
      ∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
    let target : Fin 2 → ℤ := fun i =>
      (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
    let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
    let okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
        (choice i).val * ((p : ℤ) ^ (history.length + 1) * B₂ ^ history.length) ≡
          target i [ZMOD (p : ℤ) ^ (history.length + 2)]
    let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
      if hlen : history.length < j then
        (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length
            (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
      else 0
    let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
    AdaptiveList (fun history choice =>
      if history.length < j then okQ history choice
      else if history.length < j + ell then okP history choice else True)
      ((List.ofFn f).reverse) := by
  let base : Fin 2 → ℤ := fun i =>
    ∑ u ∈ Finset.range 1260,
      positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
  let target : Fin 2 → ℤ := fun i =>
    (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
  let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
  let okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
      (choice i).val * (p : ℤ) ^ (history.length + 1) * B₂ ^ history.length ≡
        target i [ZMOD (p : ℤ) ^ (history.length + 2)]
  let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
    if hlen : history.length < j then
      (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length
          (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
    else 0
  let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
    else True
  let f' : Fin 1260 → Fin 2 → Fin M := f
  change AdaptiveList (fun history choice =>
    if history.length < j then okQ history choice else okP history choice)
    ((List.ofFn f').reverse) at h
  have htrunc := adaptiveList_weaken_second_phase j (j + ell) (by omega)
    okQ okP ((List.ofFn f').reverse) h
  let okP' : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
      (choice i).val * ((p : ℤ) ^ (history.length + 1) * B₂ ^ history.length) ≡
        target i [ZMOD (p : ℤ) ^ (history.length + 2)]
  have hpoint : ∀ history choice,
      (if history.length < j then okQ history choice
        else if history.length < j + ell then okP history choice else True) ↔
      (if history.length < j then okQ history choice
        else if history.length < j + ell then okP' history choice else True) := by
    intro history choice
    by_cases hq : history.length < j
    · simp [hq]
    · by_cases hp : history.length < j + ell
      · simp only [hq, hp]
        constructor <;> intro h i
        · exact (intModEq_mul_assoc _ _ _ _ _ _).mp (h i)
        · exact (intModEq_mul_assoc _ _ _ _ _ _).mpr (h i)
      · simp [hq, hp]
  have hconverted := (adaptiveList_congr_pred
    (fun history choice =>
      if history.length < j then okQ history choice
      else if history.length < j + ell then okP history choice else True)
    (fun history choice =>
      if history.length < j then okQ history choice
      else if history.length < j + ell then okP' history choice else True)
    ((List.ofFn f').reverse) hpoint).mp htrunc
  let okQ' : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    ∀ i, (p : ZMod q) ^ (history.length + 1) *
      (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
  have hqpoint : ∀ history choice,
      (if history.length < j then okQ history choice
        else if history.length < j + ell then okP' history choice else True) ↔
      (if history.length < j then okQ' history choice
        else if history.length < j + ell then okP' history choice else True) := by
    intro history choice
    by_cases hq : history.length < j <;> simp [hq, okQ, okQ']
  have hconvertedQ := (adaptiveList_congr_pred
    (fun history choice =>
      if history.length < j then okQ history choice
      else if history.length < j + ell then okP' history choice else True)
    (fun history choice =>
      if history.length < j then okQ' history choice
      else if history.length < j + ell then okP' history choice else True)
    ((List.ofFn f').reverse) hqpoint).mp hconverted
  change AdaptiveList (fun history choice =>
    if history.length < j then okQ' history choice
    else if history.length < j + ell then okP' history choice else True)
    ((List.ofFn f').reverse)
  exact hconvertedQ

set_option maxRecDepth 20000 in
theorem giraudin_mixed_adaptive_implies_truncated
    {p q M K j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (pivotInvP : ZMod (p ^ K))
    (hM : 0 < M) (hj : j ≤ 1260)
    (reference : Fin 2 → Fin 1260 → Fin M)
    (f : Fin 1260 → Fin 2 → Fin M)
    (hf : giraudinMixedAdaptiveCondition (p := p) (q := q)
      x B₂ first pivotInvP hM hj reference f) :
    let base : Fin 2 → ℤ := fun i =>
      ∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
    let target : Fin 2 → ℤ := fun i =>
      (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
    let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
    let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
      if hlen : history.length < j then
        (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length
            (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
      else 0
    let okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
        (choice i).val * ((p : ℤ) ^ (history.length + 1) * B₂ ^ history.length) ≡
          target i [ZMOD (p : ℤ) ^ (history.length + 2)]
    let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
    AdaptiveList (fun history choice =>
      if history.length < j then okQ history choice
      else if history.length < j + ell then okP history choice else True)
      ((List.ofFn f).reverse) := by
  exact giraudinMixedAdaptiveCondition_truncate
    (p := p) (q := q) x B₂ first pivotInvP hM hj reference f hf

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem giraudin_mixed_adaptive_card_le_truncated
    {p q M K j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (pivotInvP : ZMod (p ^ K))
    (hM : 0 < M) (hj : j ≤ 1260)
    (reference : Fin 2 → Fin 1260 → Fin M) :
    let Tail : (Fin 1260 → Fin 2 → Fin M) → Prop := fun f =>
      let base : Fin 2 → ℤ := fun i =>
        ∑ u ∈ Finset.range 1260,
          positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
      let target : Fin 2 → ℤ := fun i =>
        (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
          ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
          giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
            first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
      let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
      let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
        if hlen : history.length < j then
          (p : ZMod q) ^ (history.length + 1) *
            (sourceThirdDigit x i.succ history.length
              (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
        else 0
      let okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
        ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
          (choice i).val * ((p : ℤ) ^ (history.length + 1) * B₂ ^ history.length) ≡
            target i [ZMOD (p : ℤ) ^ (history.length + 2)]
      let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
      AdaptiveList (fun history choice =>
        if history.length < j then okQ history choice
        else if history.length < j + ell then okP history choice else True)
        ((List.ofFn f).reverse)
    letI : DecidablePred (fun f : Fin 1260 → Fin 2 → Fin M =>
      giraudinMixedAdaptiveCondition (p := p) (q := q) x B₂ first pivotInvP hM hj reference f) :=
      Classical.decPred _
    letI : DecidablePred Tail := Classical.decPred _
    Fintype.card {f : Fin 1260 → Fin 2 → Fin M //
      giraudinMixedAdaptiveCondition (p := p) (q := q) x B₂ first pivotInvP hM hj reference f} ≤
    Fintype.card {f : Fin 1260 → Fin 2 → Fin M // Tail f} := by
  classical
  let Full : (Fin 1260 → Fin 2 → Fin M) → Prop := fun f =>
    giraudinMixedAdaptiveCondition (p := p) (q := q) x B₂ first pivotInvP hM hj reference f
  let Tail : (Fin 1260 → Fin 2 → Fin M) → Prop := fun f =>
    let base : Fin 2 → ℤ := fun i =>
      ∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
    let target : Fin 2 → ℤ := fun i =>
      (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
    let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
    let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
      if hlen : history.length < j then
        (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length
            (reference i ⟨history.length, Nat.lt_of_lt_of_le hlen hj⟩) : ZMod q)
      else 0
    let okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
        (choice i).val * ((p : ℤ) ^ (history.length + 1) * B₂ ^ history.length) ≡
          target i [ZMOD (p : ℤ) ^ (history.length + 2)]
    let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) = qTarget history i
    AdaptiveList (fun history choice =>
      if history.length < j then okQ history choice
      else if history.length < j + ell then okP history choice else True)
      ((List.ofFn f).reverse)
  letI : DecidablePred Full := Classical.decPred _
  letI : DecidablePred Tail := Classical.decPred _
  have hmap : ∀ f, Full f → Tail f := by
    intro f hf
    exact giraudin_mixed_adaptive_implies_truncated
      (p := p) (q := q) (ell := ell) x B₂ first pivotInvP hM hj reference f hf
  let incl : {f : Fin 1260 → Fin 2 → Fin M // Full f} →
      {f : Fin 1260 → Fin 2 → Fin M // Tail f} := fun f => ⟨f.val, hmap f.val f.property⟩
  exact Fintype.card_le_of_injective incl (by
    intro a b h
    have hv : a.val = b.val := congrArg (fun z : {f : Fin 1260 → Fin 2 → Fin M // Tail f} => z.val) h
    exact Subtype.ext hv)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Transfer the full mixed adaptive count through its truncated tail bound. -/
theorem giraudin_mixed_adaptive_probability_le
    {p q M K j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (pivotInvP : ZMod (p ^ K))
    (hM : 0 < M) (hj : j ≤ 1260) (hphase : j + ell ≤ 1260)
    (hwidth : p * M < q) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂)
    (reference : Fin 2 → Fin 1260 → Fin M) :
    letI : DecidablePred (fun f : Fin 1260 → Fin 2 → Fin M =>
      giraudinMixedAdaptiveCondition (p := p) (q := q) x (B₂ : ℤ)
        first pivotInvP hM hj reference f) := Classical.decPred _
    (Fintype.card {f : Fin 1260 → Fin 2 → Fin M //
      giraudinMixedAdaptiveCondition (p := p) (q := q) x (B₂ : ℤ)
        first pivotInvP hM hj reference f} : ℚ) / (M : ℚ) ^ 2520 ≤
        (1 / (M : ℚ)) ^ (2 * j) * (1 / (p : ℚ)) ^ (2 * ell) := by
  classical
  have hcard := giraudin_mixed_adaptive_card_le_truncated
    (p := p) (q := q) (ell := ell) x (B₂ : ℤ) first pivotInvP hM hj reference
  have hprob := giraudin_mixed_actual_tail_function_probability_le
    (p := p) (q := q) (ell := ell) x B₂ first pivotInvP hM hj hphase
      hwidth hdiv hB reference
  have htailEq := giraudin_mixed_tail_parenthesization_card_eq
    (p := p) (q := q) (ell := ell) x (B₂ : ℤ) first pivotInvP hM hj reference
  dsimp only at htailEq hprob
  rw [← htailEq] at hprob
  have hden : 0 < (M : ℚ) ^ 2520 := by positivity
  apply le_trans ?_ hprob
  apply div_le_div_of_nonneg_right
  · exact_mod_cast hcard
  · exact le_of_lt hden

/- Exact integer count of the mixed adaptive subtype, obtained by truncating
it to the concrete tail predicate and applying the finite digit-fiber count.
This is the reusable count bridge needed to average actual event fibers. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem giraudin_mixed_adaptive_card_le_explicit
    {p q M K j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (pivotInvP : ZMod (p ^ K))
    (hM : 0 < M) (hj : j ≤ 1260) (hphase : j + ell ≤ 1260)
    (hwidth : p * M < q) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂)
    (reference : Fin 2 → Fin 1260 → Fin M) :
    letI : DecidablePred (fun f : Fin 1260 → Fin 2 → Fin M =>
      giraudinMixedAdaptiveCondition (p := p) (q := q) x (B₂ : ℤ)
        first pivotInvP hM hj reference f) := Classical.decPred _
    Fintype.card {f : Fin 1260 → Fin 2 → Fin M //
      giraudinMixedAdaptiveCondition (p := p) (q := q) x (B₂ : ℤ)
        first pivotInvP hM hj reference f} ≤
        (M / p) ^ (2 * ell) * M ^ (2 * (1260 - (j + ell))) := by
  classical
  have hcard := giraudin_mixed_adaptive_card_le_truncated
    (p := p) (q := q) (ell := ell) x (B₂ : ℤ) first pivotInvP hM hj reference
  have htailEq := giraudin_mixed_tail_parenthesization_card_eq
    (p := p) (q := q) (ell := ell) x (B₂ : ℤ) first pivotInvP hM hj reference
  have hcount := giraudin_mixed_actual_tail_function_card_le
    (p := p) (q := q) (ell := ell) x B₂ first pivotInvP hM hj hphase
      hwidth hdiv hB reference
  dsimp only at htailEq hcount
  rw [← htailEq] at hcount
  exact hcard.trans hcount

#print axioms Heilbronn.Giraudin.giraudin_mixed_adaptive_card_le_explicit

set_option maxRecDepth 20000 in
/-- The actual source-prime rank-one event for the sampled residue matrix. -/
def giraudinSourceMinorEvent {p M K : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M) : Prop :=
  ∀ r s u v, r ≠ s → u ≠ v →
    giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r u *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s v =
    giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r v *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s u

/-- The actual auxiliary-prime rank-one event for the sampled residue matrix. -/
def giraudinAuxiliaryMinorEvent {p q M j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3)
    (first : Fin 1260 → Fin M) (rest : Fin 2 → Fin 1260 → Fin M) : Prop :=
  ∀ r s u v, r ≠ s → u ≠ v →
    giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest r u *
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest s v =
    giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest r v *
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest s u

/- The actual auxiliary-prime and source-prime all-minors events together
imply the mixed adaptive predicate used by the joint tail count. The reference
auxiliary event fixes the q-phase prefix; the actual source event supplies the
history-dependent p-phase congruences. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem giraudin_actual_events_imply_joint_adaptive
    {p q M K j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (rest reference : Fin 2 → Fin 1260 → Fin M)
    (pivotInvP : ZMod (p ^ K))
    (hinvP : pivotInvP * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first rest 0 0 = 1)
    (hminorP : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r u *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s v =
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest r v *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂) first rest s u)
    (hM : 0 < M) (pivotInvQ : ZMod (q ^ j))
    (hinvQ : pivotInvQ * giraudinResidueMatrix (q := q ^ j) x
      ((p : ℤ) * (q : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (hminorQ : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest r u *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest s v =
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest r v *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest s u)
    (hminorQref : ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first reference r u *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first reference s v =
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first reference r v *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first reference s u)
    (hwidth : p * M < q) (hj : j ≤ 1260) (hK : 1262 ≤ K) :
    let f : Fin 1260 → Fin 2 → Fin M := fun a i => rest i a
    let base : Fin 2 → ℤ := fun i =>
      ∑ u ∈ Finset.range 1260,
        positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
    let target : Fin 2 → ℤ := fun i =>
      (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
        giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
          first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
    let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
    let okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
        (choice i).val * (p : ℤ) ^ (history.length + 1) * B₂ ^ history.length ≡
          target i [ZMOD (p : ℤ) ^ (history.length + 2)]
    let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
      if h : history.length < j then
        (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length
            (reference i ⟨history.length, Nat.lt_of_lt_of_le h hj⟩) : ZMod q)
      else 0
    let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
      if history.length < j then
        ∀ i, (p : ZMod q) ^ (history.length + 1) *
          (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) =
            qTarget history i
      else True
    AdaptiveList (fun history choice =>
      if history.length < j then okQ history choice else okP history choice)
      ((List.ofFn f).reverse) := by
  let f : Fin 1260 → Fin 2 → Fin M := fun a i => rest i a
  let base : Fin 2 → ℤ := fun i =>
    ∑ u ∈ Finset.range 1260,
      positiveSourceDigits x 2 i.succ u * ((p : ℤ) * B₂) ^ u
  let target : Fin 2 → ℤ := fun i =>
    (((pivotInvP * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 2 0) *
      giraudinResidueMatrix (q := p ^ K) x ((p : ℤ) * B₂)
        first (fun _ _ => ⟨0, hM⟩) 0 i.succ).val : ℤ)
  let default : Fin 2 → Fin M := fun _ => ⟨0, hM⟩
  let okP : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    ∀ i, (base i + adaptiveHistoryWeightedSum (p : ℤ) B₂ history default i) +
      (choice i).val * (p : ℤ) ^ (history.length + 1) * B₂ ^ history.length ≡
        target i [ZMOD (p : ℤ) ^ (history.length + 2)]
  let qTarget : List (Fin 2 → Fin M) → Fin 2 → ZMod q := fun history i =>
    if h : history.length < j then
      (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length
          (reference i ⟨history.length, Nat.lt_of_lt_of_le h hj⟩) : ZMod q)
    else 0
  let okQ : List (Fin 2 → Fin M) → (Fin 2 → Fin M) → Prop := fun history choice =>
    if history.length < j then
      ∀ i, (p : ZMod q) ^ (history.length + 1) *
        (sourceThirdDigit x i.succ history.length (choice i) : ZMod q) =
          qTarget history i
    else True
  have hP := giraudin_actual_minor_event_implies_source_adaptive
    x B₂ first rest pivotInvP hinvP hminorP hM hK
  change AdaptiveList okP ((List.ofFn f).reverse) at hP
  have hprefix := giraudin_auxiliary_minor_event_same_prefix
    x first hM hwidth hj pivotInvQ hinvQ rest reference hminorQ hminorQref
  have hpref : ∀ i a (ha : a < j),
      rest i ⟨a, Nat.lt_of_lt_of_le ha hj⟩ =
        reference i ⟨a, Nat.lt_of_lt_of_le ha hj⟩ := by
    intro i a ha
    exact hprefix i ⟨a, ha⟩
  have hQ := sourceThirdDigit_fixed_prefix_implies_auxiliary_adaptive
    (p := p) (q := q) (x := x) (labels := Fin.succ) hj rest reference hpref
  change AdaptiveList okQ ((List.ofFn f).reverse) at hQ
  exact adaptiveList_phase_combine j okP okQ ((List.ofFn f).reverse) hP hQ

set_option maxRecDepth 20000 in
/-- For a nonempty fixed-first-column fiber of the simultaneous actual source
and auxiliary minor events, one event sample can be chosen as the common
reference for the whole adaptive encoding. -/
theorem giraudin_actual_mixed_fiber_card_le
    {p q M K j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℤ)
    (first : Fin 1260 → Fin M) (hM : 0 < M)
    (pivotInvP : ZMod (p ^ K))
    (hinvP₀ : pivotInvP * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (pivotInvQ : ZMod (q ^ j))
    (hinvQ : pivotInvQ * giraudinResidueMatrix (q := q ^ j) x
      ((p : ℤ) * (q : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (hwidth : p * M < q) (hj : j ≤ 1260) (hK : 1262 ≤ K)
    (hne : ∃ rest, giraudinSourceMinorEvent (p := p) (M := M) (K := K) x B₂ first rest ∧
      giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x first rest) :
    let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      giraudinSourceMinorEvent (p := p) (M := M) (K := K) x B₂ first rest ∧
        giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x first rest
    let admissible : (Fin 2 → Fin 1260 → Fin M) →
        (Fin 1260 → Fin 2 → Fin M) → Prop := fun reference f =>
      giraudinMixedAdaptiveCondition (p := p) (q := q) x B₂ first pivotInvP hM hj reference f
    letI : DecidablePred Event := Classical.decPred _
    letI : DecidableRel admissible := fun reference f =>
      Classical.propDecidable (admissible reference f)
    ∃ reference, Fintype.card {rest // Event rest} ≤
      Fintype.card {f // admissible reference f} := by
  classical
  let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    giraudinSourceMinorEvent (p := p) (M := M) (K := K) x B₂ first rest ∧
      giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x first rest
  let admissible : (Fin 2 → Fin 1260 → Fin M) →
      (Fin 1260 → Fin 2 → Fin M) → Prop := fun reference f =>
    giraudinMixedAdaptiveCondition (p := p) (q := q) x B₂ first pivotInvP hM hj reference f
  letI : DecidablePred Event := Classical.decPred _
  letI : DecidableRel admissible := fun reference f =>
    Classical.propDecidable (admissible reference f)
  let encode : (Fin 2 → Fin 1260 → Fin M) → (Fin 1260 → Fin 2 → Fin M) :=
    fun rest a i => rest i a
  have hencode : Function.Injective encode := by
    intro rest₁ rest₂ heq
    funext i a
    exact congrFun (congrFun heq a) i
  apply subtype_card_le_of_nonempty_event_reference Event admissible encode hencode ?_ ?_
  · exact hne
  · intro reference href rest hevent
    obtain ⟨hminorP, hminorQ⟩ := hevent
    obtain ⟨_, hminorQref⟩ := href
    have hinvP : pivotInvP * giraudinResidueMatrix (q := p ^ K) x
        ((p : ℤ) * B₂) first rest 0 0 = 1 := by
      rw [giraudin_pivot_entry_independent_rest x ((p : ℤ) * B₂)
        first rest (fun _ _ => ⟨0, hM⟩)]
      exact hinvP₀
    have hresult := giraudin_actual_events_imply_joint_adaptive
      x B₂ first rest reference pivotInvP hinvP hminorP hM pivotInvQ hinvQ
      hminorQ hminorQref hwidth hj hK
    change admissible reference (encode rest) at hresult
    exact hresult

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Conditioned simultaneous source/auxiliary all-minors events inherit the
mixed adaptive probability bound, whenever the event fiber is nonempty. -/
theorem giraudin_actual_mixed_fiber_probability_le
    {p q M K j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (hM : 0 < M)
    (pivotInvP : ZMod (p ^ K))
    (hinvP₀ : pivotInvP * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (pivotInvQ : ZMod (q ^ j))
    (hinvQ : pivotInvQ * giraudinResidueMatrix (q := q ^ j) x
      ((p : ℤ) * (q : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (hwidth : p * M < q) (hj : j ≤ 1260) (hphase : j + ell ≤ 1260)
    (hK : 1262 ≤ K) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂)
    (hne : ∃ rest, giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ) first rest ∧
      giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x first rest) :
    let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ) first rest ∧
        giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x first rest
    (@Fintype.card {rest // Event rest}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) /
      (M : ℚ) ^ 2520 ≤
      (1 / (M : ℚ)) ^ (2 * j) * (1 / (p : ℚ)) ^ (2 * ell) := by
  classical
  let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ) first rest ∧
      giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x first rest
  obtain ⟨reference, hcard⟩ := giraudin_actual_mixed_fiber_card_le
    (p := p) (q := q) (M := M) (K := K) (j := j) x (B₂ : ℤ) first hM
    pivotInvP hinvP₀ pivotInvQ hinvQ hwidth hj hK hne
  have hprob := giraudin_mixed_adaptive_probability_le
    (p := p) (q := q) (M := M) (K := K) (j := j) (ell := ell)
    x B₂ first pivotInvP hM hj hphase hwidth hdiv hB reference
  have hcard' : @Fintype.card {rest // Event rest}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) ≤
      Fintype.card {f : Fin 1260 → Fin 2 → Fin M //
        giraudinMixedAdaptiveCondition (p := p) (q := q) x (B₂ : ℤ)
          first pivotInvP hM hj reference f} := by
    simpa only [Event] using hcard
  have hcardQ :
      (@Fintype.card {rest // Event rest}
        (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) ≤
      (Fintype.card {f : Fin 1260 → Fin 2 → Fin M //
        giraudinMixedAdaptiveCondition (p := p) (q := q) x (B₂ : ℤ)
          first pivotInvP hM hj reference f} : ℚ) := by
    exact_mod_cast hcard'
  have hden : 0 < (M : ℚ) ^ 2520 := by positivity
  rw [div_le_iff₀ hden]
  calc
    (@Fintype.card {rest // Event rest}
        (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) ≤
        (Fintype.card {f : Fin 1260 → Fin 2 → Fin M //
          giraudinMixedAdaptiveCondition (p := p) (q := q) x (B₂ : ℤ)
            first pivotInvP hM hj reference f} : ℚ) := hcardQ
    _ ≤ ((1 / (M : ℚ)) ^ (2 * j) * (1 / (p : ℚ)) ^ (2 * ell)) *
        (M : ℚ) ^ 2520 := (div_le_iff₀ hden).mp hprob

#print axioms Heilbronn.Giraudin.giraudin_actual_mixed_fiber_probability_le

set_option maxRecDepth 20000 in
/-- The conditioned probability estimate also holds when the simultaneous
actual-event fiber is empty (in which case its subtype cardinality is zero). -/
theorem giraudin_actual_mixed_fiber_probability_le_of_pivots
    {p q M K j ell : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (B₂ : ℕ)
    (first : Fin 1260 → Fin M) (hM : 0 < M)
    (pivotInvP : ZMod (p ^ K))
    (hinvP₀ : pivotInvP * giraudinResidueMatrix (q := p ^ K) x
      ((p : ℤ) * B₂) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (pivotInvQ : ZMod (q ^ j))
    (hinvQ : pivotInvQ * giraudinResidueMatrix (q := q ^ j) x
      ((p : ℤ) * (q : ℤ)) first (fun _ _ => ⟨0, hM⟩) 0 0 = 1)
    (hwidth : p * M < q) (hj : j ≤ 1260) (hphase : j + ell ≤ 1260)
    (hK : 1262 ≤ K) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂) :
    let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ) first rest ∧
        giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x first rest
    (@Fintype.card {rest // Event rest}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) /
      (M : ℚ) ^ 2520 ≤
      (1 / (M : ℚ)) ^ (2 * j) * (1 / (p : ℚ)) ^ (2 * ell) := by
  classical
  let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ) first rest ∧
      giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x first rest
  by_cases hne : ∃ rest, Event rest
  · exact giraudin_actual_mixed_fiber_probability_le
      (p := p) (q := q) (M := M) (K := K) (j := j) (ell := ell)
      x B₂ first hM pivotInvP hinvP₀ pivotInvQ hinvQ hwidth hj hphase hK hdiv hB
      (by simpa [Event] using hne)
  · have hempty : IsEmpty {rest // Event rest} := ⟨fun z => hne ⟨z.val, z.property⟩⟩
    simp
    positivity

#print axioms Heilbronn.Giraudin.giraudin_actual_mixed_fiber_probability_le_of_pivots

/-- The simultaneous mixed-event bound holds for every fixed first column
whenever its first source label is nonzero: the source and auxiliary pivots
are supplied by the deterministic pivot lemmas. -/
theorem giraudin_actual_mixed_fiber_probability_le_of_nonzero_first
    {p q M K j ell B₂ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (hM : 0 < M) (hx : x 0 ≠ 0) (hwidth : p * M < q)
    (hj : 0 < j) (hphase : j + ell ≤ 1260) (hK : 1262 ≤ K)
    (hdiv : p ∣ M) (hB : ¬ p ∣ B₂) :
    let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ) first rest ∧
        giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x first rest
    (@Fintype.card {rest // Event rest}
      (@Subtype.fintype _ Event (Classical.decPred _) inferInstance) : ℚ) /
      (M : ℚ) ^ 2520 ≤
      (1 / (M : ℚ)) ^ (2 * j) * (1 / (p : ℚ)) ^ (2 * ell) := by
  have hKpos : 0 < K := by omega
  have hpM : p ≤ p * M := by
    calc
      p = p * 1 := by simp
      _ ≤ p * M := Nat.mul_le_mul_left p hM
  have hpq : p < q := lt_of_le_of_lt hpM hwidth
  obtain ⟨pivotInvP, hinvP, pivotInvQ, hinvQ⟩ :=
    giraudin_source_auxiliary_pivots_for_nonzero_first
      (B₂ := B₂) x hM hKpos hj hpq hx first
  exact giraudin_actual_mixed_fiber_probability_le_of_pivots
    x B₂ first hM pivotInvP hinvP pivotInvQ hinvQ hwidth (by omega)
    hphase hK hdiv hB

#print axioms Heilbronn.Giraudin.giraudin_actual_mixed_fiber_probability_le_of_nonzero_first

/- Integer count counterpart of the nonzero-first actual mixed fiber estimate. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem giraudin_actual_mixed_fiber_card_le_of_nonzero_first
    {p q M K j ell B₂ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (hM : 0 < M) (hx : x 0 ≠ 0) (hwidth : p * M < q)
    (hj : 0 < j) (hphase : j + ell ≤ 1260) (hK : 1262 ≤ K)
    (hdiv : p ∣ M) (hB : ¬ p ∣ B₂) :
    let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
      giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ) first rest ∧
        giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x first rest
    letI : DecidablePred Event := Classical.decPred _
    Fintype.card {rest // Event rest} ≤
      (M / p) ^ (2 * ell) * M ^ (2 * (1260 - (j + ell))) := by
  classical
  let Event : (Fin 2 → Fin 1260 → Fin M) → Prop := fun rest =>
    giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ) first rest ∧
      giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x first rest
  letI : DecidablePred Event := Classical.decPred _
  have hKpos : 0 < K := by omega
  have hpM : p ≤ p * M := by
    calc p = p * 1 := by simp
         _ ≤ p * M := Nat.mul_le_mul_left p hM
  have hpq : p < q := lt_of_le_of_lt hpM hwidth
  obtain ⟨pivotInvP, hinvP, pivotInvQ, hinvQ⟩ :=
    giraudin_source_auxiliary_pivots_for_nonzero_first
      (B₂ := B₂) x hM hKpos hj hpq hx first
  by_cases hne : ∃ rest, Event rest
  · obtain ⟨reference, hsub⟩ := giraudin_actual_mixed_fiber_card_le
      (p := p) (q := q) (M := M) (K := K) (j := j) x (B₂ : ℤ) first hM
      pivotInvP hinvP pivotInvQ hinvQ hwidth (by omega) hK hne
    have hbound := giraudin_mixed_adaptive_card_le_explicit
      (p := p) (q := q) (M := M) (K := K) (j := j) (ell := ell)
      x B₂ first pivotInvP hM (by omega) hphase hwidth hdiv hB reference
    simpa [Event] using hsub.trans hbound
  · have hempty : IsEmpty {rest // Event rest} :=
      ⟨fun z => hne ⟨z.val, z.property⟩⟩
    change Fintype.card {rest // Event rest} ≤ _
    rw [Fintype.card_eq_zero_iff.mpr hempty]
    exact Nat.zero_le _

#print axioms Heilbronn.Giraudin.giraudin_actual_mixed_fiber_card_le_of_nonzero_first

/- Average the exact mixed event fiber count over independent first columns. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem giraudin_actual_mixed_three_column_card_le_of_nonzero_first
    {p q M K j ell B₂ : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) (hx : x 0 ≠ 0)
    (hwidth : p * M < q) (hj : 0 < j) (hphase : j + ell ≤ 1260)
    (hK : 1262 ≤ K) (hdiv : p ∣ M) (hB : ¬ p ∣ B₂) :
    let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
      giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ)
        (u 0) (fun i t => u i.succ t) ∧
      giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x
        (u 0) (fun i t => u i.succ t)
    letI : DecidablePred Event := Classical.decPred _
    Fintype.card {u // Event u} ≤
      M ^ 1260 * ((M / p) ^ (2 * ell) * M ^ (2 * (1260 - (j + ell)))) := by
  classical
  let Event : (Fin 3 → Fin 1260 → Fin M) → Prop := fun u =>
    giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ)
      (u 0) (fun i t => u i.succ t) ∧
    giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x
      (u 0) (fun i t => u i.succ t)
  letI : DecidablePred Event := Classical.decPred _
  let split := giraudin_split_first M
  let β := Fin 1260 → Fin M
  let γ := Fin 2 → Fin 1260 → Fin M
  let Fiber (first : β) := {rest : γ // Event (split.symm (first, rest))}
  have hfiber : ∀ first, Fintype.card (Fiber first) ≤
      (M / p) ^ (2 * ell) * M ^ (2 * (1260 - (j + ell))) := by
    intro first
    let P : γ → Prop := fun rest =>
      giraudinSourceMinorEvent (p := p) (M := M) (K := K) x (B₂ : ℤ) first rest ∧
      giraudinAuxiliaryMinorEvent (p := p) (q := q) (M := M) (j := j) x first rest
    have hpred (rest : γ) : Event (split.symm (first, rest)) ↔ P rest := by
      have hfirst : giraudinJoinFirst first rest 0 = first := by
        funext v
        simp
      have hrest : (fun i t => giraudinJoinFirst first rest i.succ t) = rest := by
        funext i t
        simp
      simp [Event, P, split, giraudin_split_first, hfirst]
    let ee : {rest // Event (split.symm (first, rest))} ≃ {rest // P rest} :=
      Equiv.subtypeEquiv (Equiv.refl γ) hpred
    have hcongr : Fintype.card (Fiber first) = Fintype.card {rest // P rest} :=
      Fintype.card_congr ee
    let dClassical : DecidablePred P := Classical.decPred _
    let dDefault : DecidablePred P := fun rest => instDecidableAnd
    have hdec := subtype_card_eq_of_decidable_pred P dClassical dDefault
    have hbound := giraudin_actual_mixed_fiber_card_le_of_nonzero_first
      (p := p) (q := q) (M := M) (K := K) (j := j) (ell := ell)
      (B₂ := B₂) x first hM hx hwidth hj hphase hK hdiv hB
    calc
      Fintype.card (Fiber first) = Fintype.card {rest // P rest} := hcongr
      _ = @Fintype.card {rest // P rest} (@Subtype.fintype γ P dClassical inferInstance) := hdec.symm
      _ ≤ (M / p) ^ (2 * ell) * M ^ (2 * (1260 - (j + ell))) := by
        simpa [P] using hbound
  have hcount := card_subtype_le_card_base_mul_of_equiv_fibers
    split Event ((M / p) ^ (2 * ell) * M ^ (2 * (1260 - (j + ell)))) hfiber
  have hbase : Fintype.card β = M ^ 1260 := by simp [β]
  change Fintype.card {u // Event u} ≤
    M ^ 1260 * ((M / p) ^ (2 * ell) * M ^ (2 * (1260 - (j + ell))))
  calc
    _ ≤ Fintype.card β *
      ((M / p) ^ (2 * ell) * M ^ (2 * (1260 - (j + ell)))) := hcount
    _ = _ := by rw [hbase]

#print axioms Heilbronn.Giraudin.giraudin_actual_mixed_three_column_card_le_of_nonzero_first

/-- For a fixed first sampled column, the actual auxiliary-prime residue
matrix's all-minors event has the paper's prefix cardinality bound. The first
row and the first bottom entry are fixed by conditioning; the other two
bottom entries are exactly the sampled source expansions. -/
theorem giraudin_auxiliary_minor_event_card_le
    {p q M j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (first : Fin 1260 → Fin M)
    (hM : 0 < M) (hwidth : p * M < q) (hjk : j ≤ 1260)
    (pivotInv : ZMod (q ^ j))
    (hinv : pivotInv *
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first
        (fun _ _ => ⟨0, hM⟩) 0 0 = 1) :
    Fintype.card {rest : Fin 2 → Fin 1260 → Fin M //
      ∀ r s u v, r ≠ s → u ≠ v →
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest r u *
          giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest s v =
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest r v *
          giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest s u} ≤ M ^ (2 * (1260 - j)) := by
  classical
  let rest₀ : Fin 2 → Fin 1260 → Fin M := fun _ _ => ⟨0, hM⟩
  let pivot := giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest₀
    0 0
  let firstBottom := giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest₀
    2 0
  let top : Fin 2 → ZMod (q ^ j) := fun i =>
    giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest₀
      0 i.succ
  let C : (Fin 2 → Fin 1260 → Fin M) →
      Matrix (Fin 3) (Fin 3) (ZMod (q ^ j)) := fun rest =>
    giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest
  have hinv' : pivotInv * pivot = 1 := by simpa [pivot, rest₀] using hinv
  have hpivot : ∀ rest, C rest 0 0 = pivot := by
    intro rest
    simp [C, pivot, rest₀, giraudinResidueMatrix_apply,
      giraudinSampleDigits]
  have hfirstBottom : ∀ rest, C rest 2 0 = firstBottom := by
    intro rest
    simp [C, firstBottom, rest₀, giraudinResidueMatrix_apply,
      giraudinSampleDigits]
  have htop : ∀ rest i, C rest 0 i.succ = top i := by
    intro rest i
    simp [C, top, rest₀, giraudinResidueMatrix_apply,
      giraudinSampleDigits]
  have hexpansion : ∀ rest i,
      C rest 2 i.succ =
        ((∑ v ∈ Finset.range 1260,
          sourceThirdDigit x i.succ v
            (if hv : v < 1260 then rest i ⟨v, hv⟩ else ⟨0, hM⟩) *
          ((p : ℤ) * q) ^ v : ℤ) : ZMod (q ^ j)) := by
    intro rest i
    change giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ))
      first rest 2 i.succ = _
    rw [giraudinResidueMatrix_apply]
    apply congrArg (fun z : ℤ => (z : ZMod (q ^ j)))
    apply Finset.sum_congr rfl
    intro v hv
    have hvlt : v < 1260 := Finset.mem_range.mp hv
    simp [giraudinSampleDigits, hvlt]
  simpa [C] using sourceThirdDigit_two_full_residue_all_minors_card_le
    (x := x) (labels := Fin.succ) (hjk := hjk) (hM := hM)
    (hwidth := hwidth) C pivot pivotInv firstBottom top hinv'
    hpivot hfirstBottom htop hexpansion

set_option maxRecDepth 10000 in
/-- After averaging over the first sampled column, the concrete auxiliary
prime-power all-minors event has cardinality at most `M^(3780 - 2j)`. The
first-column choice contributes `M^1260`; conditioned on it, the two remaining
columns contribute at most `M^(2 * (1260-j))`. This is a global count for the
actual sampled matrix, not merely a statement for a fixed conditioning. -/
theorem giraudin_auxiliary_minor_event_global_card_le
    {p q M j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) (hwidth : p * M < q)
    (hjk : j ≤ 1260) (hj : 0 < j) (hpq : p < q) :
    letI : Fintype ((Fin 1260 → Fin M) ×
        (Fin 2 → Fin 1260 → Fin M)) := inferInstance;
    letI : DecidablePred (fun z : (Fin 1260 → Fin M) ×
        (Fin 2 → Fin 1260 → Fin M) =>
      ∀ r s u v, r ≠ s → u ≠ v →
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 r u *
          giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 s v =
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 r v *
          giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 s u) := Classical.decPred _;
    Fintype.card (Σ first : Fin 1260 → Fin M,
      {rest : Fin 2 → Fin 1260 → Fin M //
        ∀ r s u v, r ≠ s → u ≠ v →
          giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest r u *
            giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest s v =
          giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest r v *
            giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) first rest s u}) ≤
      M ^ 1260 * M ^ (2 * (1260 - j)) := by
  classical
  let Event : (Fin 1260 → Fin M) × (Fin 2 → Fin 1260 → Fin M) → Prop := fun z =>
    ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 r u *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 s v =
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 r v *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 s u
  let Fiber : (Fin 1260 → Fin M) → Type := fun first =>
    {rest : Fin 2 → Fin 1260 → Fin M // Event (first, rest)}
  have hfiber : ∀ first, Fintype.card (Fiber first) ≤ M ^ (2 * (1260 - j)) := by
    intro first
    obtain ⟨pivotInv, hinv⟩ :=
      (giraudin_auxiliary_pivot_isUnit x first hM hj hpq).exists_left_inv
    simpa [Fiber, Event] using
      giraudin_auxiliary_minor_event_card_le x first hM hwidth hjk pivotInv hinv
  have hsigma : Fintype.card (Σ first : Fin 1260 → Fin M, Fiber first) ≤
      Fintype.card (Fin 1260 → Fin M) * M ^ (2 * (1260 - j)) :=
    card_sigma_le_card_base_mul Fiber (M ^ (2 * (1260 - j))) hfiber
  calc
    _ ≤ Fintype.card (Fin 1260 → Fin M) * M ^ (2 * (1260 - j)) := by
      simpa [Fiber, Event] using hsigma
    _ = M ^ 1260 * M ^ (2 * (1260 - j)) := by simp

/-- Splitting the three independent sampled columns into one fixed column
and two remaining columns preserves the full `M^3780` sample-space size. -/
theorem giraudin_conditioned_sample_space_card (M : ℕ) :
    Fintype.card ((Fin 1260 → Fin M) × (Fin 2 → Fin 1260 → Fin M)) =
      M ^ 3780 := by
  simp [← pow_mul, Nat.mul_comm]
  rw [← pow_add]

/-- The actual auxiliary-prime all-minors event has probability at most
`M^(-2j)` in the uniform three-column sample space. This is the concrete
prime-power tail estimate needed for the `B₂` part of the divisor moment. -/
theorem giraudin_auxiliary_minor_event_global_probability_le
    {p q M j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) (hwidth : p * M < q)
    (hjk : j ≤ 1260) (hj : 0 < j) (hpq : p < q) :
    let Event : (Fin 1260 → Fin M) × (Fin 2 → Fin 1260 → Fin M) → Prop := fun z =>
      ∀ r s u v, r ≠ s → u ≠ v →
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 r u *
          giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 s v =
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 r v *
          giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 s u;
    letI : DecidablePred Event := Classical.decPred _;
    (Fintype.card (Σ first : Fin 1260 → Fin M,
      {rest : Fin 2 → Fin 1260 → Fin M // Event (first, rest)}) : ℚ) /
      (M : ℚ) ^ 3780 ≤ 1 / (M : ℚ) ^ (2 * j) := by
  classical
  let Event : (Fin 1260 → Fin M) × (Fin 2 → Fin 1260 → Fin M) → Prop := fun z =>
    ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 r u *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 s v =
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 r v *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * (q : ℤ)) z.1 z.2 s u
  letI : DecidablePred Event := Classical.decPred _
  have hcount := giraudin_auxiliary_minor_event_global_card_le x hM hwidth hjk hj hpq
  have hcountQ :
      (Fintype.card (Σ first : Fin 1260 → Fin M,
        {rest : Fin 2 → Fin 1260 → Fin M // Event (first, rest)}) : ℚ) ≤
        (M : ℚ) ^ (3780 - 2 * j) := by
    have hexp : 1260 + 2 * (1260 - j) = 3780 - 2 * j := by omega
    have hnat : Fintype.card (Σ first : Fin 1260 → Fin M,
        {rest : Fin 2 → Fin 1260 → Fin M // Event (first, rest)}) ≤
        M ^ (3780 - 2 * j) := by
      simpa [Event, ← pow_add, hexp] using hcount
    exact_mod_cast hnat
  have hden : (0 : ℚ) < (M : ℚ) ^ 3780 := by positivity
  have hpow : (M : ℚ) ^ (3780 - 2 * j) * (M : ℚ) ^ (2 * j) =
      (M : ℚ) ^ 3780 := by
    rw [← pow_add]
    congr 1
    omega
  change (Fintype.card (Σ first : Fin 1260 → Fin M,
      {rest : Fin 2 → Fin 1260 → Fin M // Event (first, rest)}) : ℚ) /
      (M : ℚ) ^ 3780 ≤ _
  rw [div_le_iff₀ hden]
  calc
    (Fintype.card (Σ first : Fin 1260 → Fin M,
      {rest : Fin 2 → Fin 1260 → Fin M // Event (first, rest)}) : ℚ) ≤
        (M : ℚ) ^ (3780 - 2 * j) := hcountQ
    _ = (1 / (M : ℚ) ^ (2 * j)) * (M : ℚ) ^ 3780 := by
      rw [one_div, ← hpow]
      field_simp

set_option maxRecDepth 10000 in
/-- The integer Smith-minor divisibility event has the same auxiliary-prime
count bound as the modular all-minors event. This is the probability numerator
stated directly in terms of the integer matrix whose minors define the
valuation data in the paper. -/
theorem giraudin_integer_minor_event_global_card_le
    {p q M j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) (hwidth : p * M < q)
    (hjk : j ≤ 1260) (hj : 0 < j) (hpq : p < q) :
    let Event : (Fin 1260 → Fin M) × (Fin 2 → Fin 1260 → Fin M) → Prop := fun z =>
      ∀ r s u v, r ≠ s → u ≠ v →
        (q ^ j : ℤ) ∣ (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) r u *
        integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) s v -
        integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) r v *
        integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) s u);
    letI : DecidablePred Event := Classical.decPred _;
    Fintype.card (Σ first : Fin 1260 → Fin M,
      {rest : Fin 2 → Fin 1260 → Fin M // Event (first, rest)}) ≤
      M ^ 1260 * M ^ (2 * (1260 - j)) := by
  classical
  let EventI : (Fin 1260 → Fin M) × (Fin 2 → Fin 1260 → Fin M) → Prop := fun z =>
    ∀ r s u v, r ≠ s → u ≠ v →
      (q ^ j : ℤ) ∣ (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) r u *
      integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) s v -
      integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) r v *
      integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) s u)
  let EventM : (Fin 1260 → Fin M) × (Fin 2 → Fin 1260 → Fin M) → Prop := fun z =>
    ∀ r s u v, r ≠ s → u ≠ v →
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * q) z.1 z.2 r u *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * q) z.1 z.2 s v =
      giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * q) z.1 z.2 r v *
        giraudinResidueMatrix (q := q ^ j) x ((p : ℤ) * q) z.1 z.2 s u
  let FiberI : (Fin 1260 → Fin M) → Type := fun first =>
    {rest : Fin 2 → Fin 1260 → Fin M // EventI (first, rest)}
  let FiberM : (Fin 1260 → Fin M) → Type := fun first =>
    {rest : Fin 2 → Fin 1260 → Fin M // EventM (first, rest)}
  letI : DecidablePred EventI := Classical.decPred _
  letI : DecidablePred EventM := Classical.decPred _
  let f : (Σ first : Fin 1260 → Fin M, FiberI first) →
      (Σ first : Fin 1260 → Fin M, FiberM first) := fun z =>
    ⟨z.1, ⟨z.2.1, giraudin_auxiliary_event_of_minor_dvd x
      ((p : ℤ) * q) z.1 z.2.1 (fun r s u v hrs huv => z.2.2 r s u v hrs huv)⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hfirst := congrArg Sigma.fst hab
    have hdigits := congrArg (fun z => z.2.1) hab
    simp [f] at hfirst hdigits
    cases a with
    | mk af ax =>
      cases b with
      | mk bf bx =>
        dsimp at hfirst hdigits
        subst bf
        apply Sigma.ext
        · rfl
        · apply heq_of_eq
          apply Subtype.ext
          exact hdigits
  have hbound := giraudin_auxiliary_minor_event_global_card_le
    x hM hwidth hjk hj hpq
  calc
    Fintype.card (Σ first : Fin 1260 → Fin M, FiberI first) ≤
        Fintype.card (Σ first : Fin 1260 → Fin M, FiberM first) :=
      Fintype.card_le_of_injective f hf
    _ ≤ M ^ 1260 * M ^ (2 * (1260 - j)) := by
      simpa [FiberM, EventM] using hbound

set_option maxRecDepth 10000 in
/-- In the uniform three-column sample space, the actual integer
Smith-minor-divisibility event has probability at most `M^(-2j)`. This is the
auxiliary-prime tail bound expressed directly in the valuation-defining
integer minors, rather than in residue-matrix notation. -/
theorem giraudin_integer_minor_event_global_probability_le
    {p q M j : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField p 3) (hM : 0 < M) (hwidth : p * M < q)
    (hjk : j ≤ 1260) (hj : 0 < j) (hpq : p < q) :
    let Event : (Fin 1260 → Fin M) × (Fin 2 → Fin 1260 → Fin M) → Prop := fun z =>
      ∀ r s u v, r ≠ s → u ≠ v →
        (q ^ j : ℤ) ∣ (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) r u *
        integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) s v -
        integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) r v *
        integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
          (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) s u);
    letI : DecidablePred Event := Classical.decPred _;
    (Fintype.card (Σ first : Fin 1260 → Fin M,
      {rest : Fin 2 → Fin 1260 → Fin M // Event (first, rest)}) : ℚ) /
      (M : ℚ) ^ 3780 ≤ 1 / (M : ℚ) ^ (2 * j) := by
  classical
  let Event : (Fin 1260 → Fin M) × (Fin 2 → Fin 1260 → Fin M) → Prop := fun z =>
    ∀ r s u v, r ≠ s → u ≠ v →
      (q ^ j : ℤ) ∣ (integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) r u *
      integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) s v -
      integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) r v *
      integerDigitEvaluationMatrix 1260 ((p : ℤ) * q)
        (giraudinSampleDigits x (giraudinJoinFirst z.1 z.2)) s u)
  letI : DecidablePred Event := Classical.decPred _
  have hcount := giraudin_integer_minor_event_global_card_le
    x hM hwidth hjk hj hpq
  have hcountQ :
      (Fintype.card (Σ first : Fin 1260 → Fin M,
        {rest : Fin 2 → Fin 1260 → Fin M // Event (first, rest)}) : ℚ) ≤
        (M : ℚ) ^ (3780 - 2 * j) := by
    have hexp : 1260 + 2 * (1260 - j) = 3780 - 2 * j := by omega
    have hnat : Fintype.card (Σ first : Fin 1260 → Fin M,
        {rest : Fin 2 → Fin 1260 → Fin M // Event (first, rest)}) ≤
        M ^ (3780 - 2 * j) := by
      simpa [Event, ← pow_add, hexp] using hcount
    exact_mod_cast hnat
  have hden : (0 : ℚ) < (M : ℚ) ^ 3780 := by positivity
  have htail : (0 : ℚ) < (M : ℚ) ^ (2 * j) := by positivity
  have hpow : (M : ℚ) ^ (3780 - 2 * j) * (M : ℚ) ^ (2 * j) =
      (M : ℚ) ^ 3780 := by
    rw [← pow_add]
    congr 1
    omega
  change (Fintype.card (Σ first : Fin 1260 → Fin M,
      {rest : Fin 2 → Fin 1260 → Fin M // Event (first, rest)}) : ℚ) /
      (M : ℚ) ^ 3780 ≤ _
  rw [div_le_iff₀ hden]
  calc
    (Fintype.card (Σ first : Fin 1260 → Fin M,
      {rest : Fin 2 → Fin 1260 → Fin M // Event (first, rest)}) : ℚ) ≤
        (M : ℚ) ^ (3780 - 2 * j) := hcountQ
    _ = (1 / (M : ℚ) ^ (2 * j)) * (M : ℚ) ^ 3780 := by
      rw [one_div, ← hpow]
      field_simp

/-- The integer digit matrix retains the complete row-three sample: every
independent `Fin M` choice is recoverable from its corresponding digit. -/
theorem giraudinSampleDigits_injective {p M : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    Function.Injective (giraudinSampleDigits (p := p) (M := M) x) := by
  intro u v huv
  funext j w
  apply sourceThirdDigit_injective x j w
  have hcoord := congrFun (congrFun (congrFun huv 2) j) w.val
  simpa [giraudinSampleDigits, w.isLt] using hcoord

theorem giraudinSampleDigits_cast {p M : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3)
    (u : Fin 3 → Fin 1260 → Fin M) :
    ∀ i j v, v < 1260 → (giraudinSampleDigits x u i j v : ZMod p) =
      (sourcePositionPolynomialMatrix p x i j).coeff v := by
  intro i j v hv
  by_cases hi : i = 2
  · simp [giraudinSampleDigits, hv, hi, sourceThirdDigit_cast]
  · simp [giraudinSampleDigits, hv, hi, positiveSourceDigits_cast]

theorem giraudinSampleDigits_abs_bound {p M : ℕ} [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3)
    (u : Fin 3 → Fin 1260 → Fin M) :
    ∀ i j v, v < 1260 →
      |giraudinSampleDigits x u i j v| ≤
        (if i = 2 then (p : ℤ) * M else (p : ℤ)) := by
  intro i j v hv
  by_cases hi : i = 2
  · subst i
    simp [giraudinSampleDigits, hv]
    have hs := sourceThirdDigit_interval x j v (u j ⟨v, hv⟩)
    rw [abs_of_pos hs.1]
    exact hs.2
  · simp [giraudinSampleDigits, hv, hi]
    exact positiveSourceDigits_abs_le x i j v

/-- For every choice of the row-three digits and every triple of distinct
labels, Lemma 3.1 excludes the short determinant window, under its stated
composite-modulus size condition. -/
theorem exclude_giraudinSampleDigits {p M : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (x : Fin 3 → GaloisField p 3)
    (h01 : x 0 ≠ x 1) (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2)
    (u : Fin 3 → Fin 1260 → Fin M) (B₂ : ℤ)
    (hM : 1 ≤ M)
    (hQ : 600 * (1260 : ℤ)^2 * (p : ℤ)^2 * M < B₂) :
    ((p : ℤ) * B₂) ^ 1259 <
      2 * |(integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (giraudinSampleDigits x u)).det| := by
  let L : Fin 3 → ℤ := fun i => if i = 2 then (p : ℤ) * M else (p : ℤ)
  have hpz : 0 < (p : ℤ) := by
    exact_mod_cast (Nat.Prime.pos (Fact.out : Nat.Prime p))
  have hB₂ : 0 < B₂ := by nlinarith [hQ]
  have hB : 0 < (p : ℤ) * B₂ := mul_pos hpz hB₂
  have hpdiv : (p : ℤ) ∣ (p : ℤ) * B₂ := ⟨B₂, rfl⟩
  have hstrong := Heilbronn.CompositeWindow.giraudin_base_bound
    (k := 1260) (r := (p : ℤ)) (M := (M : ℤ)) (B₂ := B₂)
    (B := (p : ℤ) * B₂) hpz hQ rfl
  have hL : ∀ i, 0 ≤ L i := by
    intro i
    by_cases hi : i = 2
    · simp [L, hi]
      positivity
    · simp [L, hi]
  have hprod : L 0 * L 1 * L 2 = (p : ℤ)^3 * M := by
    simp [L]
    ring
  have hbase : 100 * (6 * (1260 : ℤ)^2 * L 0 * L 1 * L 2) ≤
      (p : ℤ) * B₂ - 1 := by
    nlinarith [hstrong, hprod]
  exact exclude_integerDigitMatrix hp x h01 h02 h12 (giraudinSampleDigits x u)
    (giraudinSampleDigits_cast x u) ((p : ℤ) * B₂) hB hpdiv L hL hbase
    (giraudinSampleDigits_abs_bound x u)

/-- The prime/composite size conditions from the preprint imply the digit
obstruction for the source-coefficient lift. This corollary uses `B = p B₂`,
`M ≥ 1`, and `B₂ > 600 k² p² M`; it is the deterministic coefficient-lift
specialization of Lemma 3.1's modular obstruction. -/
theorem exclude_positiveSourceMatrix_of_parameters {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (x : Fin 3 → GaloisField p 3)
    (h01 : x 0 ≠ x 1) (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2)
    (M B₂ : ℤ) (hM : 1 ≤ M)
    (hQ : 600 * (1260 : ℤ)^2 * (p : ℤ)^2 * M < B₂) :
    ((p : ℤ) * B₂) ^ 1259 <
      2 * |(integerDigitEvaluationMatrix 1260 ((p : ℤ) * B₂)
        (positiveSourceDigits x)).det| := by
  have hpz : 0 < (p : ℤ) := by
    exact_mod_cast (Nat.Prime.pos (Fact.out : Nat.Prime p))
  have hB₂ : 0 < B₂ := by nlinarith [hQ]
  have hB : 0 < (p : ℤ) * B₂ := mul_pos hpz hB₂
  have hpdiv : (p : ℤ) ∣ (p : ℤ) * B₂ := ⟨B₂, rfl⟩
  have hstrong := Heilbronn.CompositeWindow.giraudin_base_bound
    (k := 1260) (r := (p : ℤ)) (M := M) (B₂ := B₂)
    (B := (p : ℤ) * B₂) hpz hQ rfl
  have hpow : (p : ℤ)^3 ≤ (p : ℤ)^3 * M := by
    have hp3 : 0 ≤ (p : ℤ)^3 := by positivity
    nlinarith
  have hbase : 100 * (6 * (1260 : ℤ)^2 * (p : ℤ)^3) ≤ (p : ℤ) * B₂ - 1 := by
    nlinarith [hstrong, mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ 100 * (6 * (1260 : ℤ)^2) by positivity)]
  exact exclude_positiveSourceMatrix hp x h01 h02 h12
    ((p : ℤ) * B₂) hB hpdiv hbase

end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.probability_le_inv_prime_sq_of_card_le
#print axioms Heilbronn.Giraudin.giraudin_split_rest_at_position
#print axioms Heilbronn.Giraudin.card_subtype_le_card_base_mul_of_equiv_fibers
#print axioms Heilbronn.Giraudin.map_integerDigitPolynomial
#print axioms Heilbronn.Giraudin.map_integerDigitMatrix
#print axioms Heilbronn.Giraudin.exclude_source_det
#print axioms Heilbronn.Giraudin.exclude_integerDigitMatrix
#print axioms Heilbronn.Giraudin.exclude_giraudinSampleDigits
#print axioms Heilbronn.Giraudin.giraudinSampleDigits_injective
#print axioms Heilbronn.Giraudin.fin_mod_fiber_card
#print axioms Heilbronn.Giraudin.giraudinM_mod_fiber_card
#print axioms Heilbronn.Giraudin.affine_mod_fiber_card
#print axioms Heilbronn.Giraudin.independent_affine_digit_constraints_card
#print axioms Heilbronn.Giraudin.nat_power_zmod_ne_zero
#print axioms Heilbronn.Giraudin.giraudin_power_digit_fiber_card
#print axioms Heilbronn.Giraudin.two_power_digit_constraints_card
#print axioms Heilbronn.Giraudin.giraudin_m_digit_sum_modEq
#print axioms Heilbronn.Giraudin.giraudin_digit_expansion_modEq
#print axioms Heilbronn.Giraudin.giraudin_digit_expansion_fresh_modEq
#print axioms Heilbronn.Giraudin.giraudin_m_digit_sum_B2_fresh_modEq
#print axioms Heilbronn.Giraudin.giraudin_digit_expansion_B2_fresh_modEq
#print axioms Heilbronn.Giraudin.sourceThirdDigit_sample_expansion_B2_fresh_modEq
#print axioms Heilbronn.Giraudin.sourceThirdDigit_sample_expansion_r_fresh_modEq
#print axioms Heilbronn.Giraudin.sourceThirdDigit_sample_r_fresh_of_expansion
#print axioms Heilbronn.Giraudin.sourceThirdDigit_sample_r_fresh_of_full_event
#print axioms Heilbronn.Giraudin.sourceThirdDigit_two_sample_r_fresh_of_full_event
#print axioms Heilbronn.Giraudin.sourceThirdDigit_sample_r_fresh_parameter_residue
#print axioms Heilbronn.Giraudin.sourceThirdDigit_sample_r_fresh_parameter_residue_zmod
#print axioms Heilbronn.Giraudin.sourceThirdDigit_two_sample_r_fresh_residue_zmod
#print axioms Heilbronn.Giraudin.sourceThirdDigit_fresh_residue_equal_of_common_history
#print axioms Heilbronn.Giraudin.sourceThirdDigit_two_sample_r_full_event_fresh_fiber_card_le
#print axioms Heilbronn.Giraudin.giraudin_B2_fresh_target_of_expansion
#print axioms Heilbronn.Giraudin.giraudin_B2_fresh_target_exists_of_expansion
#print axioms Heilbronn.Giraudin.sourceThirdDigit_sample_fresh_choice_injective
#print axioms Heilbronn.Giraudin.sourceThirdDigit_sample_expansion_injective
#print axioms Heilbronn.Giraudin.sourceThirdDigit_sample_prefix_injective
#print axioms Heilbronn.Giraudin.sourceThirdDigit_prefix_residue_fiber_card_le_one
#print axioms Heilbronn.Giraudin.sourceThirdDigit_two_prefix_residue_fiber_card_le_one
#print axioms Heilbronn.Giraudin.sourceThirdDigit_two_full_residue_fiber_card_le
#print axioms Heilbronn.Giraudin.sourceThirdDigit_two_full_residue_probability_le
#print axioms Heilbronn.Giraudin.int_modEq_zmod_val
#print axioms Heilbronn.Giraudin.matrix_factorization_of_all_two_by_two_minors_zero
#print axioms Heilbronn.Giraudin.matrix_rank_le_one_of_all_two_by_two_minors_zero
#print axioms Heilbronn.Giraudin.rowThreeEntries_of_vanishing_pivot_minors
#print axioms Heilbronn.Giraudin.subtype_card_le_of_imp
#print axioms Heilbronn.Giraudin.card_sigma_le_card_base_mul
#print axioms Heilbronn.Giraudin.sourceThirdDigit_two_full_residue_minor_event_card_le
#print axioms Heilbronn.Giraudin.pivot_minors_of_all_two_by_two_minors_zero
#print axioms Heilbronn.Giraudin.sourceThirdDigit_two_full_residue_all_minors_card_le
#print axioms Heilbronn.Giraudin.giraudin_fresh_digit_modEq_iff
#print axioms Heilbronn.Giraudin.giraudin_fresh_digit_fiber_card
#print axioms Heilbronn.Giraudin.giraudin_two_fresh_digit_fiber_card
#print axioms Heilbronn.Giraudin.giraudin_two_fresh_digit_fiber_card_le
#print axioms Heilbronn.Giraudin.sourceThirdDigit_modEq_injective
#print axioms Heilbronn.Giraudin.sourceThirdDigit_modEq_fiber_card_le_one
#print axioms Heilbronn.Giraudin.sourceThirdDigit_scaled_modEq_injective
#print axioms Heilbronn.Giraudin.card_sigma_le_card_base_of_fibers_le_one
#print axioms Heilbronn.Giraudin.adaptivePrefixRev_get
#print axioms Heilbronn.Giraudin.adaptivePrefixRev_getD
#print axioms Heilbronn.Giraudin.sum_fin_eq_range_with_default
#print axioms Heilbronn.Giraudin.sampled_prefix_sum_eq_range
#print axioms Heilbronn.Giraudin.adaptivePrefixRev_weighted_sum
#print axioms Heilbronn.Giraudin.adaptivePrefixRev_historyWeightedSum
#print axioms Heilbronn.Giraudin.adaptivePrefixRev_fresh_ok_of_source
#print axioms Heilbronn.Giraudin.adaptiveList_phase_combine
#print axioms Heilbronn.Giraudin.adaptiveList_weaken_second_phase
#print axioms Heilbronn.Giraudin.subtype_card_le_of_common_witness
#print axioms Heilbronn.Giraudin.subtype_card_le_of_nonempty_event_reference
#print axioms Heilbronn.Giraudin.adaptiveValid_iff_adaptiveList
#print axioms Heilbronn.Giraudin.adaptiveFunctionVectorEquiv
#print axioms Heilbronn.Giraudin.adaptiveFunctionVectorEquiv_valid_iff
#print axioms Heilbronn.Giraudin.adaptiveFunctionVector_card
#print axioms Heilbronn.Giraudin.vector_reverse_ofFn_toList
#print axioms Heilbronn.Giraudin.adaptiveValid_reverse_ofFn_iff
#print axioms Heilbronn.Giraudin.adaptiveList_reverse_ofFn_of_positional
#print axioms Heilbronn.Giraudin.adaptive_valid_unique
#print axioms Heilbronn.Giraudin.adaptive_pair_space_card
#print axioms Heilbronn.Giraudin.adaptive_valid_card_le_pow
#print axioms Heilbronn.Giraudin.adaptive_valid_card_le_prod
#print axioms Heilbronn.Giraudin.adaptive_valid_card_le_one
#print axioms Heilbronn.Giraudin.giraudin_adaptive_two_fresh_digit_fiber_card_le
#print axioms Heilbronn.Giraudin.sourceThirdDigit_mixed_adaptive_fiber_card_le
#print axioms Heilbronn.Giraudin.sourceThirdDigit_mixed_adaptive_fiber_card_le_explicit
#print axioms Heilbronn.Giraudin.sourceThirdDigit_mixed_adaptive_probability_le
#print axioms Heilbronn.Giraudin.giraudin_adaptive_joint_tail_probability_le
#print axioms Heilbronn.Giraudin.giraudin_adaptive_joint_tail_function_probability_le
#print axioms Heilbronn.Giraudin.giraudin_adaptive_joint_tail_function_probability_le_left_assoc
#print axioms Heilbronn.Giraudin.giraudin_mixed_actual_tail_function_probability_le
#print axioms Heilbronn.Giraudin.giraudin_mixed_adaptive_probability_le
#print axioms Heilbronn.Giraudin.positiveSourceDigits_pivot_coeff
#print axioms Heilbronn.Giraudin.positiveSourceDigits_pivot_coeff_ne_zero
#print axioms Heilbronn.Giraudin.exists_nonzero_source_pivot_column
#print axioms Heilbronn.Giraudin.zmod_unit_of_cast_prime_ne_zero
#print axioms Heilbronn.Giraudin.giraudin_pivot_mod_aux_prime
#print axioms Heilbronn.Giraudin.giraudin_pivot_ne_zero_aux_prime
#print axioms Heilbronn.Giraudin.giraudin_pivot_cast_aux_prime
#print axioms Heilbronn.Giraudin.giraudin_auxiliary_pivot_isUnit
#print axioms Heilbronn.Giraudin.giraudin_pivot_mod_source_prime
#print axioms Heilbronn.Giraudin.giraudin_pivot_cast_source_prime
#print axioms Heilbronn.Giraudin.giraudin_source_pivot_isUnit
#print axioms Heilbronn.Giraudin.giraudin_source_auxiliary_pivots_for_nonzero_first
#print axioms Heilbronn.Giraudin.exists_giraudin_source_pivot_isUnit
#print axioms Heilbronn.Giraudin.giraudin_actual_source_event_three_column_card_le_of_distinct
#print axioms Heilbronn.Giraudin.giraudin_actual_source_event_three_column_probability_le_of_distinct
#print axioms Heilbronn.Giraudin.giraudinSampleDigits_relabel_columns
#print axioms Heilbronn.Giraudin.giraudinResidueMatrix_relabel_columns
#print axioms Heilbronn.Giraudin.giraudin_allMinors_relabel_columns
#print axioms Heilbronn.Giraudin.giraudin_actual_event_relabel_columns
#print axioms Heilbronn.Giraudin.giraudin_actual_event_card_relabel_columns
#print axioms Heilbronn.Giraudin.giraudin_first_column_independent_rest
#print axioms Heilbronn.Giraudin.giraudin_pivot_entry_independent_rest
#print axioms Heilbronn.Giraudin.sourceThirdDigit_fixed_prefix_implies_auxiliary_adaptive
#print axioms Heilbronn.Giraudin.giraudin_auxiliary_minor_event_fixes_expansions
#print axioms Heilbronn.Giraudin.giraudin_auxiliary_minor_event_same_prefix
#print axioms Heilbronn.Giraudin.giraudin_auxiliary_minor_event_card_le
#print axioms Heilbronn.Giraudin.giraudin_auxiliary_minor_event_global_card_le
#print axioms Heilbronn.Giraudin.giraudin_conditioned_sample_space_card
#print axioms Heilbronn.Giraudin.giraudin_actual_events_imply_joint_adaptive
#print axioms Heilbronn.Giraudin.giraudin_auxiliary_minor_event_global_probability_le
#print axioms Heilbronn.Giraudin.giraudin_auxiliary_event_minor_dvd
#print axioms Heilbronn.Giraudin.giraudin_auxiliary_event_of_minor_dvd
#print axioms Heilbronn.Giraudin.giraudin_integer_minor_event_global_card_le
#print axioms Heilbronn.Giraudin.giraudin_integer_minor_event_global_probability_le
#print axioms Heilbronn.Giraudin.giraudin_actual_minor_event_fixes_bottom_entries
#print axioms Heilbronn.Giraudin.giraudin_rank_one_target_rest_independent
#print axioms Heilbronn.Giraudin.giraudin_actual_fresh_digit_target_fixed_on_fiber
#print axioms Heilbronn.Giraudin.giraudin_actual_minor_event_fixes_uniform_expansions
#print axioms Heilbronn.Giraudin.giraudin_actual_minor_event_fixes_expansions
#print axioms Heilbronn.Giraudin.giraudin_actual_minor_event_implies_fresh_digits
#print axioms Heilbronn.Giraudin.giraudin_actual_minor_event_implies_uniform_fresh_digits
#print axioms Heilbronn.Giraudin.giraudin_actual_events_imply_joint_adaptive
#print axioms Heilbronn.Giraudin.giraudinMixedAdaptiveCondition_truncate
#print axioms Heilbronn.Giraudin.adaptiveList_congr_pred
#print axioms Heilbronn.Giraudin.adaptiveList_function_subtype_card_eq
#print axioms Heilbronn.Giraudin.adaptiveList_function_subtype_card_eq_of_iff
#print axioms Heilbronn.Giraudin.subtype_card_eq_of_decidable_pred
#print axioms Heilbronn.Giraudin.intModEq_mul_assoc
#print axioms Heilbronn.Giraudin.giraudin_mixed_tail_parenthesization_card_eq
#print axioms Heilbronn.Giraudin.giraudin_mixed_adaptive_implies_truncated
#print axioms Heilbronn.Giraudin.giraudin_mixed_adaptive_card_le_truncated
#print axioms Heilbronn.Giraudin.giraudin_actual_mixed_fiber_card_le
#print axioms Heilbronn.Giraudin.giraudin_actual_minor_event_implies_source_adaptive
#print axioms Heilbronn.Giraudin.giraudin_actual_source_event_fresh_fiber_card_le
#print axioms Heilbronn.Giraudin.giraudin_actual_source_event_one_position_global_card_le
#print axioms Heilbronn.Giraudin.giraudin_actual_source_event_one_position_global_probability_le
#print axioms Heilbronn.Giraudin.giraudin_actual_source_event_three_column_card_le
#print axioms Heilbronn.Giraudin.giraudin_actual_source_event_three_column_probability_le
#print axioms Heilbronn.Giraudin.giraudin_actual_source_event_fresh_fiber_probability_le
#print axioms Heilbronn.Giraudin.sourceThirdDigit_adaptive_two_fiber_card_le_one
#print axioms Heilbronn.Giraudin.sourceThirdDigit_scaled_fiber_card_le_one
#print axioms Heilbronn.Giraudin.sourceThirdDigit_two_scaled_fiber_card_le_one


