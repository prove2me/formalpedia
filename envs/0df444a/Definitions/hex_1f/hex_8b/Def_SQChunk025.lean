-- Prove2me | Definitions.hex_1f.hex_8b.Def_SQChunk025
-- name    : SQChunk025
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T22:55:31.018828+00:00
-- url     : https://prove2.me/theorems/1f8b247a-bb7b-5121-a5d6-82178d1b6380
-- title:
--   Square exponentiation chunk 025
-- statement:
--   Chunk 025 of the square-exponentiation definition chain, in topo order after SQChunk024. Predecessor SQChunk024 job e2d61a50 PUBLISHED theorem 68d75768-1fee-505a-b8e6-1a81277c8c81 this run (harvest-run97-job-e2d61a50.json asserted; run96 PENDING); chunk_25.metadata.json STAGED-READY sha==gate recomputed FULL64, local_validation passed; L1 import Def_SQChunk023 (+024 L2); 0 bans incl comments (scoped grep exit1+word scan); stripped name SQChunk025.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_25.lean (gate run97).

import Definitions.hex_ec.hex_9d.Def_SQChunk023
import Definitions.hex_68.hex_d7.Def_SQChunk024
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.SpectralBooks.FormalBlockFamily -/
/-! # Polynomial output of recursive block program families -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
noncomputable section

variable {F I J O : Type*} [Field F]

/-- The formal polynomial at a designated output of a circuit family. -/
def familyPolynomial (p : Family F I O) (o : O) : MvPolynomial I F :=
  registerPolynomial p.program (p.output o)

/-- Composition of circuit families substitutes the inner output polynomials. -/
theorem familyPolynomial_compose (p : Family F I J) (q : Family F J O) (o : O) :
    familyPolynomial (p.compose q) o =
      bind₁ (familyPolynomial p) (familyPolynomial q o) :=
  registerPolynomial_substitute p.program q.program p.output (q.output o)

theorem registerPolynomial_mapInput (f : I → J) {r : ℕ}
    (p : Program F I r) (i : Fin r) :
    registerPolynomial (p.mapInput f) i = rename f (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g <;> simp [Program.mapInput, Gate.mapInput, gatePolynomial, ih]

private theorem familyPolynomial_parallel (r : ℕ) (p : Fin r → Family F I O)
    (o : Fin r × O) :
    familyPolynomial (Family.parallel r p) o = familyPolynomial (p o.1) o.2 := by
  induction r with
  | zero => exact o.1.elim0
  | succ r ih =>
    rcases o with ⟨i, o⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact registerPolynomial_append_old _ _ _
    · exact (registerPolynomial_append_new _ _ _).trans (ih _ (j, o))

/-- A copy of a circuit renames each variable by attaching its copy index. -/
theorem familyPolynomial_copies (r : ℕ) (p : Family F I O) (o : Fin r × O) :
    familyPolynomial (Family.copies r p) o =
      rename (fun i => (o.1, i)) (familyPolynomial p o.2) := by
  rw [Family.copies, familyPolynomial_parallel]
  exact registerPolynomial_mapInput _ _ _

theorem familyPolynomial_ofMatrix {a b c : ℕ} (p : MatrixAlgorithm F a b c)
    (o : Fin a × Fin c) :
    familyPolynomial (Family.ofMatrix p) o = registerPolynomial p.program (p.output o.1 o.2) :=
  rfl

/-- Compiling a family of expressions computes their formal polynomials. -/
theorem familyPolynomial_expressions [Fintype O] (e : O → Expression F I) (o : O) :
    familyPolynomial (Family.expressions e) o = expressionPolynomial (e o) :=
  registerPolynomial_expressions e o

variable {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

theorem familyPolynomial_inputFamily_left
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (q : Fin r) (s : Fin m₁) (t : Fin m₂) :
    familyPolynomial (inputFamily (m₃ := m₃) a b) (q, .inl (s, t)) =
      ∑ x, C (a q x) * X (.inl (join x.1 s, join x.2 t)) := by
  rw [inputFamily, familyPolynomial_expressions, inputExpressions, expressionPolynomial_linear]

theorem familyPolynomial_inputFamily_right
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (q : Fin r) (t : Fin m₂) (u : Fin m₃) :
    familyPolynomial (inputFamily (m₁ := m₁) a b) (q, .inr (t, u)) =
      ∑ y, C (b q y) * X (.inr (join y.1 t, join y.2 u)) := by
  rw [inputFamily, familyPolynomial_expressions, inputExpressions, expressionPolynomial_linear]

/-- Substitution into the output linear combinations joins the two output indices. -/
theorem bind₁_outputFamily {V : Type*} (c : Fin r → Fin n₃ × Fin n₁ → F)
    (v : Fin r × (Fin m₁ × Fin m₃) → MvPolynomial V F)
    (i : Fin n₁) (k : Fin n₃) (s : Fin m₁) (u : Fin m₃) :
    bind₁ v (familyPolynomial (outputFamily c) (join i s, join k u)) =
      ∑ q, C (c q (k, i)) * v (q, (s, u)) := by
  simp only [outputFamily, familyPolynomial_expressions, outputExpressions,
    expressionPolynomial_linear, join, Equiv.symm_apply_apply, map_sum, map_mul,
    bind₁_C_right, bind₁_X_right]

/-- The formal products of the input block linear combinations computed by recursive copies. -/
theorem familyPolynomial_recursiveProducts
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (P : MatrixAlgorithm F m₁ m₂ m₃) (hP : FormalCorrect P)
    (q : Fin r) (s : Fin m₁) (u : Fin m₃) :
    familyPolynomial (recursiveProducts a b P) (q, (s, u)) =
      ∑ t : Fin m₂,
        (∑ x, C (a q x) * X (.inl (join x.1 s, join x.2 t))) *
        (∑ y, C (b q y) * X (.inr (join y.1 t, join y.2 u))) := by
  rw [recursiveProducts, familyPolynomial_compose, familyPolynomial_copies,
    familyPolynomial_ofMatrix, hP, bind₁_rename, map_sum]
  simp only [map_mul, bind₁_X_right, Function.comp_apply, familyPolynomial_inputFamily_left,
    familyPolynomial_inputFamily_right]

end

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 1: OAI.LinearAlgebra.SpectralBooks.MatrixMinors -/
/-! # Identity minors of the matrix multiplication tensor

Fixing the wire opposite a site selects a square submatrix of its flattening
with one row for every local index. The matching-wire rule makes this
submatrix the identity, independently of the scalar characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation.Tensor

variable {K A B C : Type*} [CommSemiring K] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Fix the third wire and read off both indices of the first site. -/
theorem matrixMinor₁ (k : C) :
    Matrix.of (fun x x' : A × B =>
      matrixCoefficients (K := K) A B C x (x'.2, k) (k, x'.1)) = 1 := by
  ext x x'
  simp only [Matrix.of_apply, matrixCoefficients, Matrix.one_apply, Prod.ext_iff]
  by_cases ha : x.1 = x'.1 <;> by_cases hb : x.2 = x'.2 <;> simp_all [eq_comm]

/-- Fix the first wire and read off both indices of the second site. -/
theorem matrixMinor₂ (i : A) :
    Matrix.of (fun y y' : B × C =>
      matrixCoefficients (K := K) A B C (i, y'.1) y (y'.2, i)) = 1 := by
  ext y y'
  simp only [Matrix.of_apply, matrixCoefficients, Matrix.one_apply, Prod.ext_iff]
  by_cases hb : y.1 = y'.1 <;> by_cases hc : y.2 = y'.2 <;> simp_all [eq_comm]

/-- Fix the second wire and read off both indices of the third site. -/
theorem matrixMinor₃ (j : B) :
    Matrix.of (fun z z' : C × A =>
      matrixCoefficients (K := K) A B C (z'.2, j) (j, z'.1) z) = 1 := by
  ext z z'
  simp only [Matrix.of_apply, matrixCoefficients, Matrix.one_apply, Prod.ext_iff]
  by_cases hc : z.1 = z'.1 <;> by_cases ha : z.2 = z'.2 <;> simp_all [eq_comm]

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 2: OAI.LinearAlgebra.SpectralBooks.Rank -/
/-! # The height and radical tests for rectangular matrix multiplication

The load at a site is the sum of its incident logarithmic wire dimensions.
This file proves the equivalence of the two numerical tests in the rectangular
rank theorem, including the cases of zero loads and saturated flattenings.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped BigOperators Topology
noncomputable section

/-- The three site loads for the cyclically ordered wires. -/
def loads (w12 w23 w31 : ℝ) : Fin 3 → ℝ := ![w31 + w12, w12 + w23, w23 + w31]

/-- Inequality (height-bound), tested at independently chosen positive heights. -/
def HeightTest (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
    ∑ i, a i * m i ≤ L * (∑ i, Real.sqrt (1 + a i ^ 2) - 1)

/-- The flattening and radical inequalities of the rectangular rank theorem. -/
def RadicalTest (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  (∀ i, m i ≤ L) ∧ L ≤ ∑ i, Real.sqrt (L ^ 2 - m i ^ 2)

/-- The diagonal-price upper bound is positive for every triple of heights. -/
theorem heightDenom_pos (a : Fin 3 → ℝ) : 0 < ∑ i, Real.sqrt (1 + a i ^ 2) - 1 := by
  have h i : 1 ≤ Real.sqrt (1 + a i ^ 2) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (a i)])
  rw [Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

theorem HeightTest.mono {m : Fin 3 → ℝ} {L U : ℝ} (h : HeightTest m L) (hLU : L ≤ U) :
    HeightTest m U := by
  intro a ha
  exact (h a ha).trans (mul_le_mul_of_nonneg_right hLU (heightDenom_pos a).le)

private theorem le_at_right_endpoint {f g : ℝ → ℝ} {x : ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ y, x < y → f y ≤ g y) : f x ≤ g x := by
  apply le_of_tendsto_of_tendsto (b := 𝓝[>] x) hf.continuousAt.continuousWithinAt
    hg.continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with y hy using h y hy

/-- Zero-height sites are obtained by approaching from positive heights. -/
theorem HeightTest.nonnegHeights {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L)
    (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a i * m i ≤ L * (∑ i, Real.sqrt (1 + a i ^ 2) - 1) := by
  let f (t : ℝ) := ∑ i, (a i + t) * m i
  let g (t : ℝ) := L * (∑ i, Real.sqrt (1 + (a i + t) ^ 2) - 1)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have bound : f 0 ≤ g 0 := le_at_right_endpoint hf hg
    (fun t ht => h (fun i => a i + t) (fun i => add_pos_of_nonneg_of_pos (ha i) ht))
  simpa [f, g] using bound

theorem HeightTest.nonneg {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L) : 0 ≤ L := by
  have hzero := h.nonnegHeights (fun _ => 0) (fun _ => le_rfl)
  norm_num [Fin.sum_univ_three] at hzero
  linarith

/-- Sending one height to infinity gives the corresponding flattening inequality. -/
theorem HeightTest.load_le {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L) (i : Fin 3) :
    m i ≤ L := by
  by_contra! hsmall
  let x := (2 * L + 1) / (m i - L)
  have hx : 0 < x := div_pos (by linarith [h.nonneg]) (sub_pos.mpr hsmall)
  have hax := h.nonnegHeights (fun j => if j = i then x else 0)
    (fun j => by split <;> positivity)
  have hbound : x * m i ≤ L * (Real.sqrt (1 + x ^ 2) + 1) := by
    fin_cases i <;> simp [Fin.sum_univ_three] at hax ⊢ <;> linarith
  have hs : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  have hden : x * (m i - L) = 2 * L + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hsmall.ne')
  nlinarith [mul_le_mul_of_nonneg_left hs h.nonneg]

private theorem minimizing_height {p b : ℝ} (hb : 0 ≤ b) (hbp : b < p) :
    let r := Real.sqrt (p ^ 2 - b ^ 2)
    p * Real.sqrt (1 + (b / r) ^ 2) - (b / r) * b = r := by
  dsimp only
  let r := Real.sqrt (p ^ 2 - b ^ 2)
  have hdiff : 0 < p ^ 2 - b ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hbp) (show 0 < p + b by linarith)]
  have hr : 0 < r := Real.sqrt_pos.2 hdiff
  have hrsq : r ^ 2 = p ^ 2 - b ^ 2 := Real.sq_sqrt hdiff.le
  have hs : Real.sqrt (1 + (b / r) ^ 2) = p / r := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (hb.trans hbp.le) hr.le)).mpr
    field_simp
    nlinarith
  change p * Real.sqrt (1 + (b / r) ^ 2) - (b / r) * b = r
  rw [hs]
  field_simp
  nlinarith

/-- Minimize each summand after increasing the rank parameter, then let it decrease to
its original value. This also handles sites with load equal to that parameter. -/
theorem HeightTest.radicalTest {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L)
    (hm : ∀ i, 0 ≤ m i) : RadicalTest m L := by
  refine ⟨h.load_le, ?_⟩
  apply le_at_right_endpoint (f := id) (g := fun p => ∑ i, Real.sqrt (p ^ 2 - m i ^ 2))
    continuous_id (by fun_prop)
  intro p hp
  let a i := m i / Real.sqrt (p ^ 2 - m i ^ 2)
  have htest := (h.mono hp.le).nonnegHeights a (fun i => div_nonneg (hm i) (Real.sqrt_nonneg _))
  have hmin : ∀ i, p * Real.sqrt (1 + a i ^ 2) - a i * m i = Real.sqrt (p ^ 2 - m i ^ 2) :=
    fun i => minimizing_height (hm i) (lt_of_le_of_lt (h.load_le i) hp)
  change p ≤ _
  simp only [← hmin, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- The converse variational inequality follows from the two-dimensional Cauchy inequality. -/
theorem RadicalTest.heightTest {m : Fin 3 → ℝ} {L : ℝ} (h : RadicalTest m L)
    (hm : ∀ i, 0 ≤ m i) : HeightTest m L := by
  intro a ha
  have hL := (hm 0).trans (h.1 0)
  have hterm (i) : a i * m i + Real.sqrt (L ^ 2 - m i ^ 2) ≤
      L * Real.sqrt (1 + a i ^ 2) := by
    let r := Real.sqrt (L ^ 2 - m i ^ 2)
    have hr : r ^ 2 = L ^ 2 - m i ^ 2 := Real.sq_sqrt (by
      nlinarith [mul_nonneg (sub_nonneg.mpr (h.1 i)) (add_nonneg hL (hm i))])
    have hs : Real.sqrt (1 + a i ^ 2) ^ 2 = 1 + a i ^ 2 := Real.sq_sqrt (by positivity)
    change a i * m i + r ≤ _
    apply le_of_sq_le_sq _ (mul_nonneg hL (Real.sqrt_nonneg _))
    calc
      (a i * m i + r) ^ 2 ≤ (a i * m i + r) ^ 2 + (a i * r - m i) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = (a i ^ 2 + 1) * (m i ^ 2 + r ^ 2) := by ring
      _ = _ := by rw [hr, mul_pow, hs]; ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith [h.2]

theorem heightTest_iff_radicalTest {m : Fin 3 → ℝ} {L : ℝ} (hm : ∀ i, 0 ≤ m i) :
    HeightTest m L ↔ RadicalTest m L := ⟨(·.radicalTest hm), (·.heightTest hm)⟩

/-- Replacing log asymptotic rank by the logarithm of a larger rank measure
preserves both inequalities. -/
theorem RadicalTest.mono {m : Fin 3 → ℝ} {L U : ℝ} (h : RadicalTest m L)
    (hm : ∀ i, 0 ≤ m i) (hLU : L ≤ U) : RadicalTest m U :=
  ((h.heightTest hm).mono hLU).radicalTest hm

/-- For three equal loads of size two the radical inequality gives the
superquadratic exponent constant. -/
theorem square_lower_bound {L : ℝ} (h : RadicalTest (fun _ => 2) L) :
    3 / Real.sqrt 2 ≤ L := by
  have hL : 2 ≤ L := h.1 0
  have hrad := h.2
  simp only [Fin.sum_univ_three] at hrad
  have hsq := Real.sq_sqrt (show 0 ≤ L ^ 2 - 2 ^ 2 by nlinarith [sq_nonneg (L - 2)])
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  rw [mul_pow, h2]
  nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg (L ^ 2 - 2 ^ 2)] :
    -(3 * Real.sqrt (L ^ 2 - 2 ^ 2)) ≤ L) (by linarith : L ≤ 3 * Real.sqrt (L ^ 2 - 2 ^ 2))]

theorem loads_nonneg {w12 w23 w31 : ℝ} (h12 : 0 ≤ w12) (h23 : 0 ≤ w23)
    (h31 : 0 ≤ w31) (i : Fin 3) : 0 ≤ loads w12 w23 w31 i := by
  fin_cases i <;> dsimp [loads] <;> positivity

/-- The sum of the three wire weights always passes the radical test. -/
theorem radicalTest_of_totalWireLoad_le {w12 w23 w31 L : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) (htotal : w12 + w23 + w31 ≤ L) :
    RadicalTest (loads w12 w23 w31) L := by
  let m := loads w12 w23 w31
  have hbound (i : Fin 3) : m i ≤ L := by fin_cases i <;> dsimp [m, loads] <;> linarith
  have hterm (i : Fin 3) : L - m i ≤ Real.sqrt (L ^ 2 - m i ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have hprod : 0 ≤ m i * (L - m i) :=
      mul_nonneg (loads_nonneg h12 h23 h31 i) (sub_nonneg.mpr (hbound i))
    nlinarith
  refine ⟨hbound, ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Fin.sum_univ_three] at hsum ⊢
  dsimp [m, loads] at hsum ⊢
  linarith

/-- At square order the log-rank bound is proportional to the base-two
logarithm of the order, including order one. -/
theorem square_log_lower_bound {b L : ℝ} (h : HeightTest (loads b b b) L) :
    3 / Real.sqrt 2 * b ≤ L := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : Real.sqrt (1 + (2 * Real.sqrt 2) ^ 2) = 3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).mpr
    nlinarith
  have hh := h (fun _ => 2 * Real.sqrt 2) (fun _ => by positivity)
  simp only [Fin.sum_univ_three, loads, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, hden] at hh
  change 2 * Real.sqrt 2 * (b + b) + 2 * Real.sqrt 2 * (b + b) +
    2 * Real.sqrt 2 * (b + b) ≤ L * (3 + 3 + 3 - 1) at hh
  have heq : 3 / Real.sqrt 2 = 3 * Real.sqrt 2 / 2 := by
    field_simp
    nlinarith
  rw [heq]
  linarith

/-- A square tensor with the finite height bound at rank measure r has
rank measure at least the stated power of its order. -/
theorem square_rpow_lower_bound {n r : ℝ} (hn : 0 < n) (hr : 0 < r)
    (h : let b := Real.logb 2 n; HeightTest (loads b b b) (Real.logb 2 r)) :
    n ^ (3 / Real.sqrt 2) ≤ r := by
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos hn _) hr).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn]
  exact square_log_lower_bound h

end

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 3: OAI.LinearAlgebra.SpectralBooks.Elongated -/
/-! The exact threshold of the radical test for weights `(1,1,t)` (Section 6). -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

private theorem elongated_test_iff (t L : ℝ) :
    RadicalTest (loads 1 1 t) L ↔
      2 ≤ L ∧ 1 + t ≤ L ∧ L ≤ Real.sqrt (L ^ 2 - 2 ^ 2) +
        2 * Real.sqrt (L ^ 2 - (1 + t) ^ 2) := by
  norm_num [RadicalTest, loads, Fin.forall_fin_succ, Fin.sum_univ_succ, add_comm t 1]
  constructor
  · rintro ⟨⟨hs, h₂, _⟩, h⟩
    exact ⟨h₂, hs, by linarith⟩
  · rintro ⟨h₂, hs, h⟩
    exact ⟨⟨hs, h₂, hs⟩, by linarith⟩

/-- The radical test at exponent two cuts off at exactly `√3 - 1`. -/
theorem radicalTest_loads_two_iff {t : ℝ} (ht : 0 ≤ t) :
    RadicalTest (loads 1 1 t) 2 ↔ t ≤ Real.sqrt 3 - 1 := by
  rw [elongated_test_iff]
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have hsNonneg := Real.sqrt_nonneg 3
  norm_num
  constructor
  · rintro ⟨hle, h⟩
    have hrad := Real.sq_sqrt (show 0 ≤ 4 - (1 + t) ^ 2 by nlinarith)
    nlinarith [Real.sqrt_nonneg (4 - (1 + t) ^ 2)]
  · intro h
    have hslt : Real.sqrt 3 ≤ 2 := by nlinarith
    have hsq : (1 + t) ^ 2 ≤ 3 := by
      nlinarith [sq_le_sq' (show -Real.sqrt 3 ≤ 1 + t by linarith)
        (show 1 + t ≤ Real.sqrt 3 by linarith)]
    have hrad := Real.sq_sqrt (show 0 ≤ 4 - (1 + t) ^ 2 by linarith)
    exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg (4 - (1 + t) ^ 2)]⟩

private theorem normalized_summand_strict {m L K : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (hLK : L < K) :
    Real.sqrt (L ^ 2 - m ^ 2) / L < Real.sqrt (K ^ 2 - m ^ 2) / K := by
  have hL := hm.trans_le hmL
  have hK := hL.trans hLK
  have normalize (x : ℝ) (hx : 0 < x) :
      Real.sqrt (x ^ 2 - m ^ 2) / x = Real.sqrt (1 - (m / x) ^ 2) := by
    rw [show 1 - (m / x) ^ 2 = (x ^ 2 - m ^ 2) / x ^ 2 by field_simp]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hx.le]
  rw [normalize L hL, normalize K hK]
  have hratio : m / K < m / L := div_lt_div_of_pos_left hm hL hLK
  have hmax : m / L ≤ 1 := (div_le_one hL).2 hmL
  have hnonneg : 0 ≤ m / K := by positivity
  apply Real.sqrt_lt_sqrt
  · nlinarith [sq_le_sq' (show -(1 : ℝ) ≤ m / L by linarith) hmax]
  · nlinarith [sq_lt_sq' (show -(m / L) < m / K by linarith) hratio]

/-- At and above `√3 - 1`, the closed-form expression in (6.2) is the least
real number admitted by the radical test. -/
theorem isLeast_radicalTest_elongated {t : ℝ} (ht : Real.sqrt 3 - 1 ≤ t) :
    IsLeast {L : ℝ | RadicalTest (loads 1 1 t) L}
      (t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1)) := by
  let s := 1 + t
  let u := Real.sqrt (s ^ 2 - 2)
  have hsq3 := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have hroot : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs : Real.sqrt 3 ≤ s := by dsimp [s]; linarith
  have hs₀ : 0 < s := (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))).trans_le hs
  have hs3 : 3 ≤ s ^ 2 := by nlinarith [sq_le_sq' (show -s ≤ Real.sqrt 3 by linarith) hs]
  have hu₂ : u ^ 2 = s ^ 2 - 2 := Real.sq_sqrt (by linarith)
  have hu : 1 ≤ u := by
    nlinarith only [hu₂, hs3, show 0 ≤ u from Real.sqrt_nonneg _]
  have hu₀ : 0 < u := by linarith
  have huv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu₀.ne'
  have hv₀ : 0 < u⁻¹ := inv_pos.mpr hu₀
  have hv : u⁻¹ ≤ u := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hv₀.le]
  let K := u + u⁻¹
  have hformula : t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1) = K := by
    rw [show t ^ 2 + 2 * t - 1 = s ^ 2 - 2 by dsimp [s]; ring]
    change t * (t + 2) / u = u + u⁻¹
    apply (div_eq_iff hu₀.ne').mpr
    dsimp [s] at hu₂
    nlinarith only [hu₂, huv]
  rw [hformula]
  have hK₀ : 0 < K := add_pos hu₀ hv₀
  have hK₂ : K ^ 2 - 2 ^ 2 = (u - u⁻¹) ^ 2 := by dsimp [K]; nlinarith only [huv]
  have hKs : K ^ 2 - s ^ 2 = (u⁻¹) ^ 2 := by dsimp [K]; nlinarith only [hu₂, huv]
  have hKtwo : 2 ≤ K := le_of_sq_le_sq (by linarith only [hK₂, sq_nonneg (u - u⁻¹)]) hK₀.le
  have hsK : s ≤ K := le_of_sq_le_sq (by linarith only [hKs, sq_nonneg (u⁻¹)]) hK₀.le
  have h₁ : Real.sqrt (K ^ 2 - 2 ^ 2) = u - u⁻¹ := by
    rw [hK₂, Real.sqrt_sq (sub_nonneg.mpr hv)]
  have h₂ : Real.sqrt (K ^ 2 - s ^ 2) = u⁻¹ := by
    rw [hKs, Real.sqrt_sq hv₀.le]
  have heq : K = Real.sqrt (K ^ 2 - 2 ^ 2) + 2 * Real.sqrt (K ^ 2 - s ^ 2) := by
    rw [h₁, h₂]
    dsimp [K]
    ring
  constructor
  · exact (elongated_test_iff ..).2 ⟨hKtwo, hsK, heq.le⟩
  · intro L hL
    obtain ⟨hLtwo, hsL, hsum⟩ := (elongated_test_iff ..).1 hL
    change L ≤ Real.sqrt (L ^ 2 - 2 ^ 2) + 2 * Real.sqrt (L ^ 2 - s ^ 2) at hsum
    by_contra! hLK
    have hL₀ : 0 < L := by linarith
    have hl := (le_div_iff₀ hL₀).2 (show 1 * L ≤ _ by simpa using hsum)
    have hk := (div_eq_iff hK₀.ne').2 (show _ = 1 * K by simpa using heq.symm)
    rw [add_div, mul_div_assoc] at hl hk
    linarith [normalized_summand_strict (by norm_num : (0 : ℝ) < 2) hLtwo hLK,
      normalized_summand_strict hs₀ hsL hLK]

/-- The complete solution of the radical inequality at elongated weights. -/
theorem radicalTest_elongated_iff {t L : ℝ} (ht : 0 ≤ t) :
    RadicalTest (loads 1 1 t) L ↔
      (if t ≤ Real.sqrt 3 - 1 then 2 else t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1)) ≤ L := by
  have hm : ∀ i, 0 ≤ loads 1 1 t i := by
    intro i
    fin_cases i <;> simp [loads] <;> linarith
  split_ifs with hc
  · exact ⟨fun h => ((elongated_test_iff ..).1 h).1,
      fun h => ((radicalTest_loads_two_iff ht).2 hc).mono hm h⟩
  · have hmin := isLeast_radicalTest_elongated (le_of_lt (lt_of_not_ge hc))
    exact ⟨fun h => hmin.2 h, fun h => hmin.1.mono hm h⟩

/-- With an aspect at least one, the threshold strictly exceeds the largest flattening. -/
theorem flattening_lt_elongated_threshold {t : ℝ} (ht : 1 ≤ t) :
    1 + t < t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1) := by
  have harg : 0 < t ^ 2 + 2 * t - 1 := by nlinarith [sq_nonneg t]
  apply (lt_div_iff₀ (Real.sqrt_pos.2 harg)).2
  have hs := Real.sq_sqrt harg.le
  have hsq : ((1 + t) * Real.sqrt (t ^ 2 + 2 * t - 1)) ^ 2 < (t * (t + 2)) ^ 2 := by
    rw [mul_pow, hs]
    ring_nf
    linarith
  nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t + 2 by linarith),
    mul_nonneg (show 0 ≤ 1 + t by linarith) (Real.sqrt_nonneg (t ^ 2 + 2 * t - 1))]

/-- The dual exponent attached to the arithmetic exponent at weights `(1,1,t)`. -/
def dualExponent (ω : ℝ → ℝ) : ℝ :=
  sSup {t : ℝ | t ∈ Set.Icc 0 1 ∧ ω t = 2}

/-- The rectangular radical test implies the upper bound for the dual exponent. -/
theorem dualExponent_le_of_radicalTest {ω : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, RadicalTest (loads 1 1 t) (ω t)) :
    dualExponent ω ≤ Real.sqrt 3 - 1 := by
  unfold dualExponent
  rcases Set.eq_empty_or_nonempty {t : ℝ | t ∈ Set.Icc 0 1 ∧ ω t = 2} with hEmpty | hNonempty
  · rw [hEmpty, Real.sSup_empty]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)), Real.sqrt_nonneg 3]
  · apply csSup_le hNonempty
    rintro t ⟨ht, hω⟩
    exact (radicalTest_loads_two_iff ht.1).1 (hω ▸ h t ht)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 4: OAI.LinearAlgebra.SpectralBooks.Scaling -/
/-! # Logarithmic scaling of rectangular wire dimensions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology

noncomputable section

/-- The integer wire dimension at scale `N` and weight `w`. -/
def wireDimension (N : ℕ) (w : ℝ) : ℕ := ⌈(N : ℝ) ^ w⌉₊

theorem wireDimension_pos {N : ℕ} (hN : 0 < N) (w : ℝ) : 0 < wireDimension N w := by
  exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)

theorem wireDimension_log_ge {N : ℕ} (hN : 0 < N) (w : ℝ) :
    w * Real.logb 2 N ≤ Real.logb 2 (wireDimension N w) := by
  have h : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [← Real.logb_rpow_eq_mul_logb_of_pos h]
  exact Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos h w) (Nat.le_ceil _)

theorem dyadic_wireDimension_log_ge (k : ℕ) (w : ℝ) :
    (k : ℝ) * w ≤ Real.logb 2 (wireDimension (2 ^ k) w) := by
  have h := wireDimension_log_ge (N := 2 ^ k) (by positivity) w
  push_cast at h
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, mul_comm] at h
  exact h

/-- For positive scales and nonnegative weights, rounding costs a factor of at most two. -/
theorem wireDimension_le {N : ℕ} (hN : 1 ≤ N) {w : ℝ} (hw : 0 ≤ w) :
    (wireDimension N w : ℝ) ≤ 2 * (N : ℝ) ^ w := by
  have hp : 1 ≤ (N : ℝ) ^ w := Real.one_le_rpow (by exact_mod_cast hN) hw
  unfold wireDimension
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hp)]

/-- Rounding a wire dimension up adds at most one bit for nonnegative weights. -/
theorem wireDimension_log_le {N : ℕ} (hN : 0 < N) {w : ℝ} (hw : 0 ≤ w) :
    Real.logb 2 (wireDimension N w) ≤ 1 + w * Real.logb 2 N := by
  calc
    _ ≤ Real.logb 2 (2 * (N : ℝ) ^ w) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast wireDimension_pos hN w) (wireDimension_le hN hw)
    _ = _ := by rw [Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]

/-- The normalized logarithmic dimension converges to the wire weight. -/
theorem tendsto_log_wireDimension_div {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun N : ℕ ↦ Real.logb 2 (wireDimension N w) / Real.logb 2 N) atTop (𝓝 w) := by
  have ht : Tendsto (fun N : ℕ ↦ (Real.logb 2 N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((Real.tendsto_logb_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun N : ℕ ↦ (Real.logb 2 N)⁻¹ + w) atTop (𝓝 w) by
      simpa using ht.add_const w)
  · filter_upwards [eventually_gt_atTop 1] with N hN
    have hd := Real.logb_pos (b := 2) (by norm_num) (x := (N : ℝ)) (by exact_mod_cast hN)
    exact (le_div_iff₀ hd).mpr (wireDimension_log_ge (by omega) w)
  · filter_upwards [eventually_gt_atTop 1] with N hN
    have hd := Real.logb_pos (b := 2) (by norm_num) (x := (N : ℝ)) (by exact_mod_cast hN)
    apply (div_le_iff₀ hd).mpr
    rw [add_mul, inv_mul_cancel₀ hd.ne']
    exact wireDimension_log_le (by omega) hw

end

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 5: OAI.LinearAlgebra.SpectralBooks.Asymptotic -/
/-! # From finite height bounds to arithmetic exponents

Evaluate the finite bound at base sizes `2 ^ k`. Rounding each dimension
up only increases its logarithmic load. The logarithm of a constant in
a polynomial cost bound contributes a fixed additive term, which disappears
when the inequality holds at every dyadic scale.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

noncomputable section

/-- Logarithmic site loads at the three rounded wire dimensions of base size `N`. -/
def scaledLoads (N : ℕ) (w12 w23 w31 : ℝ) : Fin 3 → ℝ :=
  loads (Real.logb 2 (wireDimension N w12)) (Real.logb 2 (wireDimension N w23))
    (Real.logb 2 (wireDimension N w31))

/-- The dyadic loads dominate the real weights multiplied by the scale exponent. -/
theorem dyadic_load_le (k : ℕ) (w12 w23 w31 : ℝ) (i : Fin 3) :
    (k : ℝ) * loads w12 w23 w31 i ≤ scaledLoads (2 ^ k) w12 w23 w31 i := by
  fin_cases i <;> dsimp [scaledLoads, loads] <;> rw [mul_add] <;>
    exact add_le_add (dyadic_wireDimension_log_ge _ _) (dyadic_wireDimension_log_ge _ _)

/-- A uniform polynomial bound at dyadic scales forces the growth exponent
to dominate the slope, independently of the multiplicative constant. -/
theorem le_of_dyadic_log_bound {u τ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (k : ℝ) * u ≤ Real.logb 2 (C * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε))) : u ≤ τ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C, hC, hk⟩ := h ε hε
  by_contra! hlt
  obtain ⟨k, hlarge⟩ := exists_lt_nsmul (sub_pos.mpr hlt) (Real.logb 2 C)
  rw [nsmul_eq_mul] at hlarge
  have hbound := hk k
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_mul hC.ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hbound
  nlinarith only [hlarge, hbound]

/-- A polynomial upper bound on the finite height-test parameter implies
the corresponding test on exponent loads, with all positive slack removed. -/
theorem heightTest_of_polynomial_bound {w12 w23 w31 τ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      HeightTest (scaledLoads N w12 w23 w31) (Real.logb 2 (C * (N : ℝ) ^ (τ + ε)))) :
    HeightTest (loads w12 w23 w31) τ := by
  intro a ha
  let M := ∑ i, a i * loads w12 w23 w31 i
  let D := ∑ i, Real.sqrt (1 + a i ^ 2) - 1
  have hD : 0 < D := heightDenom_pos a
  change M ≤ τ * D
  apply (div_le_iff₀ hD).mp
  apply le_of_dyadic_log_bound
  intro ε hε
  obtain ⟨C, hC, hN⟩ := h ε hε
  refine ⟨C, hC, fun k => ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hD]
  have hstep : (k : ℝ) * M ≤ ∑ i, a i * scaledLoads (2 ^ k) w12 w23 w31 i := by
    dsimp only [M]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (dyadic_load_le k _ _ _ i) (ha i).le
  exact hstep.trans (hN (2 ^ k) (Nat.one_le_pow _ _ (by decide)) a ha)

/-- Height tests pass to the infimum of any nonempty set of admissible exponents. -/
theorem heightTest_sInf {m : Fin 3 → ℝ} {S : Set ℝ} (hS : S.Nonempty)
    (h : ∀ τ ∈ S, HeightTest m τ) : HeightTest m (sInf S) := by
  intro a ha
  have hD := heightDenom_pos a
  apply (div_le_iff₀ hD).mp
  exact le_csInf hS fun τ hτ => (div_le_iff₀ hD).mpr (h τ hτ a ha)

end

end SpectralBooks
end LinearAlgebra
end OAI


