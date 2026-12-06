-- Prove2me | Definitions.hex_67.hex_f7.Def_RNotes_PartI_Chapter02_ModularM57
-- name    : RNotes_PartI_Chapter02_ModularM57
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:43:11.477368+00:00
-- url     : https://prove2.me/theorems/67f7436b-14cc-5ebc-abcb-010f77da69d6
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.ModularM57
-- statement:
--   Support module `RNotes.PartI.Chapter02.ModularM57` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 50 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.ModularM57 of the rnote repository at 10f18208.

import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Degree-(5,7) eta identity: finite certificate (Q16921)

Seven weight-six eta-products at level 35 give a vanishing residual.
This file proves the finite coefficient calculation for the actual
truncated polynomials, including the semantic correctness of the
coefficient update and the arithmetic eta-quotient conditions.

The analytic implication is deliberately separated into an interface
requiring an actual modular form, a coefficient bridge and a vanishing
theorem. No analytic modularity or Sturm axiom is declared.

The main theorem `finite_sturm_certificate` is unconditional and verified
by `decide`: all coefficients of the linear combination through degree 24
are exactly zero.
-/

namespace RNotes.PartI.Chapter02.ModularM57

open scoped BigOperators MatrixGroups
open UpperHalfPlane

/-- Level of the eta identity. -/
def level : ℕ := 35

/-- Weight of the eta-products. -/
def weight : ℕ := 6

/-- Index of Γ₀(35) in SL₂(ℤ). -/
def levelIndex : ℕ := (5+1)*(7+1)

/-- Sturm bound: weight * index / 12. -/
def bound : ℕ := weight * levelIndex / 12

theorem bound_eq : bound = 24 := by decide

/-- A row in the eta-product table: exponents (i,j) and coefficient c. -/
structure Row where
  i : ℕ
  j : ℕ
  c : ℤ

/-- The seven rows of the degree-(5,7) eta identity. -/
def row : Fin 7 → Row :=
  ![⟨5,5,1⟩,⟨3,3,-5⟩,⟨1,1,49⟩,⟨0,6,-1⟩,
    ⟨1,5,5⟩,⟨5,1,5⟩,⟨6,0,1⟩]

/-- Exponent of η(τ). -/
def r1 (r : Row) : ℕ := r.i

/-- Exponent of η(5τ). -/
def r5 (r : Row) : ℕ := r.j

/-- Exponent of η(7τ). -/
def r7 (r : Row) : ℕ := 6-r.i

/-- Exponent of η(35τ). -/
def r35 (r : Row) : ℕ := 6-r.j

/-- Total exponent sum. -/
def sumExp (r : Row) : ℕ := r1 r + r5 r + r7 r + r35 r

/-- Forward exponent sum (for order at ∞). -/
def sumForward (r : Row) : ℕ :=
  r1 r + 5*r5 r + 7*r7 r + 35*r35 r

/-- Backward exponent sum (for character condition). -/
def sumBackward (r : Row) : ℕ :=
  35*r1 r + 7*r5 r + 5*r7 r + r35 r

/-- q-shift of the eta-product. -/
def shift (r : Row) : ℕ := sumForward r / 24

/-- Product of divisors in the character. -/
def charProduct (r : Row) : ℕ :=
  5^(r5 r)*7^(r7 r)*35^(r35 r)

/-- Square root of the character product. -/
def charRoot (r : Row) : ℕ :=
  5^3 * 7^((12-r.i-r.j)/2)

/-- Divisors of the level 35. -/
def divisor : Fin 4 → ℕ := ![1,5,7,35]

/-- For the squarefree level 35 this numerator, divided by 24*d,
is the eta-product order at the cusp of denominator d. -/
def cuspNumerator (r : Row) (d : ℕ) : ℕ :=
  35*(Nat.gcd d 1)^2*r1 r +
  7*(Nat.gcd d 5)^2*r5 r +
  5*(Nat.gcd d 7)^2*r7 r +
  (Nat.gcd d 35)^2*r35 r

/-- Precomputed cusp orders for each row and divisor. -/
def cuspOrders : Fin 7 → Fin 4 → ℕ :=
  ![![9,9,3,3],![6,6,6,6],![3,3,9,9],![3,9,9,3],
    ![4,8,8,4],![8,4,4,8],![9,3,3,9]]

/-- Exact integer hypotheses of the classical eta-quotient criterion.
This is not itself a modularity theorem. -/
theorem row_arithmetic (i : Fin 7) :
    (row i).i ≤ 6 ∧ (row i).j ≤ 6 ∧
    sumExp (row i) = 2*weight ∧
    sumForward (row i) % 24 = 0 ∧
    sumBackward (row i) % 24 = 0 ∧
    charProduct (row i) = charRoot (row i)^2 := by
  fin_cases i <;> decide

/-- Cusp orders are positive and match the formula. -/
theorem row_cusp_orders (i : Fin 7) (j : Fin 4) :
    0 < cuspOrders i j ∧
    cuspNumerator (row i) (divisor j) =
      24*divisor j*cuspOrders i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Complete list of divisors of level 35. -/
theorem level_divisors_complete (d : ℕ) (hd : d ∣ level) :
    d=1 ∨ d=5 ∨ d=7 ∨ d=35 := by
  have hle : d ≤ 35 := Nat.le_of_dvd (by decide : 0 < level) hd
  interval_cases d <;> (try norm_num [level] at hd) <;> decide

/-! ## Exact finite products -/

/-- Every exponent δ*n <= bound is listed with its multiplicity r.
The inner n ranges from 1 to floor(bound/δ). -/
def block (δ r : ℕ) : List ℕ :=
  (List.range (bound/δ)).flatMap
    (fun k => List.replicate r (δ*(k+1)))

/-- All exponents for the eta-product factors. -/
def factors (r : Row) : List ℕ :=
  block 1 (r1 r) ++ block 5 (r5 r) ++
    block 7 (r7 r) ++ block 35 (r35 r)

local notation "Xz" => (Polynomial.X : Polynomial ℤ)

/-- Initial vector for X^m, keeping precisely degrees 0..bound. -/
def seed (m : ℕ) : List ℤ :=
  (List.range (bound+1)).map (fun n => if n=m then 1 else 0)

/-- Subtract the shifted coefficient vector. -/
def step (a : List ℤ) (d : ℕ) : List ℤ :=
  List.zipWith (fun x y : ℤ => x-y) a
    (List.replicate d 0 ++ a)

/-- Semantic certificate: list represents polynomial coefficients. -/
def Represents (a : List ℤ) (p : Polynomial ℤ) : Prop :=
  ∀ n : ℕ, n ≤ bound → a[n]? = some (p.coeff n)

lemma seed_correct (m : ℕ) : Represents (seed m) (Xz^m) := by
  intro n hn
  simp only [seed,List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hn),
    Polynomial.coeff_X_pow,Option.map_some]

/-- The list update implements multiplication by 1-X^d. -/
lemma step_correct (a : List ℤ) (p : Polynomial ℤ) (d : ℕ)
    (ha : Represents a p) :
    Represents (step a d) (p*(1-Xz^d)) := by
  intro n hn
  rw [step,List.getElem?_zipWith,ha n hn]
  by_cases hd : d ≤ n
  · have hs :
        (List.replicate d (0:ℤ) ++ a)[n]? =
          some (p.coeff (n-d)) := by
      rw [List.getElem?_append_right (by
        simpa only [List.length_replicate] using hd),
        List.length_replicate]
      exact ha (n-d) (le_trans (Nat.sub_le n d) hn)
    rw [hs]
    simp only [mul_sub,mul_one,Polynomial.coeff_sub,
      Polynomial.coeff_mul_X_pow',if_pos hd]
  · have hlt : n < d := Nat.lt_of_not_ge hd
    have hs :
        (List.replicate d (0:ℤ) ++ a)[n]? = some 0 := by
      rw [List.getElem?_append_left (by
        simpa only [List.length_replicate] using hlt)]
      exact List.getElem?_replicate_of_lt hlt
    rw [hs]
    simp only [mul_sub,mul_one,Polynomial.coeff_sub,
      Polynomial.coeff_mul_X_pow',if_neg hd]

def foldVec (a : List ℤ) (ds : List ℕ) : List ℤ :=
  ds.foldl step a

noncomputable def foldPoly (p : Polynomial ℤ) (ds : List ℕ) :
    Polynomial ℤ :=
  ds.foldl (fun p d => p*(1-Xz^d)) p

theorem fold_correct (ds : List ℕ) (a : List ℤ) (p : Polynomial ℤ)
    (ha : Represents a p) :
    Represents (foldVec a ds) (foldPoly p ds) := by
  induction ds generalizing a p with
  | nil => exact ha
  | cons d ds ih =>
      change Represents (foldVec (step a d) ds)
        (foldPoly (p*(1-Xz^d)) ds)
      exact ih _ _ (step_correct a p d ha)

/-- The actual finite eta-polynomial for this row. -/
noncomputable def rowPoly (i : Fin 7) : Polynomial ℤ :=
  foldPoly (Xz^(shift (row i))) (factors (row i))

def rowVec (i : Fin 7) : List ℤ :=
  foldVec (seed (shift (row i))) (factors (row i))

theorem rowVec_represents (i : Fin 7) :
    Represents (rowVec i) (rowPoly i) :=
  fold_correct _ _ _ (seed_correct _)

/-- A finite high-degree factor cannot affect any checked coefficient. -/
theorem high_factor_coeff (p : Polynomial ℤ) (d n : ℕ)
    (hd : bound < d) (hn : n ≤ bound) :
    (p*(1-Xz^d)).coeff n = p.coeff n := by
  have h : ¬ d ≤ n := by omega
  simp only [mul_sub,mul_one,Polynomial.coeff_sub,
    Polynomial.coeff_mul_X_pow',if_neg h,sub_zero]

theorem high_factors_coeff (ds : List ℕ) (p : Polynomial ℤ)
    (hd : ∀ d ∈ ds, bound < d) (n : ℕ) (hn : n ≤ bound) :
    (foldPoly p ds).coeff n = p.coeff n := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih =>
      have hhead := hd d (List.mem_cons_self ..)
      have htail : ∀ e ∈ ds, bound < e := by
        intro e he
        exact hd e (List.mem_cons_of_mem d he)
      change (foldPoly (p*(1-Xz^d)) ds).coeff n = p.coeff n
      rw [ih _ htail]
      exact high_factor_coeff p d n hhead hn

/-! ## Finite integer certificate: each row is computed, not assumed -/

/-- Expected coefficient vectors for each row. -/
def expected : Fin 7 → List ℤ :=
  ![[0, 0, 0, 1, -5, 5, 10, -15, -11, 20, -1, -30, 50, 34, -30, -94, -20, 44, -15, 105, 166, 60, -269, -130, -265],
    [0, 0, 0, 0, 0, 0, 1, -3, 0, 5, 0, -3, 2, -3, -6, 0, -6, 21, 9, -6, 0, 12, -15, -27, -38],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 1, -3, 5, 5, -2, 1, -1, -5, -5, -7],
    [0, 0, 0, 1, 0, 0, 0, 0, -6, 0, -6, 0, 0, 9, 0, 36, 0, 9, 10, 0, -54, 0, -54, -30, 10],
    [0, 0, 0, 0, 1, -1, -1, 0, 0, -4, 5, 1, 5, 5, 0, -5, 9, -25, -25, 9, -15, 0, 25, 35, 25],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -5, 5, 10, -15, -7, 0, 19, 10, -10, 4, -20, -28, 0, 34, 7, 65],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -6, 9, 10, -30, 0, 11, 42, 0, -70, 18, -54, 49, 90, 0, -22]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Each computed row vector matches the expected table. -/
theorem rowVec_eq_expected (i : Fin 7) :
    rowVec i = expected i := by
  fin_cases i <;> decide

def tabCoeff (i : Fin 7) (n : ℕ) : ℤ :=
  ((expected i)[n]?).getD 0

theorem rowPoly_coeff (i : Fin 7) (n : ℕ) (hn : n ≤ bound) :
    (rowPoly i).coeff n = tabCoeff i n := by
  have h := rowVec_represents i n hn
  rw [rowVec_eq_expected i] at h
  exact (congrArg (fun x : Option ℤ => x.getD 0) h).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The linear combination of all rows vanishes coefficient-wise. -/
theorem table_sum_zero (n : Fin (bound+1)) :
    ∑ i : Fin 7, (row i).c * tabCoeff i n.val = 0 := by
  change Fin 25 at n
  fin_cases n <;> decide

/-- The literal finite polynomial combination. -/
noncomputable def finiteM57 : Polynomial ℤ :=
  ∑ i : Fin 7, Polynomial.C (row i).c * rowPoly i

/-- Main unconditional finite Sturm coefficient theorem. -/
theorem finite_sturm_certificate (n : ℕ) (hn : n ≤ bound) :
    finiteM57.coeff n = 0 := by
  simp only [finiteM57,Polynomial.finset_sum_coeff,
    Polynomial.coeff_C_mul,rowPoly_coeff _ n hn]
  exact table_sum_zero ⟨n,Nat.lt_succ_of_le hn⟩

theorem finite_sturm_certificate_24 (n : ℕ) (hn : n ≤ 24) :
    finiteM57.coeff n = 0 :=
  finite_sturm_certificate n (by simpa only [bound_eq] using hn)

/-! ## The actual analytic residual and the precise missing transfer -/

/-- The eta-monomial for each row. -/
noncomputable def etaMonomial (i : Fin 7) (τ : ℍ) : ℂ :=
  ModularForm.eta (τ:ℂ) ^ r1 (row i) *
  ModularForm.eta (5*(τ:ℂ)) ^ r5 (row i) *
  ModularForm.eta (7*(τ:ℂ)) ^ r7 (row i) *
  ModularForm.eta (35*(τ:ℂ)) ^ r35 (row i)

/-- The degree-(5,7) eta combination. -/
noncomputable def etaM57 (τ : ℍ) : ℂ :=
  ∑ i : Fin 7, ((row i).c : ℂ) * etaMonomial i τ

/-- Image of the integer level-35 subgroup. -/
def Gamma35 : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 35).map
    (Matrix.SpecialLinearGroup.mapGL ℝ)

/-- Exact analytic closing interface. The three inputs are NOT
proved by the finite integer certificate:
  * F is a genuine modular form whose underlying function is etaM57;
  * its analytic q-expansion agrees with the finite polynomial
    coefficients through the checked bound;
  * the characteristic-zero level-35 weight-six vanishing theorem.

There is no axiom declaration and no claim that these inputs are
already present in the pinned library. -/
theorem etaM57_zero_of_sturm
    (F : ModularForm Gamma35 6)
    (hF : ∀ τ : ℍ, F τ = etaM57 τ)
    (hcoeff : ∀ n : ℕ, n ≤ bound →
      (UpperHalfPlane.qExpansion 1 (F : ℍ → ℂ)).coeff n =
        (finiteM57.coeff n : ℂ))
    (hvanish : ∀ g : ModularForm Gamma35 6,
      (∀ n : ℕ, n ≤ bound →
        (UpperHalfPlane.qExpansion 1 (g : ℍ → ℂ)).coeff n = 0) →
      g = 0) :
    ∀ τ : ℍ, etaM57 τ = 0 := by
  have hz : F = 0 := hvanish F (fun n hn => by
    rw [hcoeff n hn,finite_sturm_certificate n hn]
    simp)
  intro τ
  rw [← hF τ,hz]
  simp

end RNotes.PartI.Chapter02.ModularM57


