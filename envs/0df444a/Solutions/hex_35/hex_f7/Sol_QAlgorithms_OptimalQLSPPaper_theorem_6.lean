-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T11:01:08.400149+00:00
-- url     : https://prove2.me/submissions/bf8a50ba-dcb8-4ee3-b6ce-34ba31d4a5a0

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

-- ===== Defs =====

/-!
# QLS Theorem 6 — shared pure-Mathlib definitions (walk-filter / Zeno algorithm)

Logical space `L = Bool × Fin n` (`h = false` is the top block).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace QLST6

/-- Matrix action on Euclidean vectors (rectangular allowed; for square matrices this is
definitionally `QAlgorithms.act`). -/
def mact {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    EuclideanSpace ℂ m :=
  WithLp.toLp 2 (A *ᵥ WithLp.ofLp v)

/-- `|u⟩⟨u|` (definitionally the entries of `QAlgorithms.pureDensity u`). -/
def outer {ι : Type*} (u : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun a b => u a * star (u b)

/-- `v / ‖v‖` (zero stays zero). -/
def normalize {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  ((‖v‖⁻¹ : ℝ) : ℂ) • v

/-- The path `A_t = [[t I, (1-t) M], [(1-t) M†, -t I]]` on `Bool × Fin n`
(`false` = top block). -/
def pathA {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Bool × Fin n) (Bool × Fin n) ℂ :=
  Matrix.of fun p q =>
    if p.1 then
      (if q.1 then (if p.2 = q.2 then -(t : ℂ) else 0)
       else ((1 - t : ℝ) : ℂ) * star (M q.2 p.2))
    else
      (if q.1 then ((1 - t : ℝ) : ℂ) * M p.2 q.2
       else (if p.2 = q.2 then (t : ℂ) else 0))

/-- `β = (b̂; 0)`. -/
def betaVec {n : ℕ} (bh : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Bool × Fin n) :=
  WithLp.toLp 2 fun p => if p.1 then 0 else bh p.2

/-- Normalized solution of `A_t x = β`. -/
def pathSol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (bh : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    EuclideanSpace ℂ (Bool × Fin n) :=
  normalize (mact (pathA M t)⁻¹ (betaVec bh))

/-- The walk `W = (2P - I) U† (I - 2P)(I - 2|Eβ⟩⟨Eβ|) U`, `P = E E†`. -/
def walkOp {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (E : Matrix κ ι ℂ) (U : Matrix κ κ ℂ) (β : EuclideanSpace ℂ ι) : Matrix κ κ ℂ :=
  ((2 : ℂ) • (E * Eᴴ) - 1) * Uᴴ * (((1 : Matrix κ κ ℂ) - (2 : ℂ) • (E * Eᴴ)) *
    ((1 : Matrix κ κ ℂ) - (2 : ℂ) • outer (mact E β))) * U

/-- The filter `F = E† ((1/2^r) Σ_{j<2^r} W^j) E`. -/
def filterOp {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (E : Matrix κ ι ℂ) (U : Matrix κ κ ℂ) (β : EuclideanSpace ℂ ι) (r : ℕ) : Matrix ι ι ℂ :=
  Eᴴ * ((((2 : ℂ) ^ r)⁻¹) • ∑ j ∈ Finset.range (2 ^ r), (walkOp E U β) ^ j) * E

/-! ### Schedule -/

/-- Number of geometric intervals minus one: least `L` with `⌈κ⌉ ≤ 4^L`. -/
def schedL (kap : ℝ) : ℕ := Nat.clog 4 ⌈kap⌉₊

/-- Steps on interval `j`. -/
def schedM (L j : ℕ) : ℕ := 1024 * 2 ^ (L - j)

/-- Upper end `4^{-j}` of interval `j`. -/
def schedHi (j : ℕ) : ℝ := 1 / (4 : ℝ) ^ j

/-- Lower end of interval `j` (`4^{-(j+1)}`, or `0` for the last interval). -/
def schedLo (L j : ℕ) : ℝ := if j < L then 1 / (4 : ℝ) ^ (j + 1) else 0

/-- The full schedule: pairs `(t, r)` meaning "apply the filter at time `t` with `T = 2^r`".
First the geometric path from `t = 1` (exclusive) to `t = 0`, then `R` extra endpoint filters. -/
def schedule (kap : ℝ) (R : ℕ) : List (ℝ × ℕ) :=
  ((List.range (schedL kap + 1)).flatMap fun j =>
      (List.range (schedM (schedL kap) j)).map fun i =>
        (schedHi j - ((i + 1 : ℕ) : ℝ) * (schedHi j - schedLo (schedL kap) j) /
            (schedM (schedL kap) j : ℝ), 2 * j + 3)) ++
    List.replicate R (0, 2 * schedL kap + 3)

/-- Run the filters of a schedule, starting from `v0`. -/
def runFilters {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (E : Matrix κ ι ℂ) (U : ℝ → Matrix κ κ ℂ) (β : EuclideanSpace ℂ ι)
    (s : List (ℝ × ℕ)) (v0 : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  s.foldl (fun v p => mact (filterOp E (U p.1) β p.2) v) v0

end QLST6

end

-- ===== Abstract =====

/-! # Abstract linear algebra for the walk-filter algorithm (pure Mathlib) -/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace QLST6

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## Glue lemmas for `mact` -/

section glue

variable {m n o : Type*} [Fintype n] [Fintype o]

lemma A_mact_mul (A : Matrix m n ℂ) (B : Matrix n o ℂ) (v : EuclideanSpace ℂ o) :
    mact (A * B) v = mact A (mact B v) := by
  simp [mact, Matrix.mulVec_mulVec]

lemma A_mact_add (A : Matrix m n ℂ) (u v : EuclideanSpace ℂ n) :
    mact A (u + v) = mact A u + mact A v := by
  simp [mact, Matrix.mulVec_add]

lemma A_mact_sub (A : Matrix m n ℂ) (u v : EuclideanSpace ℂ n) :
    mact A (u - v) = mact A u - mact A v := by
  simp [mact, Matrix.mulVec_sub]

lemma A_mact_smul (A : Matrix m n ℂ) (c : ℂ) (v : EuclideanSpace ℂ n) :
    mact A (c • v) = c • mact A v := by
  simp [mact, Matrix.mulVec_smul]

lemma A_mact_neg (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    mact A (-v) = -mact A v := by
  simp [mact, Matrix.mulVec_neg]

lemma A_mact_addM (A B : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    mact (A + B) v = mact A v + mact B v := by
  simp [mact, Matrix.add_mulVec]

lemma A_mact_subM (A B : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    mact (A - B) v = mact A v - mact B v := by
  simp [mact, Matrix.sub_mulVec]

lemma A_mact_smulM (A : Matrix m n ℂ) (c : ℂ) (v : EuclideanSpace ℂ n) :
    mact (c • A) v = c • mact A v := by
  simp [mact, Matrix.smul_mulVec]

lemma A_mact_sumM {α : Type*} (s : Finset α) (A : α → Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    mact (∑ j ∈ s, A j) v = ∑ j ∈ s, mact (A j) v := by
  simp [mact, Matrix.sum_mulVec]

lemma A_mact_one [DecidableEq n] (v : EuclideanSpace ℂ n) : mact (1 : Matrix n n ℂ) v = v := by
  simp [mact]

lemma A_inner_mact [Fintype m] (A : Matrix m n ℂ) (u : EuclideanSpace ℂ m)
    (v : EuclideanSpace ℂ n) : inner ℂ u (mact A v) = inner ℂ (mact Aᴴ u) v := by
  simp only [mact, EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
    conjTranspose_conjTranspose, dotProduct_comm]

lemma A_mact_outer [DecidableEq n] (w v : EuclideanSpace ℂ n) :
    mact (outer w) v = inner ℂ w v • w := by
  ext i
  simp only [mact, outer, WithLp.ofLp_toLp, mulVec, dotProduct, of_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.star_def]; ring

end glue

lemma A_norm_eq_of_inner {n n' : Type*} [Fintype n] [Fintype n'] (a : EuclideanSpace ℂ n)
    (b : EuclideanSpace ℂ n') (h : inner ℂ a a = inner ℂ b b) : ‖a‖ = ‖b‖ := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'

lemma A_star_mul_self {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hU

lemma A_mul_star_self {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : U * Uᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hU

lemma A_inner_unitary {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (a b : EuclideanSpace ℂ n) :
    inner ℂ (mact U a) (mact U b) = inner ℂ a b := by
  rw [A_inner_mact, ← A_mact_mul, A_star_mul_self hU, A_mact_one]

lemma A_norm_unitary {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (a : EuclideanSpace ℂ n) :
    ‖mact U a‖ = ‖a‖ :=
  A_norm_eq_of_inner _ _ (A_inner_unitary hU a a)

lemma A_conjTranspose_mem {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ ∈ Matrix.unitaryGroup n ℂ :=
  Unitary.star_mem hU

omit [DecidableEq κ] in
lemma A_isom_inner (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) (a b : EuclideanSpace ℂ ι) :
    inner ℂ (mact E a) (mact E b) = inner ℂ a b := by
  rw [A_inner_mact, ← A_mact_mul, hE, A_mact_one]

lemma A_isom_norm (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) (a : EuclideanSpace ℂ ι) :
    ‖mact E a‖ = ‖a‖ :=
  A_norm_eq_of_inner _ _ (A_isom_inner E hE a a)

omit [DecidableEq κ] in
lemma A_isom_left (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) (a : EuclideanSpace ℂ ι) :
    mact Eᴴ (mact E a) = a := by
  rw [← A_mact_mul, hE, A_mact_one]

lemma A_coisom_norm_le (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) (w : EuclideanSpace ℂ κ) :
    ‖mact Eᴴ w‖ ≤ ‖w‖ := by
  have h1 : inner ℂ (mact Eᴴ w) (mact Eᴴ w) = inner ℂ (mact E (mact Eᴴ w)) w := by
    rw [A_inner_mact, conjTranspose_conjTranspose]
  have h2 : ‖mact Eᴴ w‖ ^ 2 ≤ ‖mact Eᴴ w‖ * ‖w‖ := by
    have h3 := norm_inner_le_norm (𝕜 := ℂ) (mact E (mact Eᴴ w)) w
    rw [← h1, A_isom_norm E hE, inner_self_eq_norm_sq_to_K] at h3
    simpa using h3
  nlinarith [norm_nonneg (mact Eᴴ w), norm_nonneg w]

lemma A_outer_mul_self {n : Type*} [Fintype n] (w : EuclideanSpace ℂ n) :
    outer w * outer w = inner ℂ w w • outer w := by
  ext i j
  simp only [outer, mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.star_def]; ring

lemma A_outer_conjTranspose {n : Type*} (w : EuclideanSpace ℂ n) : (outer w)ᴴ = outer w := by
  ext i j
  simp [outer, conjTranspose_apply, mul_comm]

/-- A Hermitian idempotent gives a unitary reflection. -/
lemma A_refl_mem {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℂ) (hQh : Qᴴ = Q)
    (hQ : Q * Q = Q) : (1 : Matrix n n ℂ) - (2 : ℂ) • Q ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, hQh, two_smul, star_ofNat, two_smul]
  have : ((1 : Matrix n n ℂ) - (Q + Q)) * (1 - (Q + Q)) = 1 + (4 : ℂ) • (Q * Q - Q) := by
    rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]; simp only [add_smul, one_smul]; noncomm_ring
  rw [this, hQ, sub_self, smul_zero, add_zero]

lemma A_refl_mem' {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℂ) (hQh : Qᴴ = Q)
    (hQ : Q * Q = Q) : (2 : ℂ) • Q - (1 : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ := by
  have h := Matrix.mem_unitaryGroup_iff.mp (A_refl_mem Q hQh hQ)
  rw [Matrix.mem_unitaryGroup_iff, show (2 : ℂ) • Q - 1 = -(1 - (2 : ℂ) • Q) by abel, star_neg,
    neg_mul_neg, h]

omit [DecidableEq κ] in
lemma A_proj_mul (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) : (E * Eᴴ) * (E * Eᴴ) = E * Eᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma A_proj_herm (E : Matrix κ ι ℂ) : (E * Eᴴ)ᴴ = E * Eᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

lemma A_walk_mem (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) (U : Matrix κ κ ℂ)
    (hU : U ∈ Matrix.unitaryGroup κ ℂ) (β : EuclideanSpace ℂ ι) (hβ : ‖β‖ = 1) :
    walkOp E U β ∈ Matrix.unitaryGroup κ ℂ := by
  have hR : outer (mact E β) * outer (mact E β) = outer (mact E β) := by
    rw [A_outer_mul_self, inner_self_eq_norm_sq_to_K, A_isom_norm E hE, hβ]; simp
  unfold walkOp
  refine mul_mem (mul_mem (mul_mem ?_ (A_conjTranspose_mem hU)) (mul_mem ?_ ?_)) hU
  · exact A_refl_mem' _ (A_proj_herm E) (A_proj_mul E hE)
  · exact A_refl_mem _ (A_proj_herm E) (A_proj_mul E hE)
  · exact A_refl_mem _ (A_outer_conjTranspose _) hR

lemma A_mact_pow_fix {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (a : EuclideanSpace ℂ n) (h : mact W a = a) (j : ℕ) : mact (W ^ j) a = a := by
  induction j with
  | zero => simp [A_mact_one]
  | succ j ih => rw [pow_succ, A_mact_mul, h, ih]

omit [DecidableEq ι] in
lemma A_filter_apply (E : Matrix κ ι ℂ) (U : Matrix κ κ ℂ) (β : EuclideanSpace ℂ ι) (r : ℕ)
    (v : EuclideanSpace ℂ ι) :
    mact (filterOp E U β r) v = mact Eᴴ (((2 : ℂ) ^ r)⁻¹ •
      ∑ j ∈ Finset.range (2 ^ r), mact (walkOp E U β ^ j) (mact E v)) := by
  simp only [filterOp, A_mact_mul, A_mact_smulM, A_mact_sumM]

/-- Key computation: the walk fixes `E x`. -/
lemma A_walk_fix (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) (U : Matrix κ κ ℂ)
    (hU : U ∈ Matrix.unitaryGroup κ ℂ) (β : EuclideanSpace ℂ ι) (hβ : ‖β‖ = 1)
    (x : EuclideanSpace ℂ ι) (c : ℂ) (hx : mact (Eᴴ * U * E) x = c • β) :
    mact (walkOp E U β) (mact E x) = mact E x := by
  set y := mact U (mact E x) with hy
  have hEy : mact Eᴴ y = c • β := by rw [hy, ← A_mact_mul, ← A_mact_mul, hx]
  have hββ : inner ℂ β β = 1 := by rw [inner_self_eq_norm_sq_to_K, hβ]; simp
  have hin : inner ℂ (mact E β) y = c := by
    have := A_inner_mact Eᴴ β y
    rw [conjTranspose_conjTranspose] at this
    rw [← this, hEy, inner_smul_right, hββ, mul_one]
  have h1 : mact ((1 : Matrix κ κ ℂ) - (2 : ℂ) • outer (mact E β)) y = y - (2 * c) • mact E β := by
    rw [A_mact_subM, A_mact_one, A_mact_smulM, A_mact_outer, hin, smul_smul]
  have h2 : mact ((1 : Matrix κ κ ℂ) - (2 : ℂ) • (E * Eᴴ)) (y - (2 * c) • mact E β) = y := by
    rw [A_mact_subM, A_mact_one, A_mact_smulM, A_mact_mul, A_mact_sub, A_mact_smul, hEy,
      A_isom_left E hE]
    simp only [A_mact_sub, A_mact_smul]
    module
  have h3 : mact Uᴴ y = mact E x := by
    rw [hy, ← A_mact_mul, A_star_mul_self hU, A_mact_one]
  have h4 : mact ((2 : ℂ) • (E * Eᴴ) - 1) (mact E x) = mact E x := by
    rw [A_mact_subM, A_mact_one, A_mact_smulM, A_mact_mul, A_isom_left E hE]
    module
  simp only [walkOp, A_mact_mul]
  rw [← hy, h1, h2, h3, h4]

theorem filter_fix (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) (U : Matrix κ κ ℂ)
    (hU : U ∈ Matrix.unitaryGroup κ ℂ) (β : EuclideanSpace ℂ ι) (hβ : ‖β‖ = 1)
    (x : EuclideanSpace ℂ ι) (c : ℂ) (hx : mact (Eᴴ * U * E) x = c • β) (r : ℕ) :
    mact (filterOp E U β r) x = x := by
  have hfix := A_walk_fix E hE U hU β hβ x c hx
  rw [A_filter_apply]
  simp_rw [A_mact_pow_fix _ _ hfix]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul, A_isom_left E hE]

omit [DecidableEq ι] [DecidableEq κ] in
lemma A_inner_coisom (E : Matrix κ ι ℂ) (a : EuclideanSpace ℂ ι) (w : EuclideanSpace ℂ κ) :
    inner ℂ a (mact Eᴴ w) = inner ℂ (mact E a) w := by
  rw [A_inner_mact, conjTranspose_conjTranspose]

theorem filter_perp (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) (U : Matrix κ κ ℂ)
    (hU : U ∈ Matrix.unitaryGroup κ ℂ) (β : EuclideanSpace ℂ ι) (hβ : ‖β‖ = 1)
    (x : EuclideanSpace ℂ ι) (c : ℂ) (hx : mact (Eᴴ * U * E) x = c • β) (r : ℕ)
    (v : EuclideanSpace ℂ ι) (hv : inner ℂ x v = 0) :
    inner ℂ x (mact (filterOp E U β r) v) = 0 := by
  have hfix := A_walk_fix E hE U hU β hβ x c hx
  have hW := A_walk_mem E hE U hU β hβ
  have ht : ∀ j, inner ℂ (mact E x) (mact (walkOp E U β ^ j) (mact E v)) = 0 := by
    intro j
    rw [← A_mact_pow_fix _ _ hfix j, A_inner_unitary (pow_mem hW j), A_isom_inner E hE, hv]
  rw [A_filter_apply, A_inner_coisom, inner_smul_right, inner_sum]
  simp [ht]

lemma A_telescope {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (y : EuclideanSpace ℂ n) (T : ℕ) :
    ∑ j ∈ Finset.range T, mact (W ^ j) (y - mact W y) = y - mact (W ^ T) y := by
  induction T with
  | zero => simp [A_mact_one]
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, A_mact_sub, ← A_mact_mul, ← pow_succ]
    abel

theorem filter_contract (E : Matrix κ ι ℂ) (hE : Eᴴ * E = 1) (U : Matrix κ κ ℂ)
    (hU : U ∈ Matrix.unitaryGroup κ ℂ) (β : EuclideanSpace ℂ ι) (hβ : ‖β‖ = 1)
    (x : EuclideanSpace ℂ ι) (hx1 : x ≠ 0) (c : ℂ) (hx : mact (Eᴴ * U * E) x = c • β)
    (K : ℝ) (hK : ∀ z, ‖z‖ ≤ K * ‖mact (Eᴴ * U * E)ᴴ z‖) (r : ℕ)
    (v : EuclideanSpace ℂ ι) (hv : inner ℂ x v = 0) :
    ‖mact (filterOp E U β r) v‖ ≤ K / 2 ^ r * ‖v‖ := by
  have hW := A_walk_mem E hE U hU β hβ
  set A := Eᴴ * U * E with hA
  have hinj : Function.Injective (Matrix.toEuclideanLin Aᴴ) := by
    intro a b hab
    have h0 : mact Aᴴ (a - b) = 0 := by
      rw [A_mact_sub]; exact sub_eq_zero.mpr hab
    have := hK (a - b)
    rw [h0, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨z, hz⟩ := hsurj v
  have hz' : mact Aᴴ z = v := hz
  have hc : c ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw⟩ := hsurj x
    have hw' : mact Aᴴ w = x := hw
    have hxx : inner ℂ x x = 0 := by
      nth_rewrite 2 [← hw']
      rw [A_inner_mact, conjTranspose_conjTranspose, hx, zero_smul, inner_zero_left]
    exact hx1 (inner_self_eq_zero.mp hxx)
  have hβz : inner ℂ β z = 0 := by
    have h1 : inner ℂ (c • β) z = 0 := by
      rw [← hx, ← conjTranspose_conjTranspose A, ← A_inner_mact, hz', hv]
    rw [inner_smul_left] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by simpa using hc)
  set y := mact Uᴴ (mact E z) with hy
  have hEy : mact Eᴴ y = v := by
    rw [hy, ← A_mact_mul, ← A_mact_mul, ← hz', hA, conjTranspose_mul, conjTranspose_mul,
      Matrix.mul_assoc, conjTranspose_conjTranspose]
  have hWy : mact (walkOp E U β) y = y - (2 : ℂ) • mact E v := by
    have h0 : mact U y = mact E z := by
      rw [hy, ← A_mact_mul, A_mul_star_self hU, A_mact_one]
    have h1 : mact ((1 : Matrix κ κ ℂ) - (2 : ℂ) • outer (mact E β)) (mact E z) = mact E z := by
      rw [A_mact_subM, A_mact_one, A_mact_smulM, A_mact_outer, A_isom_inner E hE, hβz]
      simp
    have h2 : mact ((1 : Matrix κ κ ℂ) - (2 : ℂ) • (E * Eᴴ)) (mact E z) = -mact E z := by
      rw [A_mact_subM, A_mact_one, A_mact_smulM, A_mact_mul, A_isom_left E hE]
      module
    have h3 : mact Uᴴ (-mact E z) = -y := by rw [A_mact_neg]
    have h4 : mact ((2 : ℂ) • (E * Eᴴ) - 1) (-y) = y - (2 : ℂ) • mact E v := by
      rw [A_mact_subM, A_mact_one, A_mact_smulM, A_mact_mul, A_mact_neg, A_mact_neg, hEy]
      module
    simp only [walkOp, A_mact_mul]
    rw [h0, h1, h2, h3, h4]
  set S := ∑ j ∈ Finset.range (2 ^ r), mact (walkOp E U β ^ j) (mact E v) with hS
  have hS2 : (2 : ℂ) • S = y - mact (walkOp E U β ^ (2 ^ r)) y := by
    rw [← A_telescope, hWy, sub_sub_cancel, hS, Finset.smul_sum]
    simp only [A_mact_smul]
  have hy_norm : ‖y‖ = ‖z‖ := by rw [hy, A_norm_unitary (A_conjTranspose_mem hU), A_isom_norm E hE]
  have hz_le : ‖z‖ ≤ K * ‖v‖ := by rw [← hz']; exact hK z
  have hS_le : ‖S‖ ≤ K * ‖v‖ := by
    have h1 : ‖(2 : ℂ) • S‖ ≤ ‖y‖ + ‖y‖ := by
      rw [hS2]
      refine (norm_sub_le _ _).trans ?_
      rw [A_norm_unitary (pow_mem hW _)]
    rw [norm_smul] at h1
    simp only [Complex.norm_ofNat] at h1
    linarith
  rw [A_filter_apply]
  refine (A_coisom_norm_le E hE _).trans ?_
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_ofNat, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hS_le (by positivity)

/-! ## Dyadic product of Hadamard-test operators -/

lemma A_dyadic_step (W : Matrix κ κ ℂ) (r : ℕ) :
    (((2 : ℂ) ^ r)⁻¹ • ∑ j ∈ Finset.range (2 ^ r), W ^ j) * ((2 : ℂ)⁻¹ • (1 + W ^ (2 ^ r))) =
      ((2 : ℂ) ^ (r + 1))⁻¹ • ∑ j ∈ Finset.range (2 ^ (r + 1)), W ^ j := by
  rw [smul_mul_smul_comm, ← mul_inv, ← pow_succ, show (2 : ℕ) ^ (r + 1) = 2 ^ r + 2 ^ r by ring,
    Finset.sum_range_add,
    mul_add, mul_one, Finset.sum_mul]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_add, add_comm]

lemma A_dyadic_comm (W : Matrix κ κ ℂ) (r : ℕ) :
    Commute ((2 : ℂ)⁻¹ • (1 + W ^ (2 ^ r))) (((2 : ℂ) ^ r)⁻¹ • ∑ j ∈ Finset.range (2 ^ r), W ^ j) := by
  refine (Commute.smul_left ?_ _).smul_right _
  refine Commute.sum_right _ _ _ fun j _ => ?_
  exact (Commute.one_left _).add_left (Commute.pow_pow_self W _ _)

theorem dyadic_prod (W : Matrix κ κ ℂ) (r : ℕ) :
    ((List.range r).map fun q => (2 : ℂ)⁻¹ • (1 + W ^ (2 ^ q))).prod =
      ((2 : ℂ) ^ r)⁻¹ • ∑ j ∈ Finset.range (2 ^ r), W ^ j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton, A_dyadic_step]

theorem dyadic_prod_reverse (W : Matrix κ κ ℂ) (r : ℕ) :
    ((List.range r).map fun q => (2 : ℂ)⁻¹ • (1 + W ^ (2 ^ q))).reverse.prod =
      ((2 : ℂ) ^ r)⁻¹ • ∑ j ∈ Finset.range (2 ^ r), W ^ j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.prod_append, ih,
      List.map_singleton, List.reverse_singleton, List.prod_singleton,
      (A_dyadic_comm W r).eq, A_dyadic_step]

/-! ## Tracking (approximate projection) lemma -/

/-- Potential `|⟨x,v⟩|² - 2 ‖v - ⟨x,v⟩ x‖²`. -/
def potential (x v : EuclideanSpace ℂ ι) : ℝ :=
  ‖inner ℂ x v‖ ^ 2 - 2 * ‖v - inner ℂ x v • x‖ ^ 2

omit [DecidableEq ι] in
/-- Pythagoras for the projection on a unit vector. -/
lemma A_pyth (y z : EuclideanSpace ℂ ι) (hy : ‖y‖ = 1) :
    ‖z‖ ^ 2 = ‖inner ℂ y z‖ ^ 2 + ‖z - inner ℂ y z • y‖ ^ 2 := by
  have hyy : inner ℂ y y = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; simp
  have h0 : inner ℂ (inner ℂ y z • y) (z - inner ℂ y z • y) = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, hyy]; ring
  have := norm_add_sq (𝕜 := ℂ) (inner ℂ y z • y) (z - inner ℂ y z • y)
  rw [h0, add_sub_cancel, norm_smul, hy, mul_one] at this
  rw [this]; simp

omit [DecidableEq ι] in
lemma A_inner_orth (y z : EuclideanSpace ℂ ι) (hy : ‖y‖ = 1) :
    inner ℂ y (z - inner ℂ y z • y) = 0 := by
  have hyy : inner ℂ y y = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; simp
  rw [inner_sub_right, inner_smul_right, hyy, mul_one, sub_self]

theorem track_step (x y v : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hv : ‖v‖ ≤ 1)
    (F : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (hFy : F y = y)
    (hFperp : ∀ w, inner ℂ y w = 0 → inner ℂ y (F w) = 0 ∧ ‖F w‖ ≤ 2⁻¹ * ‖w‖) :
    potential x v - 3 * ‖x - inner ℂ y x • y‖ ^ 2 ≤ potential y (F v) ∧ ‖F v‖ ≤ ‖v‖ := by
  have hyy : inner ℂ y y = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; simp
  set p := inner ℂ x v with hp
  set q := inner ℂ y v with hq
  set w := v - q • y with hw
  obtain ⟨hFw1, hFw2⟩ := hFperp w (A_inner_orth y v hy)
  have hFv : F v = q • y + F w := by
    rw [hw, map_sub, map_smul, hFy]; abel
  have hqF : inner ℂ y (F v) = q := by
    rw [hFv, inner_add_right, inner_smul_right, hyy, hFw1]; ring
  have hFv' : F v - inner ℂ y (F v) • y = F w := by rw [hqF, hFv]; abel
  have hpotF : potential y (F v) = ‖q‖ ^ 2 - 2 * ‖F w‖ ^ 2 := by
    rw [potential, hFv', hqF]
  have hnF : ‖F v‖ ^ 2 = ‖q‖ ^ 2 + ‖F w‖ ^ 2 := by
    rw [A_pyth y (F v) hy, hFv', hqF]
  have hnv : ‖v‖ ^ 2 = ‖q‖ ^ 2 + ‖w‖ ^ 2 := A_pyth y v hy
  have hnv' : ‖v‖ ^ 2 = ‖p‖ ^ 2 + ‖v - p • x‖ ^ 2 := A_pyth x v hx
  -- bound on `‖w‖`
  set s := ‖v - p • x‖ with hs
  set d := ‖x - inner ℂ y x • y‖ with hd
  have hp1 : ‖p‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) x v
    rw [hx, one_mul] at this; linarith
  have hQ : ∀ z : EuclideanSpace ℂ ι, ‖z - inner ℂ y z • y‖ ≤ ‖z‖ := fun z => by
    have := A_pyth y z hy
    have h2 : ‖z - inner ℂ y z • y‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [this]; exact le_add_of_nonneg_left (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have hwdec : w = ((v - p • x) - inner ℂ y (v - p • x) • y) + p • (x - inner ℂ y x • y) := by
    rw [hw, hq, inner_sub_right, inner_smul_right]; module
  have hwle : ‖w‖ ≤ s + d := by
    rw [hwdec]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have h1 := hQ (v - p • x)
    have h2 : ‖p‖ * d ≤ d := mul_le_of_le_one_left (norm_nonneg _) hp1
    linarith
  have hs0 : 0 ≤ s := norm_nonneg _
  have hd0 : 0 ≤ d := norm_nonneg _
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
  have hFw0 : 0 ≤ ‖F w‖ := norm_nonneg _
  have hFw2' : ‖F w‖ ^ 2 ≤ ‖w‖ ^ 2 / 4 := by
    have h := pow_le_pow_left₀ hFw0 hFw2 2
    have h' : (2⁻¹ * ‖w‖) ^ 2 = ‖w‖ ^ 2 / 4 := by ring
    linarith
  have hwsq : ‖w‖ ^ 2 ≤ 2 * s ^ 2 + 2 * d ^ 2 := by
    have h := pow_le_pow_left₀ hw0 hwle 2
    linarith [sq_nonneg (s - d), show (s + d) ^ 2 = s ^ 2 + 2 * s * d + d ^ 2 by ring,
      show (s - d) ^ 2 = s ^ 2 - 2 * s * d + d ^ 2 by ring]
  refine ⟨?_, ?_⟩
  · rw [hpotF, potential, ← hp]
    linarith
  · have : ‖F v‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith [sq_nonneg ‖w‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

end QLST6

end

-- ===== TraceDist =====

/-! # Trace distance of two pure states (pure Mathlib) -/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace QLST6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Same definition as `QAlgorithms.traceNorm`. -/
def traceNormM (X : Matrix ι ι ℂ) : ℝ := (cfc Real.sqrt (Xᴴ * X)).trace.re

/-- `|a⟩⟨b|`. -/
def A_tdOuter2 (a b : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => a i * star (b j)

omit [DecidableEq ι] in
lemma A_tdOuter2_mul (a b c d : EuclideanSpace ℂ ι) :
    A_tdOuter2 a b * A_tdOuter2 c d = inner ℂ b c • A_tdOuter2 a d := by
  ext i j
  simp only [A_tdOuter2, mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.star_def]; ring

omit [DecidableEq ι] in
lemma A_td_trace_outer2 (a b : EuclideanSpace ℂ ι) : (A_tdOuter2 a b).trace = inner ℂ b a := by
  simp only [A_tdOuter2, trace, diag_apply, of_apply, PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.star_def]

omit [Fintype ι] [DecidableEq ι] in
lemma A_tdOuter2_conjTranspose (a : EuclideanSpace ℂ ι) : (A_tdOuter2 a a)ᴴ = A_tdOuter2 a a := by
  ext i j
  simp [A_tdOuter2, conjTranspose_apply, mul_comm]

/-- On a spectrum point, `μ³ = λ² μ` forces `|μ| = λ⁻¹ μ²`. -/
lemma A_td_abs_eq_of_cube (l μ : ℝ) (hl : 0 ≤ l) (h : μ ^ 3 - l ^ 2 * μ = 0) :
    Real.sqrt (μ ^ 2) = l⁻¹ * μ ^ 2 := by
  rw [Real.sqrt_sq_eq_abs]
  have h' : μ * ((μ - l) * (μ + l)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h0 | h0
  · simp [h0]
  rcases mul_eq_zero.mp h0 with h1 | h1
  · have : μ = l := by linarith
    subst this
    rcases hl.lt_or_eq with hl | hl
    · rw [abs_of_nonneg hl.le]; field_simp
    · simp [← hl]
  · have : μ = -l := by linarith
    subst this
    rcases hl.lt_or_eq with hl | hl
    · rw [abs_neg, abs_of_nonneg hl.le]; field_simp
    · simp [← hl]

theorem traceNorm_outer_sub (u x : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) :
    2⁻¹ * traceNormM (outer u - outer x) ≤ Real.sqrt (1 - ‖inner ℂ x u‖ ^ 2) := by
  set p := inner ℂ x u with hp
  have hpu : ‖p‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) x u
    rw [hx, hu] at this; simpa using this
  set l := Real.sqrt (1 - ‖p‖ ^ 2) with hl
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have hl2 : l ^ 2 = 1 - ‖p‖ ^ 2 := by
    rw [hl, Real.sq_sqrt]; nlinarith [norm_nonneg p]
  have huu : inner ℂ u u = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hxx : inner ℂ x x = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have hux : inner ℂ u x = star p := by
    rw [hp, ← inner_conj_symm]; rfl
  have hpp : (1 : ℂ) - p * star p = ((l ^ 2 : ℝ) : ℂ) := by
    rw [hl2, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  set X : Matrix ι ι ℂ := A_tdOuter2 u u - A_tdOuter2 x x with hX
  have hXo : outer u - outer x = X := rfl
  have hXh : Xᴴ = X := by
    rw [hX, conjTranspose_sub, A_tdOuter2_conjTranspose, A_tdOuter2_conjTranspose]
  have hXsa : IsSelfAdjoint X := hXh
  have hX2 : X * X = A_tdOuter2 u u - star p • A_tdOuter2 u x - p • A_tdOuter2 x u + A_tdOuter2 x x := by
    simp only [hX, sub_mul, mul_sub, A_tdOuter2_mul, huu, hxx, hux, one_smul]
    rw [← hp]; abel
  have hX3 : X ^ 3 = ((l ^ 2 : ℝ) : ℂ) • X := by
    rw [pow_succ, pow_two, hX2, ← hpp]
    conv_lhs => rw [hX]
    simp only [sub_mul, mul_sub, add_mul, smul_mul_assoc, A_tdOuter2_mul,
      huu, hxx, hux, smul_smul, one_smul, ← hp]
    rw [hX]; module
  have htr : (X * X).trace.re = 2 * l ^ 2 := by
    rw [hX2]
    simp only [trace_add, trace_sub, trace_smul, A_td_trace_outer2, huu, hxx, hux, smul_eq_mul, ← hp]
    have : (1 : ℂ) - star p * p - p * star p + 1 = 2 * ((l ^ 2 : ℝ) : ℂ) := by
      rw [← hpp]; ring
    rw [this, show (2 : ℂ) * ((l ^ 2 : ℝ) : ℂ) = ((2 * l ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  -- spectrum of X
  have hspec : ∀ μ ∈ spectrum ℝ X, μ ^ 3 - l ^ 2 * μ = 0 := by
    intro μ hμ
    have hc : cfc (fun t : ℝ => t ^ 3 - l ^ 2 * t) X = 0 := by
      rw [cfc_sub _ _ X (by fun_prop) (by fun_prop), cfc_pow_id X 3 hXsa,
        cfc_const_mul _ _ X (by fun_prop), cfc_id' ℝ X hXsa, hX3, ← Complex.coe_smul, sub_self]
    have hmem : (fun t : ℝ => t ^ 3 - l ^ 2 * t) μ ∈ spectrum ℝ (cfc (fun t : ℝ => t ^ 3 - l ^ 2 * t) X) := by
      rw [cfc_map_spectrum _ X hXsa (by fun_prop)]
      exact Set.mem_image_of_mem _ hμ
    rw [hc, spectrum.mem_iff, sub_zero] at hmem
    by_contra hne
    exact hmem ((isUnit_iff_ne_zero.mpr hne).map (algebraMap ℝ (Matrix ι ι ℂ)))
  have hcfc : cfc Real.sqrt (Xᴴ * X) = l⁻¹ • (X * X) := by
    have h1 : Xᴴ * X = cfc (fun t : ℝ => t ^ 2) X := by
      rw [hXh, cfc_pow_id X 2 hXsa, pow_two]
    rw [h1, ← cfc_comp Real.sqrt (fun t : ℝ => t ^ 2) X hXsa (by fun_prop) (by fun_prop)]
    show cfc (fun t : ℝ => Real.sqrt (t ^ 2)) X = _
    rw [cfc_congr (g := fun t : ℝ => l⁻¹ * t ^ 2)
      (fun μ hμ => A_td_abs_eq_of_cube l μ hl0 (hspec μ hμ))]
    rw [cfc_const_mul _ _ X (by fun_prop), cfc_pow_id X 2 hXsa, pow_two]
  unfold traceNormM
  rw [hXo, hcfc, trace_smul, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul, htr]
  rcases hl0.lt_or_eq with h | h
  · field_simp; rfl
  · rw [← h]; simp

end QLST6

end

-- ===== Logical =====

/-! # Path, schedule and the logical (abstract) algorithm — proofs (agent B) -/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace QLST6

/-! ## Generic `mact` facts -/

section mactFacts
variable {m ι : Type*} [Fintype ι]

theorem B_mact_add (A : Matrix m ι ℂ) (x y : EuclideanSpace ℂ ι) :
    mact A (x + y) = mact A x + mact A y := by
  simp [mact, Matrix.mulVec_add]

theorem B_mact_smul (A : Matrix m ι ℂ) (c : ℂ) (x : EuclideanSpace ℂ ι) :
    mact A (c • x) = c • mact A x := by
  simp [mact, Matrix.mulVec_smul]

theorem B_mact_sub (A : Matrix m ι ℂ) (x y : EuclideanSpace ℂ ι) :
    mact A (x - y) = mact A x - mact A y := by
  simp [mact, Matrix.mulVec_sub]

theorem B_mact_zero (A : Matrix m ι ℂ) : mact A (0 : EuclideanSpace ℂ ι) = 0 := by
  simp [mact]

theorem B_mact_mul {k : Type*} [Fintype k] (A : Matrix m k ℂ) (B : Matrix k ι ℂ)
    (x : EuclideanSpace ℂ ι) : mact (A * B) x = mact A (mact B x) := by
  simp [mact, Matrix.mulVec_mulVec]

theorem B_mact_one [DecidableEq ι] (x : EuclideanSpace ℂ ι) : mact (1 : Matrix ι ι ℂ) x = x := by
  simp [mact]

theorem B_inner_mact [Fintype m] (A : Matrix m ι ℂ) (x : EuclideanSpace ℂ m)
    (y : EuclideanSpace ℂ ι) : inner ℂ x (mact A y) = inner ℂ (mact Aᴴ x) y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [mact, star_mulVec, conjTranspose_conjTranspose]
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

/-- The linear map given by `mact`. -/
def B_lin (A : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun := mact A
  map_add' := B_mact_add A
  map_smul' := B_mact_smul A

theorem B_lin_apply (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : B_lin A x = mact A x := rfl

end mactFacts

/-- Adjoint of a contraction is a contraction. -/
theorem B_adj_contr {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM1 : ∀ w, ‖mact M w‖ ≤ ‖w‖)
    (w : EuclideanSpace ℂ (Fin n)) : ‖mact Mᴴ w‖ ≤ ‖w‖ := by
  have h1 : inner ℂ w (mact M (mact Mᴴ w)) = ((‖mact Mᴴ w‖ : ℂ)) ^ 2 := by
    rw [B_inner_mact, inner_self_eq_norm_sq_to_K]; rfl
  have h2 : ‖mact Mᴴ w‖ ^ 2 ≤ ‖w‖ * ‖mact Mᴴ w‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) w (mact M (mact Mᴴ w))
    rw [h1] at this
    simp only [norm_pow, Complex.norm_real, norm_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hM1 _) (norm_nonneg _))
  rcases (norm_nonneg (mact Mᴴ w)).lt_or_eq with h | h
  · nlinarith
  · rw [← h]; exact norm_nonneg _

/-! ## Blocks -/

section blocks
variable {n : ℕ}

/-- Block `b` of a vector on `Bool × Fin n`. -/
def B_blk (u : EuclideanSpace ℂ (Bool × Fin n)) (b : Bool) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => u (b, i)

theorem B_norm_sq_split (u : EuclideanSpace ℂ (Bool × Fin n)) :
    ‖u‖ ^ 2 = ‖B_blk u false‖ ^ 2 + ‖B_blk u true‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp [B_blk, add_comm]

theorem B_inner_split (u v : EuclideanSpace ℂ (Bool × Fin n)) :
    inner ℂ u v = inner ℂ (B_blk u false) (B_blk v false) + inner ℂ (B_blk u true) (B_blk v true) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [B_blk, add_comm]

/-- `Z u = (u₀; -u₁)`. -/
def B_Z (u : EuclideanSpace ℂ (Bool × Fin n)) : EuclideanSpace ℂ (Bool × Fin n) :=
  WithLp.toLp 2 fun p => if p.1 then -u p else u p

/-- `B u = (M u₁; M† u₀)`. -/
def B_B (M : Matrix (Fin n) (Fin n) ℂ) (u : EuclideanSpace ℂ (Bool × Fin n)) :
    EuclideanSpace ℂ (Bool × Fin n) :=
  WithLp.toLp 2 fun p => if p.1 then (mact Mᴴ (B_blk u false)) p.2 else (mact M (B_blk u true)) p.2

theorem B_blk_Z (u : EuclideanSpace ℂ (Bool × Fin n)) :
    B_blk (B_Z u) false = B_blk u false ∧ B_blk (B_Z u) true = -B_blk u true := by
  constructor <;> ext i <;> simp [B_blk, B_Z]

theorem B_blk_B (M : Matrix (Fin n) (Fin n) ℂ) (u : EuclideanSpace ℂ (Bool × Fin n)) :
    B_blk (B_B M u) false = mact M (B_blk u true) ∧ B_blk (B_B M u) true = mact Mᴴ (B_blk u false) := by
  constructor <;> ext i <;> simp [B_blk, B_B]

theorem B_path_act (M : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (u : EuclideanSpace ℂ (Bool × Fin n)) :
    mact (pathA M t) u = (t : ℂ) • B_Z u + ((1 - t : ℝ) : ℂ) • B_B M u := by
  ext ⟨b, i⟩
  cases b <;>
  simp [mact, pathA, B_Z, B_B, B_blk, mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.mul_sum, ite_mul, mul_assoc] <;> ring

theorem B_norm_Z (u : EuclideanSpace ℂ (Bool × Fin n)) : ‖B_Z u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), B_norm_sq_split, B_norm_sq_split u,
    (B_blk_Z u).1, (B_blk_Z u).2, norm_neg]

theorem B_norm_B_sq (M : Matrix (Fin n) (Fin n) ℂ) (u : EuclideanSpace ℂ (Bool × Fin n)) :
    ‖B_B M u‖ ^ 2 = ‖mact M (B_blk u true)‖ ^ 2 + ‖mact Mᴴ (B_blk u false)‖ ^ 2 := by
  rw [B_norm_sq_split, (B_blk_B M u).1, (B_blk_B M u).2]

theorem B_re_inner_ZB (M : Matrix (Fin n) (Fin n) ℂ) (u : EuclideanSpace ℂ (Bool × Fin n)) :
    RCLike.re (inner ℂ (B_Z u) (B_B M u)) = 0 := by
  rw [B_inner_split, (B_blk_Z u).1, (B_blk_Z u).2, (B_blk_B M u).1, (B_blk_B M u).2,
    inner_neg_left, B_inner_mact (Mᴴ), conjTranspose_conjTranspose]
  rw [← inner_conj_symm (𝕜 := ℂ) (B_blk u false) (mact M (B_blk u true)), map_add, map_neg,
    RCLike.conj_re]
  ring

end blocks

/-! ## Path lemmas -/

section path
variable {n : ℕ}

theorem B_path_norm_sq (M : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (u : EuclideanSpace ℂ (Bool × Fin n)) :
    ‖mact (pathA M t) u‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 + (1 - t) ^ 2 * ‖B_B M u‖ ^ 2 := by
  rw [B_path_act, norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, inner_smul_left, inner_smul_right, B_norm_Z]
  have h0 := B_re_inner_ZB M u
  have h1 : RCLike.re ((starRingEnd ℂ) (t : ℂ) * (((1 - t : ℝ) : ℂ) * inner ℂ (B_Z u) (B_B M u))) =
      t * (1 - t) * RCLike.re (inner ℂ (B_Z u) (B_B M u)) := by
    rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]; exact Complex.re_ofReal_mul _ _
  rw [h1, h0, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs]
  ring

theorem B_B_le (M : Matrix (Fin n) (Fin n) ℂ) (hM1 : ∀ w, ‖mact M w‖ ≤ ‖w‖)
    (u : EuclideanSpace ℂ (Bool × Fin n)) : ‖B_B M u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), B_norm_B_sq, B_norm_sq_split u]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hM1 (B_blk u true)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (B_adj_contr M hM1 (B_blk u false)) 2
  linarith

theorem B_B_ge (M : Matrix (Fin n) (Fin n) ℂ) (kap : ℝ)
    (hMinv : ∀ w, ‖w‖ ≤ kap * ‖mact M w‖) (hMinvH : ∀ w, ‖w‖ ≤ kap * ‖mact Mᴴ w‖)
    (u : EuclideanSpace ℂ (Bool × Fin n)) : ‖u‖ ^ 2 ≤ kap ^ 2 * ‖B_B M u‖ ^ 2 := by
  rw [B_norm_B_sq, B_norm_sq_split u]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hMinv (B_blk u true)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hMinvH (B_blk u false)) 2
  rw [mul_pow] at h1 h2
  rw [mul_add]; linarith

theorem B_lower_kap (M : Matrix (Fin n) (Fin n) ℂ) (kap : ℝ) (hk : 1 ≤ kap)
    (hMinv : ∀ w, ‖w‖ ≤ kap * ‖mact M w‖) (hMinvH : ∀ w, ‖w‖ ≤ kap * ‖mact Mᴴ w‖) (t : ℝ)
    (u : EuclideanSpace ℂ (Bool × Fin n)) : ‖u‖ ≤ 2 * kap * ‖mact (pathA M t) u‖ := by
  have hB := B_B_ge M kap hMinv hMinvH u
  have hkpos : 0 ≤ kap := by linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, B_path_norm_sq]
  have ha : 0 ≤ ‖u‖ ^ 2 := by positivity
  have hk2 : 1 ≤ kap ^ 2 := one_le_pow₀ hk
  nlinarith [mul_le_mul_of_nonneg_left hB (sq_nonneg (1 - t)),
    mul_le_mul_of_nonneg_left hk2 (mul_nonneg (sq_nonneg t) ha),
    mul_nonneg (sq_nonneg (2 * t - 1)) ha]

theorem B_lower_t (M : Matrix (Fin n) (Fin n) ℂ) (t K : ℝ) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hKt : 1 ≤ K * t) (u : EuclideanSpace ℂ (Bool × Fin n)) :
    ‖u‖ ≤ K * ‖mact (pathA M t) u‖ := by
  have h : t * ‖u‖ ≤ ‖mact (pathA M t) u‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), B_path_norm_sq, mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sq_nonneg ‖B_B M u‖)]
  calc ‖u‖ ≤ (K * t) * ‖u‖ := le_mul_of_one_le_left (norm_nonneg _) hKt
    _ = K * (t * ‖u‖) := by ring
    _ ≤ K * ‖mact (pathA M t) u‖ := mul_le_mul_of_nonneg_left h hK

theorem B_isUnit_of_inj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (h : ∀ u, mact A u = 0 → u = 0) : IsUnit A := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : mact A (WithLp.toLp 2 (v - w)) = 0 := by simp [mact, mulVec_sub, hvw]
  have := congrArg WithLp.ofLp (h _ h0)
  simpa [sub_eq_zero] using this

theorem B_isUnit_of_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (K : ℝ)
    (hK : ∀ u, ‖u‖ ≤ K * ‖mact A u‖) : IsUnit A := by
  refine B_isUnit_of_inj A fun u hu => ?_
  have := hK u
  rw [hu, norm_zero, mul_zero, norm_le_zero_iff] at this
  exact this

theorem B_norm_beta (bh : EuclideanSpace ℂ (Fin n)) : ‖betaVec bh‖ = ‖bh‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), B_norm_sq_split]
  have h0 : B_blk (betaVec bh) false = bh := by ext i; simp [B_blk, betaVec]
  have h1 : B_blk (betaVec bh) true = 0 := by ext i; simp [B_blk, betaVec]
  rw [h0, h1]; simp

theorem B_sol (M : Matrix (Fin n) (Fin n) ℂ) (bh : EuclideanSpace ℂ (Fin n)) (t : ℝ)
    (hA : IsUnit (pathA M t)) (hb : ‖betaVec bh‖ = 1) :
    ‖pathSol M bh t‖ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ mact (pathA M t) (pathSol M bh t) = c • betaVec bh := by
  have hAw : mact (pathA M t) (mact (pathA M t)⁻¹ (betaVec bh)) = betaVec bh := by
    rw [← B_mact_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA), B_mact_one]
  have hw : mact (pathA M t)⁻¹ (betaVec bh) ≠ 0 := by
    intro h; rw [h, B_mact_zero] at hAw; rw [← hAw, norm_zero] at hb; norm_num at hb
  have hwn : ‖mact (pathA M t)⁻¹ (betaVec bh)‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  refine ⟨?_, ((‖mact (pathA M t)⁻¹ (betaVec bh)‖⁻¹ : ℝ) : ℂ), ?_, ?_⟩
  · simp only [pathSol, normalize]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hwn]
  · exact_mod_cast inv_ne_zero hwn
  · simp only [pathSol, normalize]; rw [B_mact_smul, hAw]

theorem B_best {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℂ ι) (hy : ‖y‖ = 1) (μ : ℂ) :
    ‖x - inner ℂ y x • y‖ ≤ ‖x - μ • y‖ := by
  have horth : inner ℂ (x - inner ℂ y x • y) ((inner ℂ y x - μ) • y) = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hy,
      inner_conj_symm]
    simp
  have heq : x - μ • y = (x - inner ℂ y x • y) + (inner ℂ y x - μ) • y := by
    rw [sub_smul]; abel
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← heq] at this
  rw [mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _), this]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

theorem B_diff (M : Matrix (Fin n) (Fin n) ℂ) (hM1 : ∀ w, ‖mact M w‖ ≤ ‖w‖) (t s : ℝ)
    (u : EuclideanSpace ℂ (Bool × Fin n)) :
    ‖mact (pathA M t) u - mact (pathA M s) u‖ ≤ 2 * |t - s| * ‖u‖ := by
  have heq : mact (pathA M t) u - mact (pathA M s) u = ((t - s : ℝ) : ℂ) • (B_Z u - B_B M u) := by
    rw [B_path_act, B_path_act]; push_cast; module
  rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hB := B_B_le M hM1 u
  calc |t - s| * ‖B_Z u - B_B M u‖ ≤ |t - s| * (‖B_Z u‖ + ‖B_B M u‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
    _ ≤ 2 * |t - s| * ‖u‖ := by rw [B_norm_Z]; nlinarith [abs_nonneg (t - s)]

theorem B_move {ι : Type*} [Fintype ι] (x y β : EuclideanSpace ℂ ι) (hy : ‖y‖ = 1) (cs ct : ℂ)
    (hct : ct ≠ 0) (As At : Matrix ι ι ℂ) (hx : mact As x = cs • β) (hy' : mact At y = ct • β)
    (K : ℝ) (hK : ∀ u, ‖u‖ ≤ K * ‖mact At u‖) :
    ‖x - inner ℂ y x • y‖ ≤ K * ‖mact At x - mact As x‖ := by
  calc ‖x - inner ℂ y x • y‖ ≤ ‖x - (cs / ct) • y‖ := B_best x y hy _
    _ ≤ K * ‖mact At (x - (cs / ct) • y)‖ := hK _
    _ = K * ‖mact At x - mact As x‖ := by
        rw [B_mact_sub, B_mact_smul, hy', hx, smul_smul, div_mul_cancel₀ _ hct]

theorem B_sol_one (M : Matrix (Fin n) (Fin n) ℂ) (bh : EuclideanSpace ℂ (Fin n)) (hb : ‖bh‖ = 1) :
    pathSol M bh 1 = betaVec bh := by
  have hZ : B_Z (betaVec bh) = betaVec bh := by
    ext ⟨b, i⟩; cases b <;> simp [B_Z, betaVec]
  have hA : mact (pathA M 1) (betaVec bh) = betaVec bh := by rw [B_path_act, hZ]; simp
  have hU : IsUnit (pathA M 1) :=
    B_isUnit_of_lower _ 1 (B_lower_t M 1 1 zero_le_one zero_le_one (by norm_num))
  have hinv : mact (pathA M 1)⁻¹ (betaVec bh) = betaVec bh := by
    conv_lhs => rw [← hA]
    rw [← B_mact_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hU), B_mact_one]
  simp only [pathSol, normalize]; rw [hinv, B_norm_beta, hb]; simp

end path

/-- The endpoint solution: `x₀ = (0; M⁻¹ b̂ / ‖M⁻¹ b̂‖)`. -/
theorem pathSol_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M)
    (bh : EuclideanSpace ℂ (Fin n)) (hb : bh ≠ 0) :
    pathSol M bh 0 = WithLp.toLp 2 fun p => if p.1 then (normalize (mact M⁻¹ bh)) p.2 else 0 := by
  have hdet := (isUnit_iff_isUnit_det M).mp hM
  set w := mact M⁻¹ bh with hw
  set v : EuclideanSpace ℂ (Bool × Fin n) := WithLp.toLp 2 fun p => if p.1 then w p.2 else 0
    with hv
  have hv1 : B_blk v true = w := by ext i; simp [B_blk, v]
  have hv0 : B_blk v false = 0 := by ext i; simp [B_blk, v]
  have hMw : mact M w = bh := by rw [hw, ← B_mact_mul, mul_nonsing_inv _ hdet, B_mact_one]
  have hBv : B_B M v = betaVec bh := by
    ext ⟨b, i⟩; cases b <;> simp [B_B, hv1, hv0, hMw, betaVec, B_mact_zero]
  have hAv : mact (pathA M 0) v = betaVec bh := by rw [B_path_act, hBv]; simp
  -- invertibility of `A_0`
  have hMinj : ∀ u, mact M u = 0 → u = 0 := by
    intro u hu
    have : mact M⁻¹ (mact M u) = u := by
      rw [← B_mact_mul, nonsing_inv_mul _ hdet, B_mact_one]
    rw [← this, hu, B_mact_zero]
  have hMHinj : ∀ u, mact Mᴴ u = 0 → u = 0 := by
    intro u hu
    have : mact (M⁻¹)ᴴ (mact Mᴴ u) = u := by
      rw [← B_mact_mul, ← conjTranspose_mul, mul_nonsing_inv _ hdet, conjTranspose_one, B_mact_one]
    rw [← this, hu, B_mact_zero]
  have hA0 : IsUnit (pathA M 0) := by
    refine B_isUnit_of_inj _ fun u hu => ?_
    have h1 := B_path_norm_sq M 0 u
    rw [hu, B_norm_B_sq] at h1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      one_pow, one_mul, zero_mul, zero_add] at h1
    have e1 : mact M (B_blk u true) = 0 := by
      apply norm_eq_zero.mp; nlinarith [sq_nonneg ‖mact M (B_blk u true)‖,
        sq_nonneg ‖mact Mᴴ (B_blk u false)‖, norm_nonneg (mact M (B_blk u true))]
    have e0 : mact Mᴴ (B_blk u false) = 0 := by
      apply norm_eq_zero.mp; nlinarith [sq_nonneg ‖mact M (B_blk u true)‖,
        sq_nonneg ‖mact Mᴴ (B_blk u false)‖, norm_nonneg (mact Mᴴ (B_blk u false))]
    have hs := B_norm_sq_split u
    rw [hMinj _ e1, hMHinj _ e0, norm_zero] at hs
    have : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
    exact norm_eq_zero.mp this
  have hinv : mact (pathA M 0)⁻¹ (betaVec bh) = v := by
    rw [← hAv, ← B_mact_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA0), B_mact_one]
  have hnv : ‖v‖ = ‖w‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), B_norm_sq_split, hv0, hv1]; simp
  simp only [pathSol, normalize]
  rw [hinv, hnv]
  ext ⟨b, i⟩; cases b <;> simp [v]

theorem B_herm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : (pathA M t)ᴴ = pathA M t := by
  ext ⟨b, i⟩ ⟨c, j⟩
  cases b <;> cases c <;> simp [pathA, Matrix.conjTranspose_apply] <;> split_ifs <;>
    simp_all [Complex.conj_ofReal]

/-! ## Schedule arithmetic -/

theorem B_pt (hi lo : ℝ) (m k : ℕ) (hm : 0 < m) (hk : k + 1 ≤ m) (hlo : 0 ≤ lo) (hlh : lo ≤ hi) :
    lo ≤ hi - ((k + 1 : ℕ) : ℝ) * (hi - lo) / m ∧ hi - ((k + 1 : ℕ) : ℝ) * (hi - lo) / m ≤ hi ∧
      |hi - ((k + 1 : ℕ) : ℝ) * (hi - lo) / m - (hi - (k : ℝ) * (hi - lo) / m)| = (hi - lo) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_⟩
  · have : ((k + 1 : ℕ) : ℝ) * (hi - lo) / m ≤ hi - lo := by
      rw [div_le_iff₀ hm']; nlinarith
    linarith
  · have : 0 ≤ ((k + 1 : ℕ) : ℝ) * (hi - lo) / m :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hlh)) hm'.le
    linarith
  · rw [show hi - ((k + 1 : ℕ) : ℝ) * (hi - lo) / m - (hi - (k : ℝ) * (hi - lo) / m) =
        -((hi - lo) / m) by push_cast; ring, abs_neg,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hlh) hm'.le)]

theorem B_lo_hi (L j : ℕ) : 0 ≤ schedLo L j ∧ schedLo L j ≤ schedHi j ∧ schedHi j ≤ 1 := by
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  have hhi : schedHi j ≤ 1 := by
    unfold schedHi; rw [div_le_one h4]; exact one_le_pow₀ (by norm_num)
  unfold schedLo
  split_ifs
  · refine ⟨by positivity, ?_, hhi⟩
    unfold schedHi
    exact one_div_le_one_div_of_le h4 (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
  · exact ⟨le_rfl, by unfold schedHi; positivity, hhi⟩

theorem B_schedM_pos (L j : ℕ) : 0 < schedM L j := by unfold schedM; positivity

/-- All schedule times lie in `[0,1]`. -/
theorem schedule_mem (kap : ℝ) (R : ℕ) (p : ℝ × ℕ) (hp : p ∈ schedule kap R) :
    0 ≤ p.1 ∧ p.1 ≤ 1 := by
  simp only [schedule, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_replicate] at hp
  rcases hp with ⟨j, -, i, hi, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨h0, h1, h2⟩ := B_lo_hi (schedL kap) j
    obtain ⟨p1, p2, -⟩ := B_pt (schedHi j) (schedLo (schedL kap) j) (schedM (schedL kap) j) i
      (B_schedM_pos _ j) (by omega) h0 h1
    exact ⟨h0.trans p1, p2.trans h2⟩
  · simp

theorem B_four_pow (kap : ℝ) (hk : 1 ≤ kap) :
    kap ≤ 4 ^ (schedL kap) ∧ (4 : ℝ) ^ (schedL kap) ≤ 8 * kap := by
  have hc := Nat.le_pow_clog (by norm_num : 1 < 4) ⌈kap⌉₊
  have hL : schedL kap = Nat.clog 4 ⌈kap⌉₊ := rfl
  refine ⟨(Nat.le_ceil kap).trans ?_, ?_⟩
  · rw [hL]; exact_mod_cast hc
  · by_cases h1 : ⌈kap⌉₊ ≤ 1
    · rw [hL, Nat.clog_of_right_le_one h1]; norm_num; linarith
    · push Not at h1
      have hp := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h1
      have hpos : Nat.clog 4 ⌈kap⌉₊ ≠ 0 := by
        intro h0; have h2 := hc; rw [h0, pow_zero] at h2; omega
      have hp' : ((4 : ℝ) ^ (Nat.clog 4 ⌈kap⌉₊).pred) < (⌈kap⌉₊ : ℝ) := by exact_mod_cast hp
      have hce := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ kap)
      rw [hL, ← Nat.succ_pred_eq_of_ne_zero hpos, pow_succ]
      linarith

theorem B_geo_cost (f : ℕ → ℕ → ℝ) (L J : ℕ) (hJ : J ≤ L + 1) :
    (((List.range J).flatMap fun j => (List.range (schedM L j)).map fun i => (f j i, 2 * j + 3)).map
      fun p => (2 : ℝ) ^ p.2).sum = 8192 * 2 ^ L * (2 ^ J - 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    have : ((fun p : ℝ × ℕ => (2 : ℝ) ^ p.2) ∘ fun i => (f J i, 2 * J + 3)) =
        fun _ => (2 : ℝ) ^ (2 * J + 3) := rfl
    rw [this, List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
    obtain ⟨d, rfl⟩ : ∃ d, L = J + d := ⟨L - J, by omega⟩
    unfold schedM
    rw [show J + d - J = d by omega]
    push_cast; ring

/-- Total cost of the schedule. -/
theorem schedule_cost (kap : ℝ) (hk : 1 ≤ kap) (R : ℕ) :
    (((schedule kap R).map fun p => 2 ^ p.2).sum : ℝ) ≤ 131072 * kap * (R + 1) := by
  unfold schedule
  rw [List.map_append, List.sum_append, B_geo_cost _ _ _ le_rfl, List.map_replicate,
    List.sum_replicate, nsmul_eq_mul]
  have h4 := (B_four_pow kap hk).2
  set L := schedL kap
  have hQ : (4 : ℝ) ^ L = 2 ^ L * 2 ^ L := by rw [← mul_pow]; norm_num
  have hQ0 : (0 : ℝ) ≤ 2 ^ L := by positivity
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have e1 : (2 : ℝ) ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  have e2 : (2 : ℝ) ^ (2 * L + 3) = 8 * 4 ^ L := by
    rw [pow_add, pow_mul]; norm_num; ring
  rw [e1, e2]
  rw [hQ] at h4 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h4 hR, mul_nonneg hR (mul_nonneg hQ0 hQ0)]

/-! ## Tracking -/

theorem B_Kj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (kap : ℝ) (hk : 1 ≤ kap)
    (hMinv : ∀ w, ‖w‖ ≤ kap * ‖mact M w‖) (hMinvH : ∀ w, ‖w‖ ≤ kap * ‖mact Mᴴ w‖)
    (L j : ℕ) (hj : j ≤ L) (hL : kap ≤ 4 ^ L) (t : ℝ) (ht : schedLo L j ≤ t) (ht0 : 0 ≤ t)
    (u : EuclideanSpace ℂ (Bool × Fin n)) : ‖u‖ ≤ 4 ^ (j + 1) * ‖mact (pathA M t) u‖ := by
  by_cases hjL : j < L
  · have hlo : schedLo L j = 1 / 4 ^ (j + 1) := if_pos hjL
    rw [hlo] at ht
    refine B_lower_t M t _ ht0 (by positivity) ?_ u
    calc (1 : ℝ) = 4 ^ (j + 1) * (1 / 4 ^ (j + 1)) := by field_simp
      _ ≤ 4 ^ (j + 1) * t := mul_le_mul_of_nonneg_left ht (by positivity)
  · have hjL' : j = L := by omega
    subst hjL'
    calc ‖u‖ ≤ 2 * kap * ‖mact (pathA M t) u‖ := B_lower_kap M kap hk hMinv hMinvH t u
      _ ≤ 4 ^ (j + 1) * ‖mact (pathA M t) u‖ :=
          mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (norm_nonneg _)

theorem B_Kr (j : ℕ) : (4 : ℝ) ^ (j + 1) / 2 ^ (2 * j + 3) ≤ 2⁻¹ := by
  rw [show (2 : ℝ) ^ (2 * j + 3) = 4 ^ (j + 1) * 2 by
    rw [show 2 * j + 3 = 2 * (j + 1) + 1 by ring, pow_succ, pow_mul]; norm_num,
    div_mul_eq_div_div, div_self (by positivity)]
  norm_num

theorem B_pot_self {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) :
    potential x x = 1 := by
  unfold potential
  rw [inner_self_eq_norm_sq_to_K, hx]; simp

theorem B_pyth {ι : Type*} [Fintype ι] (x w : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1)
    (hw : inner ℂ x w = 0) (a : ℂ) : ‖a • x + w‖ ^ 2 = ‖a‖ ^ 2 + ‖w‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • x) w
    (by rw [inner_smul_left, hw, mul_zero])
  rw [norm_smul, hx, mul_one] at h
  simp only [sq]; linarith

section main
variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin n) (Fin n) ℂ) (kap : ℝ) (hk : 1 ≤ kap)
    (hM1 : ∀ w, ‖mact M w‖ ≤ ‖w‖)
    (hMinv : ∀ w, ‖w‖ ≤ kap * ‖mact M w‖)
    (hMinvH : ∀ w, ‖w‖ ≤ kap * ‖mact Mᴴ w‖)
    (bh : EuclideanSpace ℂ (Fin n)) (hb : ‖bh‖ = 1)
    (E : Matrix κ (Bool × Fin n) ℂ) (hE : Eᴴ * E = 1)
    (U : ℝ → Matrix κ κ ℂ) (hU : ∀ t, 0 ≤ t → t ≤ 1 → U t ∈ Matrix.unitaryGroup κ ℂ)
    (hUE : ∀ t, 0 ≤ t → t ≤ 1 → Eᴴ * U t * E = pathA M t)

include hk hMinv hMinvH hb in
theorem B_solt (t : ℝ) :
    ‖pathSol M bh t‖ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ mact (pathA M t) (pathSol M bh t) = c • betaVec bh :=
  B_sol M bh t (B_isUnit_of_lower _ _ (B_lower_kap M kap hk hMinv hMinvH t))
    (by rw [B_norm_beta, hb])

include hk hMinv hMinvH hb hE hU hUE in
theorem B_filt (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r : ℕ) (K : ℝ)
    (hK : ∀ u, ‖u‖ ≤ K * ‖mact (pathA M t) u‖) (hKr : K / 2 ^ r ≤ 2⁻¹) :
    mact (filterOp E (U t) (betaVec bh) r) (pathSol M bh t) = pathSol M bh t ∧
    ∀ w, inner ℂ (pathSol M bh t) w = 0 →
      inner ℂ (pathSol M bh t) (mact (filterOp E (U t) (betaVec bh) r) w) = 0 ∧
      ‖mact (filterOp E (U t) (betaVec bh) r) w‖ ≤ 2⁻¹ * ‖w‖ := by
  have hβ : ‖betaVec bh‖ = 1 := by rw [B_norm_beta, hb]
  obtain ⟨hy1, ct, -, hyt⟩ := B_solt M kap hk hMinv hMinvH bh hb t
  have hUt := hU t ht0 ht1
  have hA : Eᴴ * U t * E = pathA M t := hUE t ht0 ht1
  have hyt' : mact (Eᴴ * U t * E) (pathSol M bh t) = ct • betaVec bh := by rw [hA]; exact hyt
  have hK' : ∀ z, ‖z‖ ≤ K * ‖mact (Eᴴ * U t * E)ᴴ z‖ := by rw [hA, B_herm]; exact hK
  have hy0 : pathSol M bh t ≠ 0 := by
    intro h; rw [h, norm_zero] at hy1; norm_num at hy1
  refine ⟨filter_fix E hE (U t) hUt _ hβ _ ct hyt' r, fun w hw =>
    ⟨filter_perp E hE (U t) hUt _ hβ _ ct hyt' r w hw, ?_⟩⟩
  exact (filter_contract E hE (U t) hUt _ hβ _ hy0 ct hyt' K hK' r w hw).trans
    (mul_le_mul_of_nonneg_right hKr (norm_nonneg _))

include hk hM1 hMinv hMinvH hb hE hU hUE in
theorem B_step (τ t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r : ℕ) (K d : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ u, ‖u‖ ≤ K * ‖mact (pathA M t) u‖) (hKr : K / 2 ^ r ≤ 2⁻¹) (hd : 2 * K * |t - τ| ≤ d)
    (v : EuclideanSpace ℂ (Bool × Fin n)) (hv : ‖v‖ ≤ 1) :
    ‖mact (filterOp E (U t) (betaVec bh) r) v‖ ≤ 1 ∧
    potential (pathSol M bh τ) v - 3 * d ^ 2 ≤
      potential (pathSol M bh t) (mact (filterOp E (U t) (betaVec bh) r) v) := by
  obtain ⟨hx1, cs, -, hxs⟩ := B_solt M kap hk hMinv hMinvH bh hb τ
  obtain ⟨hy1, ct, hct, hyt⟩ := B_solt M kap hk hMinv hMinvH bh hb t
  obtain ⟨hFy, hFp⟩ := B_filt M kap hk hMinv hMinvH bh hb E hE U hU hUE t ht0 ht1 r K hK hKr
  obtain ⟨hpot, hnorm⟩ := track_step (pathSol M bh τ) (pathSol M bh t) v hx1 hy1 hv
    (B_lin (filterOp E (U t) (betaVec bh) r)) hFy hFp
  have hmove : ‖pathSol M bh τ - inner ℂ (pathSol M bh t) (pathSol M bh τ) • pathSol M bh t‖ ≤ d := by
    refine (B_move _ _ _ hy1 cs ct hct (pathA M τ) (pathA M t) hxs hyt K hK).trans ?_
    have h2 := B_diff M hM1 t τ (pathSol M bh τ)
    rw [hx1, mul_one] at h2
    calc K * ‖mact (pathA M t) (pathSol M bh τ) - mact (pathA M τ) (pathSol M bh τ)‖
        ≤ K * (2 * |t - τ|) := mul_le_mul_of_nonneg_left h2 hK0
      _ = 2 * K * |t - τ| := by ring
      _ ≤ d := hd
  refine ⟨hnorm.trans hv, ?_⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hmove 2
  rw [B_lin_apply] at hpot
  linarith

include hk hM1 hMinv hMinvH hb hE hU hUE in
theorem B_interval (L j : ℕ) (hj : j ≤ L) (hL : kap ≤ 4 ^ L) (P : ℝ)
    (v : EuclideanSpace ℂ (Bool × Fin n)) (hv : ‖v‖ ≤ 1)
    (hP : P ≤ potential (pathSol M bh (schedHi j)) v) (k : ℕ) (hkm : k ≤ schedM L j) :
    ‖((List.range k).map fun i => (schedHi j - ((i + 1 : ℕ) : ℝ) * (schedHi j - schedLo L j) /
        (schedM L j : ℝ), 2 * j + 3)).foldl
        (fun v p => mact (filterOp E (U p.1) (betaVec bh) p.2) v) v‖ ≤ 1 ∧
    P - 3 * k * (8 / (schedM L j : ℝ)) ^ 2 ≤
      potential (pathSol M bh (schedHi j - (k : ℝ) * (schedHi j - schedLo L j) / (schedM L j : ℝ)))
        (((List.range k).map fun i => (schedHi j - ((i + 1 : ℕ) : ℝ) * (schedHi j - schedLo L j) /
          (schedM L j : ℝ), 2 * j + 3)).foldl
          (fun v p => mact (filterOp E (U p.1) (betaVec bh) p.2) v) v) := by
  induction k with
  | zero => simpa using ⟨hv, hP⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    obtain ⟨hlo, hlh, hh1⟩ := B_lo_hi L j
    have hm := B_schedM_pos L j
    have hm' : (0 : ℝ) < schedM L j := by exact_mod_cast hm
    obtain ⟨p1, p2, p3⟩ := B_pt (schedHi j) (schedLo L j) (schedM L j) k hm hkm hlo hlh
    have hd : 2 * 4 ^ (j + 1) * |schedHi j - ((k + 1 : ℕ) : ℝ) * (schedHi j - schedLo L j) /
        (schedM L j : ℝ) - (schedHi j - (k : ℝ) * (schedHi j - schedLo L j) / (schedM L j : ℝ))|
        ≤ 8 / (schedM L j : ℝ) := by
      rw [p3]
      have h1 : (schedHi j - schedLo L j) / (schedM L j : ℝ) ≤ (1 / 4 ^ j) / (schedM L j : ℝ) :=
        div_le_div_of_nonneg_right (by unfold schedHi at *; linarith) hm'.le
      calc 2 * 4 ^ (j + 1) * ((schedHi j - schedLo L j) / (schedM L j : ℝ))
          ≤ 2 * 4 ^ (j + 1) * ((1 / 4 ^ j) / (schedM L j : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 8 / (schedM L j : ℝ) := by rw [pow_succ]; field_simp; ring
    obtain ⟨s1, s2⟩ := B_step M kap hk hM1 hMinv hMinvH bh hb E hE U hU hUE _ _
      (hlo.trans p1) (p2.trans hh1) (2 * j + 3) (4 ^ (j + 1)) (8 / (schedM L j : ℝ))
      (by positivity) (B_Kj M kap hk hMinv hMinvH L j hj hL _ p1 (hlo.trans p1)) (B_Kr j) hd _ ih1
    refine ⟨s1, ?_⟩
    have e : P - 3 * ((k + 1 : ℕ) : ℝ) * (8 / (schedM L j : ℝ)) ^ 2 =
        P - 3 * (k : ℝ) * (8 / (schedM L j : ℝ)) ^ 2 - 3 * (8 / (schedM L j : ℝ)) ^ 2 := by
      push_cast; ring
    rw [e]
    linarith

include hk hM1 hMinv hMinvH hb hE hU hUE in
theorem B_geo (L : ℕ) (hL : kap ≤ 4 ^ L) (J : ℕ) (hJ : J ≤ L) :
    ‖((List.range J).flatMap fun j => (List.range (schedM L j)).map fun i =>
        (schedHi j - ((i + 1 : ℕ) : ℝ) * (schedHi j - schedLo L j) / (schedM L j : ℝ), 2 * j + 3)).foldl
        (fun v p => mact (filterOp E (U p.1) (betaVec bh) p.2) v) (betaVec bh)‖ ≤ 1 ∧
    1 - 3 / 16 * ((2 : ℝ) ^ J - 1) / 2 ^ L ≤ potential (pathSol M bh (schedHi J))
      (((List.range J).flatMap fun j => (List.range (schedM L j)).map fun i =>
        (schedHi j - ((i + 1 : ℕ) : ℝ) * (schedHi j - schedLo L j) / (schedM L j : ℝ), 2 * j + 3)).foldl
        (fun v p => mact (filterOp E (U p.1) (betaVec bh) p.2) v) (betaVec bh)) := by
  induction J with
  | zero =>
    have h1 : schedHi 0 = 1 := by simp [schedHi]
    simp only [List.range_zero, List.flatMap_nil, List.foldl_nil, h1, B_sol_one M bh hb,
      B_norm_beta, hb, le_refl, true_and]
    rw [B_pot_self _ (by rw [B_norm_beta, hb])]; simp
  | succ J ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.foldl_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hm' : (0 : ℝ) < schedM L J := by exact_mod_cast B_schedM_pos L J
    obtain ⟨i1, i2⟩ := B_interval M kap hk hM1 hMinv hMinvH bh hb E hE U hU hUE L J (by omega) hL _ _
      ih1 ih2 (schedM L J) le_rfl
    have hend : schedHi J - (schedM L J : ℝ) * (schedHi J - schedLo L J) / (schedM L J : ℝ) =
        schedHi (J + 1) := by
      rw [mul_div_cancel_left₀ _ hm'.ne', sub_sub_cancel]
      simp [schedLo, schedHi, show J < L by omega]
    rw [hend] at i2
    refine ⟨i1, le_trans (le_of_eq ?_) i2⟩
    obtain ⟨d, rfl⟩ : ∃ d, L = J + 1 + d := ⟨L - (J + 1), by omega⟩
    unfold schedM
    rw [show J + 1 + d - J = d + 1 by omega]
    push_cast
    field_simp
    ring

include hk hM1 hMinv hMinvH hb hE hU hUE in
theorem B_geo_full (L : ℕ) (hL : kap ≤ 4 ^ L) :
    ‖((List.range (L + 1)).flatMap fun j => (List.range (schedM L j)).map fun i =>
        (schedHi j - ((i + 1 : ℕ) : ℝ) * (schedHi j - schedLo L j) / (schedM L j : ℝ), 2 * j + 3)).foldl
        (fun v p => mact (filterOp E (U p.1) (betaVec bh) p.2) v) (betaVec bh)‖ ≤ 1 ∧
    5 / 8 ≤ potential (pathSol M bh 0)
      (((List.range (L + 1)).flatMap fun j => (List.range (schedM L j)).map fun i =>
        (schedHi j - ((i + 1 : ℕ) : ℝ) * (schedHi j - schedLo L j) / (schedM L j : ℝ), 2 * j + 3)).foldl
        (fun v p => mact (filterOp E (U p.1) (betaVec bh) p.2) v) (betaVec bh)) := by
  obtain ⟨g1, g2⟩ := B_geo M kap hk hM1 hMinv hMinvH bh hb E hE U hU hUE L hL L le_rfl
  rw [List.range_succ, List.flatMap_append, List.foldl_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hm' : (0 : ℝ) < schedM L L := by exact_mod_cast B_schedM_pos L L
  obtain ⟨i1, i2⟩ := B_interval M kap hk hM1 hMinv hMinvH bh hb E hE U hU hUE L L le_rfl hL _ _
    g1 g2 (schedM L L) le_rfl
  have hend : schedHi L - (schedM L L : ℝ) * (schedHi L - schedLo L L) / (schedM L L : ℝ) = 0 := by
    rw [mul_div_cancel_left₀ _ hm'.ne', sub_sub_cancel]
    simp [schedLo]
  rw [hend] at i2
  refine ⟨i1, le_trans ?_ i2⟩
  have hQ : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have h3 : 3 / 16 * ((2 : ℝ) ^ L - 1) / 2 ^ L ≤ 3 / 16 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h4 : 3 * ((schedM L L : ℕ) : ℝ) * (8 / (schedM L L : ℝ)) ^ 2 = 3 / 16 := by
    unfold schedM; simp; norm_num
  rw [h4]; linarith

include hk hMinv hMinvH hb hE hU hUE in
theorem B_end (L : ℕ) (hL : kap ≤ 4 ^ L) (a : ℂ) (v : EuclideanSpace ℂ (Bool × Fin n))
    (hw : inner ℂ (pathSol M bh 0) (v - a • pathSol M bh 0) = 0) (k : ℕ) :
    inner ℂ (pathSol M bh 0) ((List.replicate k ((0 : ℝ), 2 * L + 3)).foldl
        (fun v p => mact (filterOp E (U p.1) (betaVec bh) p.2) v) v - a • pathSol M bh 0) = 0 ∧
    ‖(List.replicate k ((0 : ℝ), 2 * L + 3)).foldl
        (fun v p => mact (filterOp E (U p.1) (betaVec bh) p.2) v) v - a • pathSol M bh 0‖ ≤
      ‖v - a • pathSol M bh 0‖ / 2 ^ k := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [List.replicate_succ', List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨hF0, hFp⟩ := B_filt M kap hk hMinv hMinvH bh hb E hE U hU hUE 0 le_rfl zero_le_one
      (2 * L + 3) (4 ^ (L + 1))
      (B_Kj M kap hk hMinv hMinvH L L le_rfl hL 0 (by simp [schedLo]) le_rfl) (B_Kr L)
    set w := (List.replicate k ((0 : ℝ), 2 * L + 3)).foldl
        (fun v p => mact (filterOp E (U p.1) (betaVec bh) p.2) v) v
    have heq : mact (filterOp E (U 0) (betaVec bh) (2 * L + 3)) w - a • pathSol M bh 0 =
        mact (filterOp E (U 0) (betaVec bh) (2 * L + 3)) (w - a • pathSol M bh 0) := by
      rw [B_mact_sub, B_mact_smul, hF0]
    rw [heq]
    obtain ⟨f1, f2⟩ := hFp _ ih1
    refine ⟨f1, f2.trans ?_⟩
    rw [pow_succ]
    calc 2⁻¹ * ‖w - a • pathSol M bh 0‖ ≤ 2⁻¹ * (‖v - a • pathSol M bh 0‖ / 2 ^ k) :=
          mul_le_mul_of_nonneg_left ih2 (by norm_num)
      _ = ‖v - a • pathSol M bh 0‖ / (2 ^ k * 2) := by ring

end main

/-- Main logical theorem: after the schedule, the iterate has overlap `≥ 5/8` with `x₀` and
an orthogonal error `≤ 2^{-R}`. -/
theorem logical_main {n : ℕ} (hn : 0 < n) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin n) (Fin n) ℂ) (kap : ℝ) (hk : 1 ≤ kap)
    (hM1 : ∀ w, ‖mact M w‖ ≤ ‖w‖)
    (hMinv : ∀ w, ‖w‖ ≤ kap * ‖mact M w‖)
    (hMinvH : ∀ w, ‖w‖ ≤ kap * ‖mact Mᴴ w‖)
    (bh : EuclideanSpace ℂ (Fin n)) (hb : ‖bh‖ = 1)
    (E : Matrix κ (Bool × Fin n) ℂ) (hE : Eᴴ * E = 1)
    (U : ℝ → Matrix κ κ ℂ) (hU : ∀ t, 0 ≤ t → t ≤ 1 → U t ∈ Matrix.unitaryGroup κ ℂ)
    (hUE : ∀ t, 0 ≤ t → t ≤ 1 → Eᴴ * U t * E = pathA M t) (R : ℕ) :
    ‖runFilters E U (betaVec bh) (schedule kap R) (betaVec bh)‖ ≤ 1 ∧
    5 / 8 ≤ ‖inner ℂ (pathSol M bh 0) (runFilters E U (betaVec bh) (schedule kap R) (betaVec bh))‖ ^ 2 ∧
    ‖runFilters E U (betaVec bh) (schedule kap R) (betaVec bh) -
        inner ℂ (pathSol M bh 0) (runFilters E U (betaVec bh) (schedule kap R) (betaVec bh)) •
          pathSol M bh 0‖ ≤ 1 / 2 ^ R := by
  obtain ⟨hL, -⟩ := B_four_pow kap hk
  obtain ⟨g1, g2⟩ := B_geo_full M kap hk hM1 hMinv hMinvH bh hb E hE U hU hUE (schedL kap) hL
  obtain ⟨hx1, -⟩ := B_solt M kap hk hMinv hMinvH bh hb 0
  simp only [runFilters, schedule, List.foldl_append]
  set v0 := ((List.range (schedL kap + 1)).flatMap fun j =>
      (List.range (schedM (schedL kap) j)).map fun i =>
        (schedHi j - ((i + 1 : ℕ) : ℝ) * (schedHi j - schedLo (schedL kap) j) /
          (schedM (schedL kap) j : ℝ), 2 * j + 3)).foldl
      (fun v p => mact (filterOp E (U p.1) (betaVec bh) p.2) v) (betaVec bh) with hv0
  set x0 := pathSol M bh 0 with hx0
  set a := inner ℂ x0 v0 with ha
  have hw0 : inner ℂ x0 (v0 - a • x0) = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx1]; simp [ha]
  have hpy0 := B_pyth x0 (v0 - a • x0) hx1 hw0 a
  rw [add_sub_cancel] at hpy0
  have hpot : potential x0 v0 = ‖a‖ ^ 2 - 2 * ‖v0 - a • x0‖ ^ 2 := rfl
  obtain ⟨e1, e2⟩ := B_end M kap hk hMinv hMinvH bh hb E hE U hU hUE (schedL kap) hL a v0 hw0 R
  set vR := (List.replicate R ((0 : ℝ), 2 * schedL kap + 3)).foldl
      (fun v p => mact (filterOp E (U p.1) (betaVec bh) p.2) v) v0 with hvR
  have hinner : inner ℂ x0 vR = a := by
    have h : vR = a • x0 + (vR - a • x0) := by abel
    rw [h, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx1, e1]; simp
  have hpyR := B_pyth x0 (vR - a • x0) hx1 e1 a
  rw [add_sub_cancel] at hpyR
  have hw0sq : ‖v0 - a • x0‖ ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (norm_nonneg _) g1 2
    nlinarith [sq_nonneg ‖a‖]
  have hw0le : ‖v0 - a • x0‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one]; simpa using hw0sq
  have hwR : ‖vR - a • x0‖ ≤ ‖v0 - a • x0‖ :=
    e2.trans (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num)))
  rw [hinner]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, hpyR]
    have := pow_le_pow_left₀ (norm_nonneg _) hwR 2
    have := pow_le_pow_left₀ (norm_nonneg _) g1 2
    nlinarith
  · nlinarith [sq_nonneg ‖v0 - a • x0‖]
  · exact e2.trans (div_le_div_of_nonneg_right hw0le (by positivity))

end QLST6

end

-- ===== FinalMath =====

/-! # Final arithmetic (pure Mathlib) — proofs (agent C) -/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace QLST6

/-- Restricting to the `true` block does not increase the norm. -/
theorem C_norm_true_le {n : ℕ} (w : EuclideanSpace ℂ (Bool × Fin n)) :
    ‖(WithLp.toLp 2 fun s => w (true, s) : EuclideanSpace ℂ (Fin n))‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have : 0 ≤ ∑ y : Fin n, ‖w (false, y)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Output overlap: postselecting `h = true` on the final logical vector. -/
theorem final_math {n : ℕ} (sol : EuclideanSpace ℂ (Fin n)) (hsol : ‖sol‖ = 1)
    (v : EuclideanSpace ℂ (Bool × Fin n)) (R : ℕ) (eps : ℝ) (heps : 0 < eps)
    (hR : 2 / eps ≤ 2 ^ R)
    (h1 : 5 / 8 ≤ ‖inner ℂ (WithLp.toLp 2 fun p : Bool × Fin n => if p.1 then sol p.2 else 0 :
        EuclideanSpace ℂ (Bool × Fin n)) v‖ ^ 2)
    (h2 : ‖v - inner ℂ (WithLp.toLp 2 fun p : Bool × Fin n => if p.1 then sol p.2 else 0 :
        EuclideanSpace ℂ (Bool × Fin n)) v •
        (WithLp.toLp 2 fun p : Bool × Fin n => if p.1 then sol p.2 else 0 :
        EuclideanSpace ℂ (Bool × Fin n))‖ ≤ 1 / 2 ^ R) :
    1 / 2 ≤ ‖(WithLp.toLp 2 fun s => v (true, s) : EuclideanSpace ℂ (Fin n))‖ ^ 2 ∧
      Real.sqrt (1 - ‖inner ℂ sol (normalize (WithLp.toLp 2 fun s => v (true, s) :
        EuclideanSpace ℂ (Fin n)))‖ ^ 2) ≤ eps := by
  set x0 : EuclideanSpace ℂ (Bool × Fin n) :=
    WithLp.toLp 2 fun p : Bool × Fin n => if p.1 then sol p.2 else 0 with hx0
  set Y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun s => v (true, s) with hY
  set c : ℂ := inner ℂ x0 v with hc
  -- ⟨x0, v⟩ = ⟨sol, Y⟩
  have hcY : inner ℂ sol Y = c := by
    rw [hc, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [hx0, hY]
  set eh : EuclideanSpace ℂ (Fin n) := Y - c • sol with heh
  have hehle : ‖eh‖ ≤ ‖v - c • x0‖ := by
    have : eh = (WithLp.toLp 2 fun s => (v - c • x0) (true, s) : EuclideanSpace ℂ (Fin n)) := by
      ext s
      simp [heh, hY, hx0]
    rw [this]
    exact C_norm_true_le _
  have hRpos : (0 : ℝ) < 2 ^ R := by positivity
  have hRe : 1 / (2 : ℝ) ^ R ≤ eps / 2 := by
    rw [div_le_iff₀ hRpos]
    rw [div_le_iff₀ heps] at hR
    linarith
  have heh_eps : ‖eh‖ ≤ eps / 2 := hehle.trans (h2.trans hRe)
  have hsolsq : inner ℂ sol sol = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hsol]; simp
  have horth : inner ℂ (c • sol) eh = 0 := by
    rw [heh, inner_smul_left, inner_sub_right, hcY, inner_smul_right, hsolsq]
    ring
  have hYdec : Y = c • sol + eh := by rw [heh]; abel
  have hcs : ‖c • sol‖ = ‖c‖ := by rw [norm_smul, hsol, mul_one]
  have hpy : ‖Y‖ ^ 2 = ‖c‖ ^ 2 + ‖eh‖ ^ 2 := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hYdec, sq, sq, sq, this, hcs]
  have hc1 : 5 / 8 ≤ ‖c‖ ^ 2 := h1
  have hYsq : 5 / 8 ≤ ‖Y‖ ^ 2 := by rw [hpy]; nlinarith [sq_nonneg ‖eh‖]
  refine ⟨by linarith, ?_⟩
  have hYpos : 0 < ‖Y‖ ^ 2 := by linarith
  have hYne : ‖Y‖ ≠ 0 := by intro h; rw [h] at hYpos; simp at hYpos
  have hin : ‖inner ℂ sol (normalize Y)‖ ^ 2 = ‖c‖ ^ 2 / ‖Y‖ ^ 2 := by
    rw [normalize, inner_smul_right, hcY, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_norm, mul_pow, inv_pow]
    field_simp
  rw [hin]
  have hkey : 1 - ‖c‖ ^ 2 / ‖Y‖ ^ 2 ≤ eps ^ 2 := by
    have e1 : 1 - ‖c‖ ^ 2 / ‖Y‖ ^ 2 = ‖eh‖ ^ 2 / ‖Y‖ ^ 2 := by
      field_simp; linarith
    rw [e1, div_le_iff₀ hYpos]
    have : ‖eh‖ ^ 2 ≤ (eps / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) heh_eps 2
    nlinarith [sq_nonneg eps]
  calc Real.sqrt (1 - ‖c‖ ^ 2 / ‖Y‖ ^ 2) ≤ Real.sqrt (eps ^ 2) := Real.sqrt_le_sqrt hkey
    _ = eps := Real.sqrt_sq heps.le

/-- Choice of the number of endpoint filters. -/
theorem R_spec (eps : ℝ) (h0 : 0 < eps) (h1 : eps < 1) :
    2 / eps ≤ 2 ^ (⌈Real.logb 2 (2 / eps)⌉₊) := by
  have hx : 0 < 2 / eps := by positivity
  calc 2 / eps = (2 : ℝ) ^ (Real.logb 2 (2 / eps)) := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
    _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (2 / eps)⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = 2 ^ (⌈Real.logb 2 (2 / eps)⌉₊) := Real.rpow_natCast _ _

/-- Final cost arithmetic. -/
theorem cost_arith (kap eps : ℝ) (hk : 1 ≤ kap) (h0 : 0 < eps) (h1 : eps < 1) :
    1 + 6 * (131072 * kap * ((⌈Real.logb 2 (2 / eps)⌉₊ : ℕ) + 1 : ℝ)) ≤
      4000000 * kap * Real.log (2 / eps) := by
  have hx2 : 2 ≤ 2 / eps := by rw [le_div_iff₀ h0]; linarith
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2p : 0 < Real.log 2 := by linarith
  have hL : Real.log 2 ≤ Real.log (2 / eps) := Real.log_le_log (by norm_num) hx2
  set L := Real.log (2 / eps) with hLdef
  set q := Real.logb 2 (2 / eps) with hq
  have hqL : q = L / Real.log 2 := rfl
  have hq1 : 1 ≤ q := by rw [hqL, le_div_iff₀ hl2p]; linarith
  have hN : ((⌈q⌉₊ : ℕ) : ℝ) ≤ q + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hLq : L = q * Real.log 2 := by rw [hqL]; field_simp
  rw [hLq]
  have hk0 : 0 ≤ kap := by linarith
  have h3 : 1 + 6 * (131072 * kap * (((⌈q⌉₊ : ℕ) : ℝ) + 1)) ≤ 2359297 * kap * q := by
    have : kap * (((⌈q⌉₊ : ℕ) : ℝ) + 1) ≤ kap * (q + 2) := by
      apply mul_le_mul_of_nonneg_left _ hk0; linarith
    nlinarith
  have hkq : 0 ≤ kap * q := by positivity
  nlinarith

end QLST6

end

-- ===== Sem =====

/-! # Semantics of straight-line postselected query programs -/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace QLST6

open QAlgorithms QAlgorithms.RetainedOracle

section Sem

variable {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]

/-- A two-outcome measurement with Kraus operators `Pi` (outcome 0) and `1 - Pi` (outcome 1). -/
def projInstr (Pi : Matrix I I ℂ) (hPi : Piᴴ * Pi + (1 - Pi)ᴴ * (1 - Pi) = 1) :
    CopyMeasurements.QuantumInstrument I (Fin 2) where
  multiplicity := fun _ => 1
  kraus := fun o _ => if o = 0 then Pi else 1 - Pi
  complete := by
    simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
    simpa using hPi

/-- A block: a list of steps followed by a postselecting measurement. -/
structure Block (J : Fin r → Type) [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    (ctl : Fin r → Bool) (I : Type) [Fintype I] [DecidableEq I] where
  steps : List (FiniteOracleStep J ctl I)
  Pi : Matrix I I ℂ
  hPi : Piᴴ * Pi + (1 - Pi)ᴴ * (1 - Pi) = 1

/-- Run steps, then measure; continue on outcome 0, halt with failure on outcome 1. -/
def blockProg : List (Block J ctl I) → QueryProgram J ctl I
  | [] => .halt true
  | b :: bs => b.steps.foldr (fun s p => .apply s p)
      (.instrument 2 (projInstr b.Pi b.hPi) (fun o => if o = 0 then blockProg bs else .halt false))

/-- Weight of one step. -/
def stepW (weight : Fin r → ℕ) : FiniteOracleStep J ctl I → ℕ
  | .known _ => 0
  | .query k _ _ _ => weight k
  | .controlledQuery k _ _ _ _ => weight k

/-- Total weight of all blocks. -/
def totalW (weight : Fin r → ℕ) (bs : List (Block J ctl I)) : ℕ :=
  (bs.map fun b => (b.steps.map (stepW weight)).sum).sum

/-- Total Kraus operator of the success path. -/
def blocksKraus (O : (k : Fin r) → Matrix (J k) (J k) ℂ) : List (Block J ctl I) → Matrix I I ℂ
  | [] => 1
  | b :: bs => blocksKraus O bs * (b.Pi * FiniteOracleCircuit.unitary b.steps O)

/-- The flagged sum of leaf matrices (what `retainedOutput` sums before reshaping). -/
def flagSum (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (P : QueryProgram J ctl I)
    (rho : Matrix I I ℂ) (b : Bool) : Matrix I I ℂ :=
  ((queryProgramLaw O (fun _ => 0) P rho).map
    (fun (leaf : QueryLeaf I) => if leaf.1.1 = b then leaf.1.2 else 0)).sum

theorem law_foldr_apply (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (steps : List (FiniteOracleStep J ctl I)) (P : QueryProgram J ctl I) (rho : Matrix I I ℂ) :
    queryProgramLaw O weight (steps.foldr (fun s p => .apply s p) P) rho =
      (queryProgramLaw O weight P (conjSuperop (FiniteOracleCircuit.unitary steps O) rho)).map
        (fun leaf => (leaf.1, leaf.2 + (steps.map (stepW weight)).sum)) := by
  induction steps generalizing rho with
  | nil =>
    simp [FiniteOracleCircuit.unitary, conjSuperop]
  | cons s ss ih =>
    simp only [List.foldr_cons, queryProgramLaw, ih, List.map_map]
    have hU : FiniteOracleCircuit.unitary (s :: ss) O =
        FiniteOracleCircuit.unitary ss O * s.mat O := by
      simp [FiniteOracleCircuit.unitary]
    have hc : conjSuperop (FiniteOracleCircuit.unitary ss O) (conjSuperop (s.mat O) rho) =
        conjSuperop (FiniteOracleCircuit.unitary (s :: ss) O) rho := by
      rw [hU]; simp [conjSuperop, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hc]
    apply List.map_congr_left
    intro leaf _
    cases s <;> simp [stepW] <;> omega

theorem flagSum_map (l : List (QueryLeaf I)) (f : ℕ → ℕ) (b : Bool) :
    ((l.map fun leaf => (leaf.1, f leaf.2)).map
      (fun (leaf : QueryLeaf I) => if leaf.1.1 = b then leaf.1.2 else 0)).sum =
    (l.map (fun (leaf : QueryLeaf I) => if leaf.1.1 = b then leaf.1.2 else 0)).sum := by
  rw [List.map_map]; rfl

theorem branch_eq (Pi : Matrix I I ℂ) (hPi) (o : Fin 2) (rho : Matrix I I ℂ) :
    CopyMeasurements.instrumentBranch (projInstr Pi hPi) o rho =
      (if o = 0 then Pi else 1 - Pi) * rho * (if o = 0 then Pi else 1 - Pi)ᴴ := by
  show ∑ j : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  rfl

/-- One block of the flagged sum. -/
theorem flagSum_cons (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (b : Block J ctl I)
    (bs : List (Block J ctl I)) (rho : Matrix I I ℂ) (fl : Bool) :
    flagSum O (blockProg (b :: bs)) rho fl =
      flagSum O (blockProg bs) (b.Pi * conjSuperop (FiniteOracleCircuit.unitary b.steps O) rho * b.Piᴴ) fl +
      (if fl = false then (1 - b.Pi) * conjSuperop (FiniteOracleCircuit.unitary b.steps O) rho *
        (1 - b.Pi)ᴴ else 0) := by
  unfold flagSum
  rw [blockProg, law_foldr_apply]
  simp only [List.map_map, Function.comp_def]
  simp only [queryProgramLaw, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.map_append, List.sum_append, List.sum_cons,
    List.sum_nil, branch_eq]
  simp only [Fin.isValue, Fin.cons_zero, Fin.succ_zero_eq_one, ite_true, one_ne_zero, ite_false,
    List.append_nil, add_zero]
  cases fl <;> simp [queryProgramLaw]

/-- The success flagged sum is `K ρ K†`. -/
theorem flagSum_true (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (bs : List (Block J ctl I))
    (rho : Matrix I I ℂ) :
    flagSum O (blockProg bs) rho true = blocksKraus O bs * rho * (blocksKraus O bs)ᴴ := by
  induction bs generalizing rho with
  | nil => simp [flagSum, blockProg, queryProgramLaw, blocksKraus]
  | cons b bs ih =>
    rw [flagSum_cons, ih]
    simp [blocksKraus, conjSuperop, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Total trace is preserved when all steps are unitary. -/
theorem flagSum_trace (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (bs : List (Block J ctl I))
    (hU : ∀ b ∈ bs, (FiniteOracleCircuit.unitary b.steps O)ᴴ * FiniteOracleCircuit.unitary b.steps O = 1)
    (rho : Matrix I I ℂ) :
    (flagSum O (blockProg bs) rho true + flagSum O (blockProg bs) rho false).trace = rho.trace := by
  induction bs generalizing rho with
  | nil => simp [flagSum, blockProg, queryProgramLaw]
  | cons b bs ih =>
    have ih' := ih (fun b' hb' => hU b' (List.mem_cons_of_mem _ hb'))
    rw [flagSum_cons, flagSum_cons]
    simp only [Bool.true_eq_false, ite_false, add_zero, ite_true]
    have key : ∀ X Y Z : Matrix I I ℂ, X + (Y + Z) = (X + Y) + Z := by intros; abel
    rw [key, Matrix.trace_add, ih']
    set V := FiniteOracleCircuit.unitary b.steps O
    have hV := hU b List.mem_cons_self
    simp only [conjSuperop]
    rw [← Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle (1 - b.Pi),
      ← Matrix.trace_add, ← Matrix.add_mul, b.hPi, Matrix.one_mul,
      Matrix.trace_mul_cycle, hV, Matrix.one_mul]

/-- Leaves are positive semidefinite. -/
theorem flagSum_psd (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (bs : List (Block J ctl I))
    (rho : Matrix I I ℂ) (hrho : rho.PosSemidef) (fl : Bool) :
    (flagSum O (blockProg bs) rho fl).PosSemidef := by
  induction bs generalizing rho with
  | nil =>
    cases fl <;> simp [flagSum, blockProg, queryProgramLaw, hrho, Matrix.PosSemidef.zero]
  | cons b bs ih =>
    rw [flagSum_cons]
    have hc : (conjSuperop (FiniteOracleCircuit.unitary b.steps O) rho).PosSemidef := by
      simpa [conjSuperop] using hrho.mul_mul_conjTranspose_same _
    refine Matrix.PosSemidef.add (ih _ (hc.mul_mul_conjTranspose_same b.Pi)) ?_
    split_ifs
    · exact hc.mul_mul_conjTranspose_same (1 - b.Pi)
    · exact Matrix.PosSemidef.zero

/-- Every leaf's query count is bounded by the total weight. -/
theorem leaf_count_le (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (bs : List (Block J ctl I)) (rho : Matrix I I ℂ) :
    ∀ leaf ∈ queryProgramLaw O weight (blockProg bs) rho, leaf.2 ≤ totalW weight bs := by
  induction bs generalizing rho with
  | nil => simp [blockProg, queryProgramLaw]
  | cons b bs ih =>
    intro leaf hleaf
    simp only [blockProg, law_foldr_apply, List.mem_map] at hleaf
    obtain ⟨l, hl, rfl⟩ := hleaf
    simp only [queryProgramLaw, List.mem_flatMap] at hl
    obtain ⟨o, -, hl⟩ := hl
    have : l.2 ≤ totalW weight bs := by
      by_cases ho : o = 0
      · simp only [ho, ite_true] at hl
        exact ih _ l hl
      · simp only [ho, ite_false, queryProgramLaw, List.mem_singleton] at hl
        simp [hl]
    simp only [totalW, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem worstCase_le (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (bs : List (Block J ctl I)) (rho : Matrix I I ℂ) :
    worstCaseQueries (blockProg bs) O weight rho ≤ totalW weight bs := by
  unfold worstCaseQueries
  have h := leaf_count_le O weight bs rho
  generalize queryProgramLaw O weight (blockProg bs) rho = l at h
  have : ∀ (l : List (QueryLeaf I)) (m : ℕ), m ≤ totalW weight bs →
      (∀ leaf ∈ l, leaf.2 ≤ totalW weight bs) →
      l.foldl (fun maximum leaf => max maximum leaf.2) m ≤ totalW weight bs := by
    intro l
    induction l with
    | nil => intro m hm _; simpa using hm
    | cons a l ih =>
      intro m hm hl
      simp only [List.foldl_cons]
      exact ih _ (max_le hm (hl a List.mem_cons_self))
        (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  exact this _ 0 (Nat.zero_le _) (fun x hx => h x (List.mem_of_mem_filter hx))

end Sem

end QLST6

end

-- ===== Circ1 =====

/-! # Concrete block encoding of the path `A_t` -/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QLST6

open QAlgorithms

/-- `(h, ℓ)`: half qubit and LCU qubit. -/
abbrev Bh := Bool × Bool

/-- `((ancilla, system), aux)`. -/
abbrev Yr (a n cc : ℕ) := (Qubits a × Fin n) × Qubits cc

/-- Walk register. -/
abbrev Xw (a n cc : ℕ) := Bh × Yr a n cc

variable {a n cc : ℕ}

def zq (m : ℕ) : Qubits m := fun _ => false

def eSmall : Matrix Bh Bool ℂ := Matrix.of fun p h => if p = (h, false) then 1 else 0

def EY (a n cc : ℕ) : Matrix (Yr a n cc) (Fin n) ℂ :=
  Matrix.of fun y s => if y = ((zq a, s), zq cc) then 1 else 0

/-- The isometry `L = Bool × Fin n → Xw`. -/
def Emb (a n cc : ℕ) : Matrix (Xw a n cc) (Bool × Fin n) ℂ := eSmall ⊗ₖ EY a n cc

def Rl (t : ℝ) : Matrix Bool Bool ℂ := Matrix.of fun i j =>
  if i then (if j then -((Real.sqrt t : ℝ) : ℂ) else ((Real.sqrt (1 - t) : ℝ) : ℂ))
  else (if j then ((Real.sqrt (1 - t) : ℝ) : ℂ) else ((Real.sqrt t : ℝ) : ℂ))

def Kstart (t : ℝ) : Matrix Bh Bh ℂ := (1 : Matrix Bool Bool ℂ) ⊗ₖ Rl t

/-- If `ℓ = 1`, flip `h`. -/
def Kmid : Matrix Bh Bh ℂ := Matrix.of fun p q =>
  if p.2 = q.2 then (if p.2 then (if p.1 = !q.1 then 1 else 0) else (if p.1 = q.1 then 1 else 0))
  else 0

/-- If `ℓ = 0`, apply `Z` to `h`. -/
def Zc : Matrix Bh Bh ℂ := Matrix.diagonal fun p => if p.2 then 1 else (if p.1 then -1 else 1)

def Kend (t : ℝ) : Matrix Bh Bh ℂ := Kstart t * Zc

def Ph (b : Bool) : Matrix Bh Bh ℂ := Matrix.diagonal fun p => if p.1 = b then 1 else 0

def Ohat (cc : ℕ) (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) (adj : Bool) :
    Matrix (Yr a n cc) (Yr a n cc) ℂ :=
  (if adj then star O else O) ⊗ₖ (1 : Matrix (Qubits cc) (Qubits cc) ℂ)

/-- Oracle controlled on `h`. -/
def CQ (cc : ℕ) (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) (adj : Bool) :
    Matrix (Xw a n cc) (Xw a n cc) ℂ :=
  Ph false ⊗ₖ (1 : Matrix (Yr a n cc) (Yr a n cc) ℂ) + Ph true ⊗ₖ Ohat cc O adj

/-- The block encoding `U_t` of `A_t`. -/
def Ut (cc : ℕ) (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) (t : ℝ) :
    Matrix (Xw a n cc) (Xw a n cc) ℂ :=
  (Kend t ⊗ₖ (1 : Matrix (Yr a n cc) (Yr a n cc) ℂ)) * CQ cc O true *
    (Kmid ⊗ₖ (1 : Matrix (Yr a n cc) (Yr a n cc) ℂ)) * CQ cc O false *
    (Kstart t ⊗ₖ (1 : Matrix (Yr a n cc) (Yr a n cc) ℂ))

/-! ### Expansion -/

theorem Ut_expand (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) (t : ℝ) :
    Ut cc O t =
      (Kend t * Ph false * Kmid * Ph false * Kstart t) ⊗ₖ (1 : Matrix (Yr a n cc) (Yr a n cc) ℂ) +
      (Kend t * Ph false * Kmid * Ph true * Kstart t) ⊗ₖ Ohat cc O false +
      (Kend t * Ph true * Kmid * Ph false * Kstart t) ⊗ₖ Ohat cc O true +
      (Kend t * Ph true * Kmid * Ph true * Kstart t) ⊗ₖ (Ohat cc O true * Ohat cc O false) := by
  simp only [Ut, CQ, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]
  abel

theorem pathA_kron {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    pathA M t =
      (Matrix.of fun i j : Bool => if i = j then (if i then -(t : ℂ) else (t : ℂ)) else 0) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℂ) +
      (Matrix.of fun i j : Bool => if i = false ∧ j = true then ((1 - t : ℝ) : ℂ) else 0) ⊗ₖ M +
      (Matrix.of fun i j : Bool => if i = true ∧ j = false then ((1 - t : ℝ) : ℂ) else 0) ⊗ₖ Mᴴ := by
  ext ⟨i, s⟩ ⟨j, s'⟩
  cases i <;> cases j <;> simp [pathA, Matrix.one_apply, Matrix.conjTranspose_apply]

section small

theorem Kstart_mul (t : ℝ) (Y : Matrix Bh Bh ℂ) (p q : Bh) :
    (Kstart t * Y) p q = Rl t p.2 false * Y (p.1, false) q + Rl t p.2 true * Y (p.1, true) q := by
  obtain ⟨h, l⟩ := p
  simp only [Kstart, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  cases h <;> simp <;> ring

theorem Kmid_mul (Y : Matrix Bh Bh ℂ) (p q : Bh) :
    (Kmid * Y) p q = Y (if p.2 then !p.1 else p.1, p.2) q := by
  obtain ⟨h, l⟩ := p
  simp only [Kmid, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.of_apply]
  cases h <;> cases l <;> simp

theorem Zc_mul (Y : Matrix Bh Bh ℂ) (p q : Bh) :
    (Zc * Y) p q = (if p.2 then 1 else (if p.1 then -1 else 1)) * Y p q := by
  simp [Zc, Matrix.diagonal_mul]

theorem Ph_mul (b : Bool) (Y : Matrix Bh Bh ℂ) (p q : Bh) :
    (Ph b * Y) p q = (if p.1 = b then 1 else 0) * Y p q := by
  simp [Ph, Matrix.diagonal_mul]

theorem Kstart_apply (t : ℝ) (p q : Bh) :
    Kstart t p q = if p.1 = q.1 then Rl t p.2 q.2 else 0 := by
  simp [Kstart, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem eSmall_sand (S : Matrix Bh Bh ℂ) (i j : Bool) :
    (eSmallᴴ * S * eSmall) i j = S (i, false) (j, false) := by
  simp only [Matrix.mul_apply, eSmall, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_bool]
  cases i <;> cases j <;> simp

variable (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
include ht0 ht1

omit ht1 in
private theorem sq_t : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0]

omit ht0 in
private theorem sq_1t : ((Real.sqrt (1 - t) : ℝ) : ℂ) * ((Real.sqrt (1 - t) : ℝ) : ℂ) =
    ((1 - t : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]

theorem small00_11 :
    eSmallᴴ * (Kend t * Ph false * Kmid * Ph false * Kstart t) * eSmall +
      eSmallᴴ * (Kend t * Ph true * Kmid * Ph true * Kstart t) * eSmall =
    Matrix.of fun i j : Bool => if i = j then (if i then -(t : ℂ) else (t : ℂ)) else 0 := by
  have h1 := sq_t t ht0
  ext i j
  rw [Matrix.add_apply, eSmall_sand, eSmall_sand]
  simp only [Kend, Matrix.mul_assoc, Kstart_mul, Zc_mul, Ph_mul, Kmid_mul, Kstart_apply]
  cases i <;> cases j <;> simp [Rl, h1]

theorem small01 :
    eSmallᴴ * (Kend t * Ph false * Kmid * Ph true * Kstart t) * eSmall =
    Matrix.of fun i j : Bool => if i = false ∧ j = true then ((1 - t : ℝ) : ℂ) else 0 := by
  have h1 := sq_1t t ht1
  ext i j
  rw [eSmall_sand]
  simp only [Kend, Matrix.mul_assoc, Kstart_mul, Zc_mul, Ph_mul, Kmid_mul, Kstart_apply]
  cases i <;> cases j <;> simp [Rl, h1]

theorem small10 :
    eSmallᴴ * (Kend t * Ph true * Kmid * Ph false * Kstart t) * eSmall =
    Matrix.of fun i j : Bool => if i = true ∧ j = false then ((1 - t : ℝ) : ℂ) else 0 := by
  have h1 := sq_1t t ht1
  ext i j
  rw [eSmall_sand]
  simp only [Kend, Matrix.mul_assoc, Kstart_mul, Zc_mul, Ph_mul, Kmid_mul, Kstart_apply]
  cases i <;> cases j <;> simp [Rl, h1]

end small

/-! ### The system part -/

theorem EY_one : (EY a n cc)ᴴ * EY a n cc = 1 := by
  ext s s'
  simp only [Matrix.mul_apply, EY, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((zq a, s), zq cc)]
  · by_cases h : s = s' <;> simp [h]
  · intro y _ hy; simp [hy]
  · simp

theorem EY_sand (X : Matrix (Yr a n cc) (Yr a n cc) ℂ) (s s' : Fin n) :
    ((EY a n cc)ᴴ * X * EY a n cc) s s' = X ((zq a, s), zq cc) ((zq a, s'), zq cc) := by
  simp only [Matrix.mul_apply, EY, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ((zq a, s'), zq cc)]
  · rw [Finset.sum_eq_single ((zq a, s), zq cc)]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  · intro y _ hy; simp [hy]
  · simp

theorem EY_O (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ s s', O (zq a, s) (zq a, s') = M s s') :
    (EY a n cc)ᴴ * Ohat cc O false * EY a n cc = M := by
  ext s s'
  rw [EY_sand]; simp [Ohat, Matrix.kroneckerMap_apply, hM]

theorem EY_Ostar (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ s s', O (zq a, s) (zq a, s') = M s s') :
    (EY a n cc)ᴴ * Ohat cc O true * EY a n cc = Mᴴ := by
  ext s s'
  rw [EY_sand]; simp [Ohat, Matrix.kroneckerMap_apply, hM, Matrix.conjTranspose_apply,
    Matrix.star_apply]

theorem Ohat_unit (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ)
    (hO : O ∈ Matrix.unitaryGroup _ ℂ) :
    Ohat cc O true * Ohat cc O false = 1 := by
  simp only [Ohat, ite_true, Bool.false_eq_true, ite_false, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  rw [Matrix.mem_unitaryGroup_iff'.mp hO, Matrix.one_kronecker_one]

/-- `E† U_t E = A_t`. -/
theorem Emb_Ut_Emb (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ)
    (hO : O ∈ Matrix.unitaryGroup _ ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ s s', O (zq a, s) (zq a, s') = M s s') (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Emb a n cc)ᴴ * Ut cc O t * Emb a n cc = pathA M t := by
  rw [Ut_expand, Ohat_unit O hO, pathA_kron, ← small00_11 t ht0 ht1, ← small01 t ht0 ht1,
    ← small10 t ht0 ht1, ← EY_Ostar (cc := cc) O M hM, ← EY_O (cc := cc) O M hM]
  simp only [Emb, Matrix.conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, EY_one, Matrix.add_kronecker]
  abel

end QLST6

end

-- ===== Circ2 =====

/-! # Unitarity, control and Hadamard tests on the reduced register `Bool × Xw` -/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QLST6

open QAlgorithms

variable {a n cc : ℕ}

/-! ### Unitarity of the gates -/

theorem Rl_herm (t : ℝ) : (Rl t)ᴴ = Rl t := by
  ext i j; cases i <;> cases j <;> simp [Rl, Matrix.conjTranspose_apply]

theorem Rl_mul_self (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Rl t * Rl t = 1 := by
  have h1 : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0]
  have h2 : ((Real.sqrt (1 - t) : ℝ) : ℂ) * ((Real.sqrt (1 - t) : ℝ) : ℂ) = ((1 - t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  ext i j
  cases i <;> cases j <;> simp [Rl, Matrix.mul_apply, h1, h2, mul_comm] <;> ring

theorem Kstart_herm (t : ℝ) : (Kstart t)ᴴ = Kstart t := by
  simp [Kstart, Matrix.conjTranspose_kronecker, Rl_herm]

theorem Kstart_mul_self (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Kstart t * Kstart t = 1 := by
  simp [Kstart, ← Matrix.mul_kronecker_mul, Rl_mul_self t ht0 ht1, Matrix.one_kronecker_one]

theorem Kmid_unit : Kmidᴴ * Kmid = 1 := by
  ext ⟨h, l⟩ ⟨h', l'⟩
  simp only [Kmid, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, Matrix.one_apply]
  cases h <;> cases l <;> cases h' <;> cases l' <;> simp

theorem Zc_herm : Zcᴴ = Zc := by
  ext ⟨h, l⟩ ⟨h', l'⟩
  simp only [Zc, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  cases h <;> cases l <;> cases h' <;> cases l' <;> simp

theorem Zc_mul_self : Zc * Zc = 1 := by
  ext ⟨h, l⟩ ⟨h', l'⟩
  simp only [Zc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  cases h <;> cases l <;> cases h' <;> cases l' <;> simp

theorem Kend_unit (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (Kend t)ᴴ * Kend t = 1 := by
  simp only [Kend, Matrix.conjTranspose_mul, Zc_herm, Kstart_herm]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Kstart t), Kstart_mul_self t ht0 ht1, Matrix.one_mul,
    Zc_mul_self]

theorem Ph_herm (b : Bool) : (Ph b)ᴴ = Ph b := by
  ext p q; simp only [Ph, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : p = q
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

theorem Ph_mul_Ph (b b' : Bool) : Ph b * Ph b' = if b = b' then Ph b else 0 := by
  ext p q; simp only [Ph, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp_all

theorem Ph_add : Ph false + Ph true = 1 := by
  ext p q; simp only [Ph, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : p = q <;> cases p.1 <;> simp [h]

theorem Ohat_herm (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) (adj : Bool) :
    (Ohat cc O adj)ᴴ = Ohat cc O (!adj) := by
  cases adj <;> simp [Ohat, Matrix.conjTranspose_kronecker, Matrix.star_eq_conjTranspose]

theorem Ohat_unit' (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ)
    (hO : O ∈ Matrix.unitaryGroup _ ℂ) (adj : Bool) :
    Ohat cc O (!adj) * Ohat cc O adj = 1 := by
  have h1 := Matrix.mem_unitaryGroup_iff.mp hO
  have h2 := Matrix.mem_unitaryGroup_iff'.mp hO
  cases adj <;> simp [Ohat, ← Matrix.mul_kronecker_mul, h1, h2, Matrix.one_kronecker_one]

theorem CQ_herm (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) (adj : Bool) :
    (CQ cc O adj)ᴴ = CQ cc O (!adj) := by
  simp [CQ, Matrix.conjTranspose_kronecker, Ph_herm, Ohat_herm]

theorem CQ_unit (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ)
    (hO : O ∈ Matrix.unitaryGroup _ ℂ) (adj : Bool) :
    (CQ cc O adj)ᴴ * CQ cc O adj = 1 := by
  rw [CQ_herm]
  simp only [CQ, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Ph_mul_Ph,
    Matrix.mul_one, Matrix.one_mul, Ohat_unit' O hO]
  simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.zero_kronecker, add_zero, zero_add,
    Bool.true_eq_false]
  rw [← Matrix.add_kronecker, Ph_add, Matrix.one_kronecker_one]

theorem kron1_unit {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (hA : Aᴴ * A = 1) :
    (A ⊗ₖ (1 : Matrix β β ℂ))ᴴ * (A ⊗ₖ (1 : Matrix β β ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, Matrix.conjTranspose_one,
    Matrix.mul_one, Matrix.one_kronecker_one]

theorem Ut_unit (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ)
    (hO : O ∈ Matrix.unitaryGroup _ ℂ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Ut cc O t)ᴴ * Ut cc O t = 1 := by
  have hs : (Kstart t)ᴴ * Kstart t = 1 := by rw [Kstart_herm, Kstart_mul_self t ht0 ht1]
  have e1 := kron1_unit (β := Yr a n cc) _ (Kend_unit t ht0 ht1)
  have e2 := kron1_unit (β := Yr a n cc) _ Kmid_unit
  have e3 := kron1_unit (β := Yr a n cc) _ hs
  have c1 := CQ_unit (cc := cc) O hO true
  have c2 := CQ_unit (cc := cc) O hO false
  simp only [Ut, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((Kend t ⊗ₖ 1)ᴴ), e1, Matrix.one_mul,
    ← Matrix.mul_assoc ((CQ cc O true)ᴴ), c1, Matrix.one_mul,
    ← Matrix.mul_assoc ((Kmid ⊗ₖ 1)ᴴ), e2, Matrix.one_mul,
    ← Matrix.mul_assoc ((CQ cc O false)ᴴ), c2, Matrix.one_mul, e3]

theorem Ut_mem (O : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ)
    (hO : O ∈ Matrix.unitaryGroup _ ℂ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Ut cc O t ∈ Matrix.unitaryGroup _ ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (by rw [Matrix.star_eq_conjTranspose]; exact Ut_unit O hO t ht0 ht1)

/-! ### Control on the Hadamard-test qubit -/

/-- `1 ⊗ G` on `Bool × κ`. -/
def liftk {κ : Type*} [DecidableEq κ] (G : Matrix κ κ ℂ) : Matrix (Bool × κ) (Bool × κ) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ G

section ctrl
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem controlled_mul (A B : Matrix κ κ ℂ) :
    controlled A * controlled B = controlled (A * B) := by
  ext ⟨k, x⟩ ⟨k', y⟩
  cases k <;> cases k' <;>
    simp [controlled, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem liftk_ctrl_liftk (A B C : Matrix κ κ ℂ) (hAC : A * C = 1) :
    liftk A * controlled B * liftk C = controlled (A * B * C) := by
  ext ⟨k, x⟩ ⟨k', y⟩
  have h := congrFun (congrFun hAC x) y
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  cases k <;> cases k' <;>
    simp [liftk, controlled, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.kroneckerMap_apply, Matrix.one_apply, h]

theorem controlled_pow (A : Matrix κ κ ℂ) (m : ℕ) : (controlled A) ^ m = controlled (A ^ m) := by
  induction m with
  | zero =>
    ext ⟨k, x⟩ ⟨k', y⟩
    cases k <;> cases k' <;> simp [controlled, Matrix.one_apply]
  | succ m ih => rw [pow_succ, ih, controlled_mul, pow_succ]

theorem controlled_herm (A : Matrix κ κ ℂ) : (controlled A)ᴴ = controlled Aᴴ := by
  ext ⟨k, x⟩ ⟨k', y⟩
  by_cases h : x = y
  · subst h; cases k <;> cases k' <;> simp [controlled, Matrix.conjTranspose_apply, Matrix.one_apply]
  · have h' : y ≠ x := Ne.symm h
    cases k <;> cases k' <;> simp [controlled, Matrix.conjTranspose_apply, Matrix.one_apply, h, h']

/-- `|0⟩ ⊗ φ`. -/
def k0 (φ : κ → ℂ) : Bool × κ → ℂ := fun p => if p.1 then 0 else φ p.2

/-- `|1⟩ ⊗ φ`. -/
def k1 (φ : κ → ℂ) : Bool × κ → ℂ := fun p => if p.1 then φ p.2 else 0

def Hk (κ : Type*) [DecidableEq κ] : Matrix (Bool × κ) (Bool × κ) ℂ := hadamard ⊗ₖ (1 : Matrix κ κ ℂ)

def Pk0 (κ : Type*) [DecidableEq κ] : Matrix (Bool × κ) (Bool × κ) ℂ :=
  Matrix.diagonal fun p => if p.1 then 0 else 1

theorem Hk_mulVec (ψ : Bool × κ → ℂ) (p : Bool × κ) :
    (Hk κ *ᵥ ψ) p = hadamard p.1 false * ψ (false, p.2) + hadamard p.1 true * ψ (true, p.2) := by
  obtain ⟨k, x⟩ := p
  simp only [Hk, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp [Finset.sum_ite_eq, mul_comm, add_comm]

theorem controlled_mulVec (V : Matrix κ κ ℂ) (ψ : Bool × κ → ℂ) (p : Bool × κ) :
    (controlled V *ᵥ ψ) p = if p.1 then (V *ᵥ fun y => ψ (true, y)) p.2 else ψ (false, p.2) := by
  obtain ⟨k, x⟩ := p
  cases k <;> simp [controlled, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.one_apply]

theorem had_test (V : Matrix κ κ ℂ) (φ : κ → ℂ) :
    (Pk0 κ * Hk κ * controlled V * Hk κ) *ᵥ k0 φ = k0 ((2 : ℂ)⁻¹ • (φ + V *ᵥ φ)) := by
  have hs : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hff : hadamard false false = ((Real.sqrt 2 : ℂ))⁻¹ := by simp [QAlgorithms.hadamard]
  have hft : hadamard false true = ((Real.sqrt 2 : ℂ))⁻¹ := by simp [QAlgorithms.hadamard]
  have htf : hadamard true false = ((Real.sqrt 2 : ℂ))⁻¹ := by simp [QAlgorithms.hadamard]
  have s1 : Hk κ *ᵥ k0 φ = fun p => hadamard p.1 false * φ p.2 := by
    funext ⟨k, x⟩; rw [Hk_mulVec]; simp [k0]
  have s2 : controlled V *ᵥ (fun p : Bool × κ => hadamard p.1 false * φ p.2) =
      fun p => if p.1 then hadamard true false * (V *ᵥ φ) p.2 else hadamard false false * φ p.2 := by
    funext ⟨k, x⟩
    rw [controlled_mulVec]
    cases k
    · simp
    · simp only [ite_true]
      show (V *ᵥ (hadamard true false • φ)) x = _
      rw [Matrix.mulVec_smul]; rfl
  funext ⟨k, x⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, s1, s2]
  cases k
  · simp only [Pk0, Matrix.mulVec_diagonal, Bool.false_eq_true, ite_false, one_mul]
    rw [Hk_mulVec]
    simp only [Bool.false_eq_true, ite_false, ite_true, k0, hff, hft, htf, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    linear_combination (φ x + (V *ᵥ φ) x) * hs
  · simp [Pk0, Matrix.mulVec_diagonal, k0]

end ctrl

/-! ### Reflections and the controlled walk on `Bool × Xw` -/

/-- `controlled (1 - 2|w⟩⟨w|) = 1 - 2 |1,w⟩⟨1,w|`. -/
theorem controlled_refl {κ : Type*} [Fintype κ] [DecidableEq κ] (w : EuclideanSpace ℂ κ) :
    controlled ((1 : Matrix κ κ ℂ) - (2 : ℂ) • outer w) =
      1 - (2 : ℂ) • outer (WithLp.toLp 2 (k1 (WithLp.ofLp w)) : EuclideanSpace ℂ (Bool × κ)) := by
  ext ⟨k, x⟩ ⟨k', y⟩
  cases k <;> cases k' <;> simp [controlled, outer, k1, Matrix.one_apply]

theorem walk_decomp {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (E : Matrix κ ι ℂ) (U : Matrix κ κ ℂ) (hU : Uᴴ * U = 1) (β : EuclideanSpace ℂ ι) :
    controlled ((2 : ℂ) • (E * Eᴴ) - 1) * liftk Uᴴ *
        (controlled ((1 : Matrix κ κ ℂ) - (2 : ℂ) • (E * Eᴴ)) *
          controlled ((1 : Matrix κ κ ℂ) - (2 : ℂ) • outer (mact E β))) * liftk U =
      controlled (walkOp E U β) := by
  rw [controlled_mul]
  rw [show ∀ X Y Z W : Matrix (Bool × κ) (Bool × κ) ℂ, X * Y * Z * W = X * (Y * Z * W) from
    fun X Y Z W => by simp only [Matrix.mul_assoc]]
  rw [liftk_ctrl_liftk _ _ _ hU, controlled_mul]
  simp only [walkOp, Matrix.mul_assoc]

end QLST6

end

-- ===== Circ3 =====

/-! # Physical registers, layouts and step matrices -/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QLST6

open QAlgorithms QAlgorithms.OptimalQLSPPaper

/-! ### The transfer involution `T` on `Fin n × Qubits cc` -/

section Transfer

variable {n : ℕ} (hn : 0 < n)

abbrev ccn (n : ℕ) : ℕ := Nat.clog 2 n

theorem n_le_pow (n : ℕ) : n ≤ 2 ^ ccn n := Nat.le_pow_clog (by norm_num) n

def encS (s : Fin n) : Qubits (ccn n) :=
  (bitsEquivFin (ccn n)).symm ⟨s, lt_of_lt_of_le s.2 (n_le_pow n)⟩

theorem bitsToNat_encS (s : Fin n) : bitsToNat (encS s) = s := by
  rw [← bitsEquivFin_apply, encS, Equiv.apply_symm_apply]

theorem encS_eq_zq_iff (s : Fin n) (h0 : (s : ℕ) = 0) : encS s = zq (ccn n) := by
  apply (bitsEquivFin (ccn n)).injective
  ext
  rw [bitsEquivFin_apply, bitsEquivFin_apply, bitsToNat_encS, h0]
  simp [bitsToNat, zq]

theorem bitsToNat_zq (m : ℕ) : bitsToNat (zq m) = 0 := by simp [bitsToNat, zq]

theorem eq_zq_of_bitsToNat (m : ℕ) (r : Qubits m) (h : bitsToNat r = 0) : r = zq m := by
  apply (bitsEquivFin m).injective
  ext; rw [bitsEquivFin_apply, bitsEquivFin_apply, h, bitsToNat_zq]

/-- The transfer map. -/
def Tf (p : Fin n × Qubits (ccn n)) : Fin n × Qubits (ccn n) :=
  if p.2 = zq (ccn n) then (⟨0, hn⟩, encS p.1)
  else if h : p.1 = ⟨0, hn⟩ ∧ bitsToNat p.2 < n then (⟨bitsToNat p.2, h.2⟩, zq (ccn n))
  else p

theorem Tf_zq (s : Fin n) : Tf hn (s, zq (ccn n)) = (⟨0, hn⟩, encS s) := by simp [Tf]

theorem Tf_back (r : Qubits (ccn n)) (hr : r ≠ zq (ccn n)) (hlt : bitsToNat r < n) :
    Tf hn (⟨0, hn⟩, r) = (⟨bitsToNat r, hlt⟩, zq (ccn n)) := by
  unfold Tf; rw [if_neg hr, dif_pos ⟨rfl, hlt⟩]

theorem Tf_id (s : Fin n) (r : Qubits (ccn n)) (hr : r ≠ zq (ccn n))
    (h : ¬ (s = ⟨0, hn⟩ ∧ bitsToNat r < n)) : Tf hn (s, r) = (s, r) := by
  unfold Tf; rw [if_neg hr, dif_neg h]

theorem encS_ne (s : Fin n) (hs : (s : ℕ) ≠ 0) : encS s ≠ zq (ccn n) := by
  intro h; apply hs; have := congrArg bitsToNat h; rwa [bitsToNat_encS, bitsToNat_zq] at this

theorem encS_bits (r : Qubits (ccn n)) (hlt : bitsToNat r < n) :
    encS (⟨bitsToNat r, hlt⟩ : Fin n) = r := by
  apply (bitsEquivFin (ccn n)).injective
  ext; rw [encS, Equiv.apply_symm_apply, bitsEquivFin_apply]

theorem Tf_invol : Function.Involutive (Tf hn) := by
  intro ⟨s, r⟩
  by_cases hr : r = zq (ccn n)
  · subst hr
    rw [Tf_zq]
    by_cases hs : (s : ℕ) = 0
    · have e : s = ⟨0, hn⟩ := Fin.ext hs
      subst e
      rw [encS_eq_zq_iff (⟨0, hn⟩ : Fin n) rfl, Tf_zq, encS_eq_zq_iff (⟨0, hn⟩ : Fin n) rfl]
    · have hlt : bitsToNat (encS s) < n := by rw [bitsToNat_encS]; exact s.2
      rw [Tf_back hn _ (encS_ne s hs) hlt]
      congr 1; exact Fin.ext (bitsToNat_encS s)
  · by_cases h : s = ⟨0, hn⟩ ∧ bitsToNat r < n
    · obtain ⟨rfl, hlt⟩ := h
      rw [Tf_back hn r hr hlt, Tf_zq, encS_bits r hlt]
    · rw [Tf_id hn s r hr h, Tf_id hn s r hr h]

def Tperm : Equiv.Perm (Fin n × Qubits (ccn n)) := Function.Involutive.toPerm _ (Tf_invol hn)

theorem Tperm_apply (p) : Tperm hn p = Tf hn p := rfl
theorem Tperm_invol (p) : Tperm hn (Tperm hn p) = p := Tf_invol hn p

/-- The key padding identity: in `T`-coordinates, `pad(b) ⊗ |0⟩` is `b` on the system with `aux = 0`. -/
theorem pad_T (v : EuclideanSpace ℂ (Fin n)) (p : Fin n × Qubits (ccn n)) :
    padState (ccn n) v (Tf hn p).2 * (if (Tf hn p).1 = ⟨0, hn⟩ then 1 else 0) =
      if p.2 = zq (ccn n) then v p.1 else 0 := by
  obtain ⟨s, r⟩ := p
  by_cases hr : r = zq (ccn n)
  · subst hr
    simp [Tf, padState, bitsToNat_encS]
  · by_cases h : s = ⟨0, hn⟩ ∧ bitsToNat r < n
    · have : bitsToNat r ≠ 0 := fun h0 => hr (eq_zq_of_bitsToNat _ r h0)
      simp only [Tf, if_neg hr, dif_pos h]
      simp [Fin.ext_iff, this, hr]
    · simp only [Tf, if_neg hr, dif_neg h, hr, ite_false]
      by_cases hs : s = ⟨0, hn⟩
      · have hge : ¬ bitsToNat r < n := fun hl => h ⟨hs, hl⟩
        simp [padState, hge]
      · simp [hs]

end Transfer

/-! ### Physical register and layouts -/

abbrev Xr (a n cc : ℕ) := Bool × Xw a n cc
abbrev Xp (a n w : ℕ) := Xr a n (ccn n) × Qubits w

instance instDecXw (a n cc : ℕ) : DecidableEq (Xw a n cc) := instDecidableEqProd
instance instDecXr (a n cc : ℕ) : DecidableEq (Xr a n cc) := instDecidableEqProd
instance instDecXp (a n w : ℕ) : DecidableEq (Xp a n w) := instDecidableEqProd

abbrev Z1 (n w : ℕ) := (Bool × Bool × Qubits (ccn n)) × Qubits w
abbrev Z2 (a n : ℕ) := Bool × Bh × Qubits a × Fin n
abbrev Z3 (a n w : ℕ) := Bool × Bh × Qubits a × Qubits (ccn n) × Qubits w

variable {a n w : ℕ}

def eCQ (a n w : ℕ) : Xp a n w ≃ Bool × ((Qubits a × Fin n) × Z1 n w) where
  toFun x := (x.1.2.1.1, (x.1.2.2.1, ((x.1.1, x.1.2.1.2, x.1.2.2.2), x.2)))
  invFun y := ((y.2.2.1.1, ((y.1, y.2.2.1.2.1), (y.2.1, y.2.2.1.2.2))), y.2.2.2)
  left_inv x := rfl
  right_inv y := rfl

def eO1 (hn : 0 < n) : Xp a n w ≃ Qubits (ccn n + w) × Z2 a n where
  toFun x :=
    ((qubitsAppendEquiv (ccn n) w).symm ((Tperm hn (x.1.2.2.1.2, x.1.2.2.2)).2, x.2),
      (x.1.1, x.1.2.1, x.1.2.2.1.1, (Tperm hn (x.1.2.2.1.2, x.1.2.2.2)).1))
  invFun y :=
    ((y.2.1, (y.2.2.1, ((y.2.2.2.1,
        (Tperm hn (y.2.2.2.2, (qubitsAppendEquiv (ccn n) w y.1).1)).1),
        (Tperm hn (y.2.2.2.2, (qubitsAppendEquiv (ccn n) w y.1).1)).2))),
      (qubitsAppendEquiv (ccn n) w y.1).2)
  left_inv x := by
    obtain ⟨⟨k, ⟨hl, ⟨⟨A, S⟩, aux⟩⟩⟩, g⟩ := x
    simp only [Equiv.apply_symm_apply, Prod.mk.eta, Tperm_invol]
  right_inv y := by
    obtain ⟨R, k, hl, A, S⟩ := y
    simp only [Prod.mk.eta, Tperm_invol, Equiv.symm_apply_apply]

def eOut (a n w : ℕ) : Xp a n w ≃ Fin n × Z3 a n w where
  toFun x := (x.1.2.2.1.2, (x.1.1, x.1.2.1, x.1.2.2.1.1, x.1.2.2.2, x.2))
  invFun y := ((y.2.1, (y.2.2.1, ((y.2.2.2.1, y.1), y.2.2.2.2.1))), y.2.2.2.2.2)
  left_inv x := rfl
  right_inv y := rfl

/-- Size of the work register. -/
abbrev workN (a n w : ℕ) : ℕ := Fintype.card (Z3 a n w)

/-- Total register `Fin I`. -/
def IN (a n w : ℕ) : ℕ := n * workN a n w

/-- The output layout (as required by the theorem statement). -/
def outLayout (a n w : ℕ) : Fin (IN a n w) ≃ Fin n × Fin (workN a n w) := finProdFinEquiv.symm

/-- `Fin I ≃ Xp`. -/
def Φ (a n w : ℕ) : Fin (IN a n w) ≃ Xp a n w :=
  (outLayout a n w).trans ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin (Z3 a n w)).symm).trans
    (eOut a n w).symm)

/-- Transport a matrix on `Xp` to `Fin I`. -/
def toFin (G : Matrix (Xp a n w) (Xp a n w) ℂ) : Matrix (Fin (IN a n w)) (Fin (IN a n w)) ℂ :=
  G.submatrix (Φ a n w) (Φ a n w)

theorem toFin_mul (G H : Matrix (Xp a n w) (Xp a n w) ℂ) : toFin G * toFin H = toFin (G * H) := by
  simp [toFin, Matrix.submatrix_mul_equiv]

theorem toFin_one : toFin (1 : Matrix (Xp a n w) (Xp a n w) ℂ) = 1 := by
  simp [toFin, Matrix.submatrix_one_equiv]

theorem toFin_herm (G : Matrix (Xp a n w) (Xp a n w) ℂ) : (toFin G)ᴴ = toFin Gᴴ := by
  simp [toFin, Matrix.conjTranspose_submatrix]

theorem toFin_mem (G : Matrix (Xp a n w) (Xp a n w) ℂ) (hG : Gᴴ * G = 1) :
    toFin G ∈ Matrix.unitaryGroup (Fin (IN a n w)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, toFin_herm, toFin_mul, hG, toFin_one]

/-- `G ⊗ 1_garbage`. -/
def liftw (G : Matrix (Xr a n (ccn n)) (Xr a n (ccn n)) ℂ) : Matrix (Xp a n w) (Xp a n w) ℂ :=
  G ⊗ₖ (1 : Matrix (Qubits w) (Qubits w) ℂ)

/-- The oracle register types. -/
abbrev JR (a n w : ℕ) := BlockQLSPRegs a n w

/-- The state-preparation oracle on `Xp`. -/
def O1X (hn : 0 < n) (B : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ) :
    Matrix (Xp a n w) (Xp a n w) ℂ :=
  (B ⊗ₖ (1 : Matrix (Z2 a n) (Z2 a n) ℂ)).submatrix (eO1 hn) (eO1 hn)

/-! ### Steps -/

theorem pc_fst {α₁ α₂ β₁ β₂ : Type*} (e1 : α₁ ≃ α₂) (e2 : β₁ ≃ β₂) (p : α₁ × β₁) :
    ((Equiv.prodCongr e1 e2) p).1 = e1 p.1 := rfl
theorem pc_snd {α₁ α₂ β₁ β₂ : Type*} (e1 : α₁ ≃ α₂) (e2 : β₁ ≃ β₂) (p : α₁ × β₁) :
    ((Equiv.prodCongr e1 e2) p).2 = e2 p.2 := rfl

abbrev Step (a n w : ℕ) := FiniteOracleStep (JR a n w) (fun _ => true) (Fin (IN a n w))

def kn (G : Matrix (Xp a n w) (Xp a n w) ℂ) (hG : Gᴴ * G = 1) : Step a n w :=
  .known ⟨toFin G, toFin_mem G hG⟩

def qO1 (hn : 0 < n) (adj : Bool) : Step a n w :=
  .query 1 adj (Fintype.card (Z2 a n))
    ((Φ a n w).trans ((eO1 hn).trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin (Z2 a n)))))

def cqO0 (adj : Bool) : Step a n w :=
  .controlledQuery 0 rfl adj (Fintype.card (Z1 n w))
    ((Φ a n w).trans ((eCQ a n w).trans (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin (Z1 n w))))))

theorem kn_mat (G : Matrix (Xp a n w) (Xp a n w) ℂ) (hG) (O : (k : Fin 2) → Matrix (JR a n w k) (JR a n w k) ℂ) :
    (kn G hG).mat O = toFin G := rfl

theorem kron_fin_reindex {X J' Z : Type*} [Fintype Z] [DecidableEq Z] (B : Matrix J' J' ℂ)
    (e : X ≃ J' × Z) :
    (B ⊗ₖ (1 : Matrix (Fin (Fintype.card Z)) (Fin (Fintype.card Z)) ℂ)).submatrix
        (e.trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin Z)))
        (e.trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin Z))) =
      (B ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix e e := by
  ext x y
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_apply]

theorem ckron_fin_reindex {X J' Z : Type*} [Fintype Z] [DecidableEq Z] [DecidableEq J']
    (B : Matrix J' J' ℂ) (e : X ≃ Bool × (J' × Z)) :
    (controlled (B ⊗ₖ (1 : Matrix (Fin (Fintype.card Z)) (Fin (Fintype.card Z)) ℂ))).submatrix
        (e.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin Z))))
        (e.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin Z)))) =
      (controlled (B ⊗ₖ (1 : Matrix Z Z ℂ))).submatrix e e := by
  ext x y
  simp [controlled, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_apply, Prod.ext_iff]

theorem qO1_mat (hn : 0 < n) (adj : Bool) (O : (k : Fin 2) → Matrix (JR a n w k) (JR a n w k) ℂ) :
    (qO1 hn adj : Step a n w).mat O = toFin (O1X hn (if adj then star (O 1) else O 1)) := by
  have := kron_fin_reindex (X := Fin (IN a n w)) (if adj then star (O 1) else O 1 :
    Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ) ((Φ a n w).trans (eO1 hn))
  simp only [Equiv.trans_assoc] at this
  exact this.trans rfl

theorem cqO0_mat (adj : Bool) (O : (k : Fin 2) → Matrix (JR a n w k) (JR a n w k) ℂ) :
    (cqO0 adj : Step a n w).mat O =
      toFin (liftw (liftk (CQ (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) adj))) := by
  have h := ckron_fin_reindex (X := Fin (IN a n w)) (if adj then star (O 0) else O 0 :
    Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) ((Φ a n w).trans (eCQ a n w))
  simp only [Equiv.trans_assoc] at h
  refine h.trans ?_
  ext i j
  simp only [toFin, liftw, liftk, CQ, Ohat, Ph, Matrix.submatrix_apply,
    Equiv.trans_apply, pc_fst, pc_snd, Equiv.refl_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, controlled,
    Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_apply, eCQ, Equiv.coe_fn_mk]
  obtain ⟨⟨k, ⟨⟨h, l⟩, ⟨as, aux⟩⟩⟩, g⟩ := Φ a n w i
  obtain ⟨⟨k', ⟨⟨h', l'⟩, ⟨as', aux'⟩⟩⟩, g'⟩ := Φ a n w j
  simp only [Prod.mk.injEq]
  by_cases hk : k = k' <;> by_cases hh : h = h' <;> by_cases hl : l = l' <;>
    by_cases ha : aux = aux' <;> by_cases hg : g = g' <;> by_cases hs : as = as' <;>
    cases h <;> cases h' <;> cases adj <;> simp_all

end QLST6

end

-- ===== Circ4 =====

/-! # Vector-level action of the physical gates on `u ⊗ garbage` -/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QLST6

open QAlgorithms QAlgorithms.OptimalQLSPPaper

variable {a n w : ℕ}

/-- `u ⊗ g`. -/
def tens (u : Xr a n (ccn n) → ℂ) (g : Qubits w → ℂ) : Xp a n w → ℂ := fun x => u x.1 * g x.2

theorem liftw_mulVec (G : Matrix (Xr a n (ccn n)) (Xr a n (ccn n)) ℂ) (u : Xr a n (ccn n) → ℂ)
    (g : Qubits w → ℂ) : liftw G *ᵥ tens u g = tens (G *ᵥ u) g := by
  funext x
  simp only [liftw, tens, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun xr _ => ?_)
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x.2]
  · simp; ring
  · intro y _ hy; simp [Ne.symm hy]
  · simp

theorem tens_sub (u v : Xr a n (ccn n) → ℂ) (g : Qubits w → ℂ) :
    tens (u - v) g = tens u g - tens v g := by
  funext x; simp [tens, sub_mul]

theorem tens_smul (c : ℂ) (u : Xr a n (ccn n) → ℂ) (g : Qubits w → ℂ) :
    tens (c • u) g = c • tens u g := by
  funext x; simp [tens, mul_assoc]

theorem dot_tens (u v : Xr a n (ccn n) → ℂ) (g : Qubits w → ℂ) (hg : star g ⬝ᵥ g = 1) :
    star (tens u g) ⬝ᵥ tens v g = star u ⬝ᵥ v := by
  simp only [dotProduct, tens, Fintype.sum_prod_type, Pi.star_apply, star_mul']
  have : ∀ x, ∑ y, star (u x) * star (g y) * (v x * g y) = star (u x) * v x * (star g ⬝ᵥ g) := by
    intro x; simp only [dotProduct, Pi.star_apply, Finset.mul_sum]; congr 1; funext y; ring
  simp only [this, hg, mul_one]

theorem Emb_mulVec (v : Bool × Fin n → ℂ) (x : Xw a n (ccn n)) :
    (Emb a n (ccn n) *ᵥ v) x =
      if x.1.2 = false ∧ x.2.1.1 = zq a ∧ x.2.2 = zq (ccn n) then v (x.1.1, x.2.1.2) else 0 := by
  obtain ⟨⟨h, l⟩, ⟨⟨A, S⟩, aux⟩⟩ := x
  simp only [Emb, EY, eSmall, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single h, Finset.sum_eq_single S]
  · by_cases hl : l = false <;> by_cases hA : A = zq a <;> by_cases hx : aux = zq (ccn n) <;>
      simp [hl, hA, hx]
  · intro s _ hs; simp [Ne.symm hs]
  · simp
  · intro h' _ hh; simp [Ne.symm hh]
  · simp

/-! ### The state-preparation oracle -/

/-- The all-zero point with Hadamard qubit `kb`. -/
def zpt (hn : 0 < n) (kb : Bool) : Xp a n w :=
  ((kb, ((false, false), ((zq a, ⟨0, hn⟩), zq (ccn n)))), zq w)

theorem append_zq (m m' : ℕ) : (qubitsAppendEquiv m m').symm (zq m, zq m') = zq (m + m') := by
  apply (qubitsAppendEquiv m m').injective
  rw [Equiv.apply_symm_apply]
  ext i <;> simp [qubitsAppendEquiv, zq]

theorem O1_col (hn : 0 < n) (O : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ)
    (bvec : EuclideanSpace ℂ (Fin n)) (g : EuclideanSpace ℂ (Qubits w))
    (hg : ∀ z, act O (zeroKet _) z =
        padState (ccn n) (normalizedVec bvec) (qubitsAppendEquiv (ccn n) w z).1 *
          g (qubitsAppendEquiv (ccn n) w z).2)
    (kb : Bool) (x : Xp a n w) :
    O1X hn O x (zpt hn kb) =
      tens (fun xr => if xr.1 = kb then
        (Emb a n (ccn n) *ᵥ WithLp.ofLp (betaVec (normalizedVec bvec))) xr.2 else 0) (WithLp.ofLp g) x := by
  obtain ⟨⟨k, ⟨⟨h, l⟩, ⟨⟨A, S⟩, aux⟩⟩⟩, gw⟩ := x
  have hT0 : Tperm hn (⟨0, hn⟩, zq (ccn n)) = (⟨0, hn⟩, zq (ccn n)) := by
    rw [Tperm_apply, Tf_zq, encS_eq_zq_iff (⟨0, hn⟩ : Fin n) rfl]
  have hcol : ∀ R, O R (zq (ccn n + w)) = act O (zeroKet _) R := by
    intro R
    simp [act, zeroKet, ket]; rfl
  simp only [O1X, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, zpt, eO1,
    Equiv.coe_fn_mk, hT0, append_zq, hcol, hg, Equiv.apply_symm_apply, tens, Emb_mulVec, betaVec]
  have key := pad_T hn (normalizedVec bvec) (S, aux)
  rw [Tperm_apply]
  by_cases H : (k, (h, l), A, (Tf hn (S, aux)).1) = (kb, (false, false), zq a, ⟨0, hn⟩)
  · rw [if_pos H]
    simp only [Prod.mk.injEq] at H
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, h4⟩ := H
    simp only [h4, if_true, mul_one] at key
    simp only [mul_one, Bool.false_eq_true, ite_false, true_and, if_true]
    rw [key]
  · rw [if_neg H, mul_zero]
    split_ifs with h1 h2 h3
    · simp
    · exfalso; apply H
      obtain ⟨hl, hA, hx⟩ := h2
      subst h1 hl hA hx
      have : h = false := by simpa using h3
      subst this
      simp [Tf_zq]
    · simp
    · simp

end QLST6

end

-- ===== Circ5 =====

/-! # Gates, sandwich and controlled walk on the physical register -/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QLST6

open QAlgorithms QAlgorithms.OptimalQLSPPaper

variable {a n w : ℕ}

/-! ### Generic facts -/

theorem unit_comm {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (h : Aᴴ * A = 1) :
    A * Aᴴ = 1 := mul_eq_one_comm.mp h

theorem herm_unit {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (h : Aᴴ * A = 1) :
    (Aᴴ)ᴴ * Aᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact unit_comm A h

theorem mul_unit {κ : Type*} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ) (hA : Aᴴ * A = 1)
    (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]

theorem kron_unit {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

theorem one_unit {κ : Type*} [Fintype κ] [DecidableEq κ] : (1 : Matrix κ κ ℂ)ᴴ * 1 = 1 := by simp

theorem controlled_unit {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : Aᴴ * A = 1) : (controlled A)ᴴ * controlled A = 1 := by
  rw [controlled_herm, controlled_mul, hA]
  ext ⟨k, x⟩ ⟨k', y⟩; cases k <;> cases k' <;> simp [controlled, Matrix.one_apply]

theorem sub_unit {κ : Type*} [Fintype κ] [DecidableEq κ] (Pm : Matrix κ κ ℂ) (h1 : Pmᴴ = Pm)
    (h2 : Pm * Pm = Pm) : ((1 : Matrix κ κ ℂ) - (2 : ℂ) • Pm)ᴴ * (1 - (2 : ℂ) • Pm) = 1 := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h1, Matrix.conjTranspose_one]
  simp only [star_ofNat, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul]
  module

theorem sub_unit' {κ : Type*} [Fintype κ] [DecidableEq κ] (Pm : Matrix κ κ ℂ) (h1 : Pmᴴ = Pm)
    (h2 : Pm * Pm = Pm) : ((2 : ℂ) • Pm - 1)ᴴ * ((2 : ℂ) • Pm - 1) = 1 := by
  have := sub_unit Pm h1 h2
  rw [show (2 : ℂ) • Pm - 1 = -(1 - (2 : ℂ) • Pm) by abel, Matrix.conjTranspose_neg,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, this]

theorem hPi_of_proj {κ : Type*} [Fintype κ] [DecidableEq κ] (Pm : Matrix κ κ ℂ) (h1 : Pmᴴ = Pm)
    (h2 : Pm * Pm = Pm) : Pmᴴ * Pm + (1 - Pm)ᴴ * (1 - Pm) = 1 := by
  rw [Matrix.conjTranspose_sub, h1, Matrix.conjTranspose_one]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h2]
  abel

theorem Emb_one : (Emb a n (ccn n))ᴴ * Emb a n (ccn n) = 1 := by
  rw [Emb, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, EY_one]
  have : eSmallᴴ * eSmall = 1 := by
    ext i j
    simp only [Matrix.mul_apply, eSmall, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Fintype.sum_bool, Matrix.one_apply]
    cases i <;> cases j <;> simp
  rw [this, Matrix.one_kronecker_one]

def Pm (a n : ℕ) : Matrix (Xw a n (ccn n)) (Xw a n (ccn n)) ℂ :=
  Emb a n (ccn n) * (Emb a n (ccn n))ᴴ

theorem Pm_herm : (Pm a n)ᴴ = Pm a n := by simp [Pm, Matrix.conjTranspose_mul]

theorem Pm_idem : Pm a n * Pm a n = Pm a n := by
  simp only [Pm, Matrix.mul_assoc]; rw [← Matrix.mul_assoc _ (Emb a n _), Emb_one, Matrix.one_mul]

theorem hadamard_unit : hadamardᴴ * hadamard = 1 := by
  have hs : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hr : star ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by simp
  ext i j
  cases i <;> cases j <;>
    simp [QAlgorithms.hadamard, Matrix.mul_apply, Matrix.conjTranspose_apply, hs, hr] <;>
    norm_num [← two_mul]
  all_goals (rw [← hs]; ring)

/-! ### Physical vectors and circuits -/

def toFinVec (v : Xp a n w → ℂ) : Fin (IN a n w) → ℂ := fun i => v (Φ a n w i)

theorem toFin_mulVec (G : Matrix (Xp a n w) (Xp a n w) ℂ) (v : Xp a n w → ℂ) :
    toFin G *ᵥ toFinVec v = toFinVec (G *ᵥ v) := by
  funext i
  simp only [toFin, toFinVec, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (Φ a n w) _ _ (fun _ => rfl)

theorem circ_append {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (l1 l2 : FiniteOracleCircuit J ctl I) (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    FiniteOracleCircuit.unitary (l1 ++ l2) O =
      FiniteOracleCircuit.unitary l2 O * FiniteOracleCircuit.unitary l1 O := by
  simp [FiniteOracleCircuit.unitary, List.reverse_append, List.prod_append]

theorem circ_cons {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (s : FiniteOracleStep J ctl I) (l : FiniteOracleCircuit J ctl I)
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    FiniteOracleCircuit.unitary (s :: l) O = FiniteOracleCircuit.unitary l O * s.mat O := by
  simp [FiniteOracleCircuit.unitary]

theorem circ_nil {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) :
    FiniteOracleCircuit.unitary ([] : FiniteOracleCircuit J ctl I) O = 1 := by
  simp [FiniteOracleCircuit.unitary]

theorem circ_unit {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (hO : ∀ k, (O k)ᴴ * O k = 1)
    (l : FiniteOracleCircuit J ctl I) :
    (FiniteOracleCircuit.unitary l O)ᴴ * FiniteOracleCircuit.unitary l O = 1 := by
  induction l with
  | nil => simp [circ_nil]
  | cons s l ih =>
    rw [circ_cons]
    refine mul_unit _ _ ih ?_
    have hO' : ∀ k (adj : Bool), (if adj then star (O k) else O k)ᴴ * (if adj then star (O k) else O k) = 1 := by
      intro k adj; cases adj
      · simpa using hO k
      · simpa [Matrix.star_eq_conjTranspose] using unit_comm _ (hO k)
    cases s with
    | known U =>
      simpa [FiniteOracleStep.mat, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp U.2
    | query k adj w layout =>
      simp only [FiniteOracleStep.mat, Matrix.kronecker]
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, kron_unit _ _ (hO' k adj) one_unit,
        Matrix.submatrix_one_equiv]
    | controlledQuery k al adj w layout =>
      simp only [FiniteOracleStep.mat, Matrix.kronecker]
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        controlled_unit _ (kron_unit _ _ (hO' k adj) one_unit), Matrix.submatrix_one_equiv]

/-! ### Known gates -/

def knU (G : Matrix (Xp a n w) (Xp a n w) ℂ) : Step a n w :=
  if h : Gᴴ * G = 1 then kn G h else kn 1 one_unit

theorem knU_mat (G : Matrix (Xp a n w) (Xp a n w) ℂ) (hG : Gᴴ * G = 1)
    (O : (k : Fin 2) → Matrix (JR a n w k) (JR a n w k) ℂ) : (knU G).mat O = toFin G := by
  simp [knU, hG, kn_mat]

/-! ### The reflection sandwich -/

def Dz (hn : 0 < n) : Matrix (Xp a n w) (Xp a n w) ℂ :=
  Matrix.diagonal fun x => if x = zpt hn true then -1 else 1

theorem Dz_unit (hn : 0 < n) : (Dz hn : Matrix (Xp a n w) (Xp a n w) ℂ)ᴴ * Dz hn = 1 := by
  ext x y
  simp only [Dz, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply, Pi.star_apply]
  split_ifs <;> simp

theorem O1X_herm (hn : 0 < n) (B : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ) :
    (O1X hn B : Matrix (Xp a n w) (Xp a n w) ℂ)ᴴ = O1X hn Bᴴ := by
  simp [O1X, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

theorem O1X_mul (hn : 0 < n) (B C : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ) :
    (O1X hn B : Matrix (Xp a n w) (Xp a n w) ℂ) * O1X hn C = O1X hn (B * C) := by
  simp [O1X, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

theorem O1X_one (hn : 0 < n) :
    (O1X hn (1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ) : Matrix (Xp a n w) (Xp a n w) ℂ) = 1 := by
  simp [O1X, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem outer_mulVec' {κ : Type*} [Fintype κ] (W : κ → ℂ) (u : κ → ℂ) :
    (outer (WithLp.toLp 2 W : EuclideanSpace ℂ κ)) *ᵥ u = (star W ⬝ᵥ u) • W := by
  funext x
  simp [outer, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

theorem sandwich (hn : 0 < n) (O : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ)
    (hO : Oᴴ * O = 1) (bvec : EuclideanSpace ℂ (Fin n)) (g : EuclideanSpace ℂ (Qubits w))
    (hg1 : star (WithLp.ofLp g) ⬝ᵥ WithLp.ofLp g = 1)
    (hg : ∀ z, act O (zeroKet _) z =
        padState (ccn n) (normalizedVec bvec) (qubitsAppendEquiv (ccn n) w z).1 *
          g (qubitsAppendEquiv (ccn n) w z).2)
    (u : Xr a n (ccn n) → ℂ) :
    O1X hn O *ᵥ (Dz hn *ᵥ (O1X hn Oᴴ *ᵥ tens u (WithLp.ofLp g))) =
      tens (controlled ((1 : Matrix (Xw a n (ccn n)) (Xw a n (ccn n)) ℂ) - (2 : ℂ) •
        outer (mact (Emb a n (ccn n)) (betaVec (normalizedVec bvec)))) *ᵥ u) (WithLp.ofLp g) := by
  set z := (zpt hn true : Xp a n w)
  set col : Xp a n w → ℂ := fun x => O1X hn O x z
  set Wv : Xr a n (ccn n) → ℂ := fun xr => if xr.1 = true then
      (Emb a n (ccn n) *ᵥ WithLp.ofLp (betaVec (normalizedVec bvec))) xr.2 else 0
  have hcol : col = tens Wv (WithLp.ofLp g) := funext fun x => O1_col hn O bvec g hg true x
  have hD : ∀ y : Xp a n w → ℂ, Dz hn *ᵥ y = y - (2 * y z) • Pi.single z 1 := by
    intro y; funext x
    simp only [Dz, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hx : x = z <;> simp [hx, z]; ring
  have hsingle : O1X hn O *ᵥ (Pi.single z (1 : ℂ)) = col := by
    funext x; simp [Matrix.mulVec_single, col]
  have hz : (O1X hn Oᴴ *ᵥ tens u (WithLp.ofLp g)) z = star Wv ⬝ᵥ u := by
    rw [← O1X_herm]
    have : ((O1X hn O)ᴴ *ᵥ tens u (WithLp.ofLp g)) z = star col ⬝ᵥ tens u (WithLp.ofLp g) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, col, Pi.star_apply]
    rw [this, hcol, dot_tens _ _ _ hg1]
  have hUU : O1X hn O * O1X hn Oᴴ = (1 : Matrix (Xp a n w) (Xp a n w) ℂ) := by
    rw [O1X_mul, unit_comm O hO, O1X_one]
  rw [hD, Matrix.mulVec_sub, Matrix.mulVec_smul, hsingle, Matrix.mulVec_mulVec, hUU,
    Matrix.one_mulVec, hz, hcol, controlled_refl, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, outer_mulVec', tens_sub, tens_smul, tens_smul]
  have hk : k1 (WithLp.ofLp (mact (Emb a n (ccn n)) (betaVec (normalizedVec bvec)))) = Wv := rfl
  rw [hk, smul_smul]

end QLST6

end

-- ===== Circ6 =====

/-! # The program and the tracking of the physical state -/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QLST6

open QAlgorithms QAlgorithms.OptimalQLSPPaper

variable {a n w : ℕ}

/-! ### Gate lists -/

abbrev Yone (a n : ℕ) : Matrix (Yr a n (ccn n)) (Yr a n (ccn n)) ℂ := 1

def gK (G : Matrix (Xw a n (ccn n)) (Xw a n (ccn n)) ℂ) : Step a n w := knU (liftw (liftk G))
def gC (G : Matrix (Xw a n (ccn n)) (Xw a n (ccn n)) ℂ) : Step a n w := knU (liftw (controlled G))

def UtSteps (t : ℝ) : List (Step a n w) :=
  [gK (Kstart t ⊗ₖ Yone a n), cqO0 false, gK (Kmid ⊗ₖ Yone a n), cqO0 true, gK (Kend t ⊗ₖ Yone a n)]

def UtdSteps (t : ℝ) : List (Step a n w) :=
  [gK ((Kend t ⊗ₖ Yone a n)ᴴ), cqO0 false, gK ((Kmid ⊗ₖ Yone a n)ᴴ), cqO0 true,
    gK ((Kstart t ⊗ₖ Yone a n)ᴴ)]

def cWsteps (hn : 0 < n) (t : ℝ) : List (Step a n w) :=
  UtSteps t ++ [qO1 hn true, knU (Dz hn), qO1 hn false, gC (1 - (2 : ℂ) • Pm a n)] ++ UtdSteps t ++
    [gC ((2 : ℂ) • Pm a n - 1)]

def hadSteps (hn : 0 < n) (t : ℝ) (q : ℕ) : List (Step a n w) :=
  [knU (liftw (Hk (Xw a n (ccn n))))] ++ (List.replicate (2 ^ q) (cWsteps hn t)).flatten ++
    [knU (liftw (Hk (Xw a n (ccn n))))]

/-! ### Projectors -/

def PPm (a n : ℕ) : Matrix (Xr a n (ccn n)) (Xr a n (ccn n)) ℂ :=
  (Matrix.diagonal fun k : Bool => if k then (0 : ℂ) else 1) ⊗ₖ Pm a n

def Phm (a n : ℕ) : Matrix (Xr a n (ccn n)) (Xr a n (ccn n)) ℂ := liftk (Ph true ⊗ₖ Yone a n)

theorem kron_herm_idem {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) (hA2 : A * A = A)
    (hB2 : B * B = B) : (A ⊗ₖ B)ᴴ = A ⊗ₖ B ∧ (A ⊗ₖ B) * (A ⊗ₖ B) = A ⊗ₖ B := by
  refine ⟨by rw [Matrix.conjTranspose_kronecker, hA, hB], ?_⟩
  rw [← Matrix.mul_kronecker_mul, hA2, hB2]

theorem diag01_herm : (Matrix.diagonal fun k : Bool => if k then (0 : ℂ) else 1)ᴴ =
    Matrix.diagonal fun k : Bool => if k then (0 : ℂ) else 1 := by
  rw [Matrix.diagonal_conjTranspose]; congr 1; funext k; cases k <;> simp

theorem diag01_idem : (Matrix.diagonal fun k : Bool => if k then (0 : ℂ) else 1) *
    (Matrix.diagonal fun k : Bool => if k then (0 : ℂ) else 1) =
    Matrix.diagonal fun k : Bool => if k then (0 : ℂ) else 1 := by
  rw [Matrix.diagonal_mul_diagonal]; congr 1; funext k; cases k <;> simp

theorem PPm_proj : (PPm a n)ᴴ = PPm a n ∧ PPm a n * PPm a n = PPm a n :=
  kron_herm_idem _ _ diag01_herm Pm_herm diag01_idem Pm_idem

theorem Phm_proj : (Phm a n)ᴴ = Phm a n ∧ Phm a n * Phm a n = Phm a n := by
  have h1 := kron_herm_idem (Ph true) (Yone a n) (Ph_herm true) (by simp) (by
    rw [Ph_mul_Ph]; simp) (by simp)
  exact kron_herm_idem _ _ (by simp) h1.1 (by simp) h1.2

theorem Pk0_proj {κ : Type*} [Fintype κ] [DecidableEq κ] :
    (Pk0 κ)ᴴ = Pk0 κ ∧ Pk0 κ * Pk0 κ = Pk0 κ := by
  constructor
  · rw [Pk0, Matrix.diagonal_conjTranspose]; congr 1; funext p; split_ifs <;> simp_all
  · rw [Pk0, Matrix.diagonal_mul_diagonal]; congr 1; funext p; split_ifs <;> simp

theorem toFin_liftw_proj (Q : Matrix (Xr a n (ccn n)) (Xr a n (ccn n)) ℂ) (h1 : Qᴴ = Q)
    (h2 : Q * Q = Q) :
    (toFin (liftw Q : Matrix (Xp a n w) (Xp a n w) ℂ))ᴴ * toFin (liftw Q) +
      (1 - toFin (liftw Q : Matrix (Xp a n w) (Xp a n w) ℂ))ᴴ * (1 - toFin (liftw Q)) = 1 := by
  have hh := kron_herm_idem Q (1 : Matrix (Qubits w) (Qubits w) ℂ) h1 (by simp) h2 (by simp)
  apply hPi_of_proj
  · rw [toFin_herm]; exact congrArg toFin hh.1
  · rw [toFin_mul]; exact congrArg toFin hh.2

/-! ### Blocks and the program -/

abbrev BlockT (a n w : ℕ) := Block (JR a n w) (fun _ => true) (Fin (IN a n w))

def initBlock (hn : 0 < n) : BlockT a n w :=
  ⟨[qO1 hn false], 1, by simp⟩

def hadBlock (hn : 0 < n) (t : ℝ) (q : ℕ) : BlockT a n w :=
  ⟨hadSteps hn t q, toFin (liftw (Pk0 (Xw a n (ccn n)))), toFin_liftw_proj _ Pk0_proj.1 Pk0_proj.2⟩

def pBlock : BlockT a n w :=
  ⟨[], toFin (liftw (PPm a n)), toFin_liftw_proj _ PPm_proj.1 PPm_proj.2⟩

def finBlock : BlockT a n w :=
  ⟨[], toFin (liftw (Phm a n)), toFin_liftw_proj _ Phm_proj.1 Phm_proj.2⟩

def filterBlocks (hn : 0 < n) (t : ℝ) (r : ℕ) : List (BlockT a n w) :=
  (List.range r).map (hadBlock hn t) ++ [pBlock]

def allBlocks (hn : 0 < n) (kap : ℝ) (R : ℕ) : List (BlockT a n w) :=
  [initBlock hn] ++ (schedule kap R).flatMap (fun p => filterBlocks hn p.1 p.2) ++ [finBlock]

def theProg (hn : 0 < n) (kap : ℝ) (R : ℕ) :
    RetainedOracle.QueryProgram (BlockQLSPRegs a n w) (fun _ => true) (Fin (IN a n w)) :=
  blockProg (allBlocks hn kap R)

/-! ### Reduced actions of circuits -/

section Acts

variable (O : (k : Fin 2) → Matrix (JR a n w k) (JR a n w k) ℂ) (g : Qubits w → ℂ)

/-- A circuit acts on `u ⊗ g` as `G u ⊗ g`. -/
def Acts (l : List (Step a n w)) (G : Matrix (Xr a n (ccn n)) (Xr a n (ccn n)) ℂ) : Prop :=
  ∀ u, FiniteOracleCircuit.unitary l O *ᵥ toFinVec (tens u g) = toFinVec (tens (G *ᵥ u) g)

theorem Acts_nil : Acts O g [] 1 := by
  intro u; simp [circ_nil]

theorem Acts_append {l1 l2 : List (Step a n w)} {G1 G2} (h1 : Acts O g l1 G1) (h2 : Acts O g l2 G2) :
    Acts O g (l1 ++ l2) (G2 * G1) := by
  intro u
  rw [circ_append, ← Matrix.mulVec_mulVec, h1, h2, Matrix.mulVec_mulVec]

theorem Acts_cons {s : Step a n w} {l : List (Step a n w)} {G1 G2} (h1 : Acts O g [s] G1)
    (h2 : Acts O g l G2) : Acts O g (s :: l) (G2 * G1) := Acts_append O g h1 h2

theorem Acts_single (s : Step a n w) (G : Matrix (Xr a n (ccn n)) (Xr a n (ccn n)) ℂ)
    (h : ∀ u, s.mat O *ᵥ toFinVec (tens u g) = toFinVec (tens (G *ᵥ u) g)) : Acts O g [s] G := by
  intro u; rw [circ_cons, circ_nil, Matrix.one_mul, h]

theorem Acts_knU (G : Matrix (Xr a n (ccn n)) (Xr a n (ccn n)) ℂ) (hG : Gᴴ * G = 1) :
    Acts O g [knU (liftw G)] G := by
  apply Acts_single
  intro u
  have hU : (liftw G : Matrix (Xp a n w) (Xp a n w) ℂ)ᴴ * liftw G = 1 := kron_unit _ _ hG one_unit
  rw [knU_mat _ hU, toFin_mulVec, liftw_mulVec]

theorem Acts_gK (G : Matrix (Xw a n (ccn n)) (Xw a n (ccn n)) ℂ) (hG : Gᴴ * G = 1) :
    Acts O g [gK G] (liftk G) := Acts_knU O g _ (kron_unit _ _ one_unit hG)

theorem Acts_gC (G : Matrix (Xw a n (ccn n)) (Xw a n (ccn n)) ℂ) (hG : Gᴴ * G = 1) :
    Acts O g [gC G] (controlled G) := Acts_knU O g _ (controlled_unit _ hG)

theorem Acts_cq (adj : Bool) :
    Acts O g [cqO0 adj] (liftk (CQ (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) adj)) := by
  apply Acts_single
  intro u
  rw [cqO0_mat, toFin_mulVec, liftw_mulVec]

theorem liftk_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ) :
    liftk A * liftk B = liftk (A * B) := by
  simp [liftk, ← Matrix.mul_kronecker_mul]

theorem Acts_replicate (l : List (Step a n w)) (G) (h : Acts O g l G) (m : ℕ) :
    Acts O g (List.replicate m l).flatten (G ^ m) := by
  induction m with
  | zero => simpa using Acts_nil O g
  | succ m ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, pow_succ']
    exact Acts_append O g ih h

end Acts

end QLST6

end

-- ===== Circ7 =====

/-! # Actions of the blocks -/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QLST6

open QAlgorithms QAlgorithms.OptimalQLSPPaper

variable {a n w : ℕ}

section Act

variable (hn : 0 < n) (O : (k : Fin 2) → Matrix (JR a n w k) (JR a n w k) ℂ)
  (hO0 : (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
  (g : EuclideanSpace ℂ (Qubits w))

/-- Abbreviation for the walk with the oracle `O 0`. -/
def Wt (bh : EuclideanSpace ℂ (Fin n)) (t : ℝ) : Matrix (Xw a n (ccn n)) (Xw a n (ccn n)) ℂ :=
  walkOp (Emb a n (ccn n)) (Ut (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) t)
    (betaVec bh)

include hO0 in
theorem Acts_Ut (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Acts O (WithLp.ofLp g) (UtSteps t)
      (liftk (Ut (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) t)) := by
  have hs : (Kstart t)ᴴ * Kstart t = 1 := by rw [Kstart_herm, Kstart_mul_self t ht0 ht1]
  have h1 := Acts_gK O (WithLp.ofLp g) _ (kron_unit _ (Yone a n) hs one_unit)
  have h2 := Acts_cq O (WithLp.ofLp g) false
  have h3 := Acts_gK O (WithLp.ofLp g) _ (kron_unit _ (Yone a n) Kmid_unit one_unit)
  have h4 := Acts_cq O (WithLp.ofLp g) true
  have h5 := Acts_gK O (WithLp.ofLp g) _ (kron_unit _ (Yone a n) (Kend_unit t ht0 ht1) one_unit)
  have := Acts_cons O _ h1 (Acts_cons O _ h2 (Acts_cons O _ h3 (Acts_cons O _ h4
    (Acts_cons O _ h5 (Acts_nil O _)))))
  have e : liftk (Ut (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) t) =
      (((((1 * liftk (Kend t ⊗ₖ Yone a n)) * liftk (CQ (ccn n) (O 0) true)) *
        liftk (Kmid ⊗ₖ Yone a n)) * liftk (CQ (ccn n) (O 0) false)) * liftk (Kstart t ⊗ₖ Yone a n)) := by
    simp only [Matrix.one_mul, liftk_mul, Ut]
  rw [e]; exact this

include hO0 in
theorem Acts_Utd (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Acts O (WithLp.ofLp g) (UtdSteps t)
      (liftk (Ut (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) t)ᴴ) := by
  have hs : (Kstart t)ᴴ * Kstart t = 1 := by rw [Kstart_herm, Kstart_mul_self t ht0 ht1]
  have h1 := Acts_gK O (WithLp.ofLp g) _ (herm_unit _ (kron_unit _ (Yone a n) (Kend_unit t ht0 ht1) one_unit))
  have h2 := Acts_cq O (WithLp.ofLp g) false
  have h3 := Acts_gK O (WithLp.ofLp g) _ (herm_unit _ (kron_unit _ (Yone a n) Kmid_unit one_unit))
  have h4 := Acts_cq O (WithLp.ofLp g) true
  have h5 := Acts_gK O (WithLp.ofLp g) _ (herm_unit _ (kron_unit _ (Yone a n) hs one_unit))
  have := Acts_cons O _ h1 (Acts_cons O _ h2 (Acts_cons O _ h3 (Acts_cons O _ h4
    (Acts_cons O _ h5 (Acts_nil O _)))))
  have e : liftk (Ut (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) t)ᴴ =
      (((((1 * liftk ((Kstart t ⊗ₖ Yone a n)ᴴ)) * liftk (CQ (ccn n) (O 0) true)) *
        liftk ((Kmid ⊗ₖ Yone a n)ᴴ)) * liftk (CQ (ccn n) (O 0) false)) * liftk ((Kend t ⊗ₖ Yone a n)ᴴ)) := by
    have c1 := CQ_herm (cc := ccn n) (a := a) (n := n) (O 0) false
    have c2 := CQ_herm (cc := ccn n) (a := a) (n := n) (O 0) true
    simp only [Bool.not_true, Bool.not_false] at c1 c2
    simp only [Yone, Ut, Matrix.conjTranspose_mul, c1, c2, ← liftk_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [e]; exact this

theorem Acts_sandwich (hO1 : (O 1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ)ᴴ * O 1 = 1)
    (bvec : EuclideanSpace ℂ (Fin n))
    (hg1 : star (WithLp.ofLp g) ⬝ᵥ WithLp.ofLp g = 1)
    (hg : ∀ z, act (O 1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ) (zeroKet _) z =
        padState (ccn n) (normalizedVec bvec) (qubitsAppendEquiv (ccn n) w z).1 *
          g (qubitsAppendEquiv (ccn n) w z).2) :
    Acts O (WithLp.ofLp g) [qO1 hn true, knU (Dz hn), qO1 hn false]
      (controlled ((1 : Matrix (Xw a n (ccn n)) (Xw a n (ccn n)) ℂ) - (2 : ℂ) •
        outer (mact (Emb a n (ccn n)) (betaVec (normalizedVec bvec))))) := by
  intro u
  have m1 : (qO1 hn true : Step a n w).mat O =
      toFin (O1X hn (O 1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ)ᴴ) := by
    rw [qO1_mat]; rfl
  have m2 : (qO1 hn false : Step a n w).mat O =
      toFin (O1X hn (O 1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ)) := by
    rw [qO1_mat]; rfl
  rw [circ_cons, circ_cons, circ_cons, circ_nil, Matrix.one_mul, m1, m2, knU_mat _ (Dz_unit hn)]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toFin_mulVec, toFin_mulVec, toFin_mulVec]
  exact congrArg toFinVec (sandwich hn (O 1) hO1 bvec g hg1 hg u)

include hO0 in
theorem Acts_cW (hO1 : (O 1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ)ᴴ * O 1 = 1)
    (bvec : EuclideanSpace ℂ (Fin n))
    (hg1 : star (WithLp.ofLp g) ⬝ᵥ WithLp.ofLp g = 1)
    (hg : ∀ z, act (O 1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ) (zeroKet _) z =
        padState (ccn n) (normalizedVec bvec) (qubitsAppendEquiv (ccn n) w z).1 *
          g (qubitsAppendEquiv (ccn n) w z).2)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Acts O (WithLp.ofLp g) (cWsteps hn t) (controlled (Wt O (normalizedVec bvec) t)) := by
  have hP1 := Acts_gC O (WithLp.ofLp g) _ (sub_unit _ (Pm_herm (a := a) (n := n)) Pm_idem)
  have hP2 := Acts_gC O (WithLp.ofLp g) _ (sub_unit' _ (Pm_herm (a := a) (n := n)) Pm_idem)
  have hS := Acts_sandwich hn O g hO1 bvec hg1 hg
  have hU := Acts_Ut O hO0 g t ht0 ht1
  have hUd := Acts_Utd O hO0 g t ht0 ht1
  have hSP := Acts_append O _ hS hP1
  have := Acts_append O _ (Acts_append O _ (Acts_append O _ hU hSP) hUd) hP2
  have hUU := Ut_unit (cc := ccn n) _ hO0 t ht0 ht1
  have e : controlled (Wt O (normalizedVec bvec) t) =
      controlled ((2 : ℂ) • Pm a n - 1) *
        (liftk (Ut (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) t)ᴴ *
          ((controlled (1 - (2 : ℂ) • Pm a n) *
            controlled ((1 : Matrix (Xw a n (ccn n)) (Xw a n (ccn n)) ℂ) - (2 : ℂ) •
              outer (mact (Emb a n (ccn n)) (betaVec (normalizedVec bvec))))) *
            liftk (Ut (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) t))) := by
    rw [Wt, ← walk_decomp _ _ hUU]
    simp only [Pm, Matrix.mul_assoc]
  rw [e]
  exact this

end Act

end QLST6

end

-- ===== Circ8 =====

/-! # Kraus operators of the blocks and the final state -/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QLST6

open QAlgorithms QAlgorithms.OptimalQLSPPaper

variable {a n w : ℕ}

theorem blocksKraus_append {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (l1 l2 : List (Block J ctl I)) :
    blocksKraus O (l1 ++ l2) = blocksKraus O l2 * blocksKraus O l1 := by
  induction l1 with
  | nil => simp [blocksKraus]
  | cons b l ih => simp [blocksKraus, ih, Matrix.mul_assoc]

theorem blocksKraus_single {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
    (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (b : Block J ctl I) :
    blocksKraus O [b] = b.Pi * FiniteOracleCircuit.unitary b.steps O := by
  simp [blocksKraus]

theorem PPm_k0 (φ : Xw a n (ccn n) → ℂ) : PPm a n *ᵥ k0 φ = k0 (Pm a n *ᵥ φ) := by
  funext ⟨k, x⟩
  simp only [PPm, k0, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
  cases k <;> simp

theorem Phm_diag : Phm a n = Matrix.diagonal fun p : Xr a n (ccn n) => if p.2.1.1 then (1 : ℂ) else 0 := by
  ext ⟨k, ⟨⟨h, l⟩, y⟩⟩ ⟨k', ⟨⟨h', l'⟩, y'⟩⟩
  simp only [Phm, liftk, Ph, Yone, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
    Prod.mk.injEq]
  by_cases hk : k = k' <;> by_cases hh : h = h' <;> by_cases hl : l = l' <;> by_cases hy : y = y' <;>
    simp [hk, hh, hl, hy]

theorem Phm_k0 (v : Bool × Fin n → ℂ) :
    Phm a n *ᵥ k0 (Emb a n (ccn n) *ᵥ v) =
      k0 (Emb a n (ccn n) *ᵥ fun p => if p.1 then v p else 0) := by
  funext ⟨k, x⟩
  rw [Phm_diag, Matrix.mulVec_diagonal]
  cases k
  · simp only [k0, Bool.false_eq_true, ite_false]
    rw [Emb_mulVec, Emb_mulVec]
    obtain ⟨⟨h, l⟩, y⟩ := x
    cases h <;> simp
  · simp [k0]

section Fold

variable (hn : 0 < n) (O : (k : Fin 2) → Matrix (JR a n w k) (JR a n w k) ℂ)
  (hO0 : (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
  (hO1 : (O 1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ)ᴴ * O 1 = 1)
  (bvec : EuclideanSpace ℂ (Fin n)) (g : EuclideanSpace ℂ (Qubits w))
  (hg1 : star (WithLp.ofLp g) ⬝ᵥ WithLp.ofLp g = 1)
  (hg : ∀ z, act (O 1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ) (zeroKet _) z =
      padState (ccn n) (normalizedVec bvec) (qubitsAppendEquiv (ccn n) w z).1 *
        g (qubitsAppendEquiv (ccn n) w z).2)

include hO0 hO1 hg1 hg in
theorem had_block (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q : ℕ) (φ : Xw a n (ccn n) → ℂ) :
    blocksKraus O [hadBlock hn t q] *ᵥ toFinVec (tens (k0 φ) (WithLp.ofLp g)) =
      toFinVec (tens (k0 (((2 : ℂ)⁻¹ • (1 + (Wt O (normalizedVec bvec) t) ^ (2 ^ q))) *ᵥ φ))
        (WithLp.ofLp g)) := by
  have hH := Acts_knU O (WithLp.ofLp g) (Hk (Xw a n (ccn n))) (kron_unit _ _ hadamard_unit one_unit)
  have hW := Acts_replicate O _ _ _ (Acts_cW hn O hO0 g hO1 bvec hg1 hg t ht0 ht1) (2 ^ q)
  have hA := Acts_append O _ (Acts_append O _ hH hW) hH
  rw [blocksKraus_single, ← Matrix.mulVec_mulVec]
  have e1 : FiniteOracleCircuit.unitary (hadBlock hn t q : BlockT a n w).steps O *ᵥ
      toFinVec (tens (k0 φ) (WithLp.ofLp g)) = _ := hA (k0 φ)
  simp only [hadBlock] at e1 ⊢
  rw [e1, toFin_mulVec, liftw_mulVec, controlled_pow, Matrix.mulVec_mulVec,
    show Pk0 (Xw a n (ccn n)) * (Hk (Xw a n (ccn n)) * (controlled (Wt O (normalizedVec bvec) t ^ 2 ^ q) *
      Hk (Xw a n (ccn n)))) = Pk0 (Xw a n (ccn n)) * Hk (Xw a n (ccn n)) *
      controlled (Wt O (normalizedVec bvec) t ^ 2 ^ q) * Hk (Xw a n (ccn n)) by
        simp only [Matrix.mul_assoc], had_test, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]

include hO0 hO1 hg1 hg in
theorem hads_block (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r : ℕ) (φ : Xw a n (ccn n) → ℂ) :
    blocksKraus O ((List.range r).map (hadBlock hn t)) *ᵥ toFinVec (tens (k0 φ) (WithLp.ofLp g)) =
      toFinVec (tens (k0 ((((List.range r).map fun q =>
        (2 : ℂ)⁻¹ • (1 + (Wt O (normalizedVec bvec) t) ^ (2 ^ q))).reverse.prod) *ᵥ φ))
        (WithLp.ofLp g)) := by
  induction r with
  | zero => simp [blocksKraus]
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.map_append, blocksKraus_append, ← Matrix.mulVec_mulVec,
      ih, List.map_singleton, List.map_singleton, had_block hn O hO0 hO1 bvec g hg1 hg t ht0 ht1,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.prod_cons,
      Matrix.mulVec_mulVec]

include hO0 hO1 hg1 hg in
theorem filter_blocks (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r : ℕ) (v : EuclideanSpace ℂ (Bool × Fin n)) :
    blocksKraus O (filterBlocks hn t r) *ᵥ
        toFinVec (tens (k0 (Emb a n (ccn n) *ᵥ WithLp.ofLp v)) (WithLp.ofLp g)) =
      toFinVec (tens (k0 (Emb a n (ccn n) *ᵥ WithLp.ofLp (mact (filterOp (Emb a n (ccn n))
        (Ut (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) t)
        (betaVec (normalizedVec bvec)) r) v))) (WithLp.ofLp g)) := by
  rw [filterBlocks, blocksKraus_append, ← Matrix.mulVec_mulVec,
    hads_block hn O hO0 hO1 bvec g hg1 hg t ht0 ht1, dyadic_prod_reverse, blocksKraus_single]
  simp only [pBlock, circ_nil, Matrix.mul_one]
  rw [toFin_mulVec, liftw_mulVec, PPm_k0]
  congr 3
  simp only [mact, filterOp, Pm, Wt, Matrix.mulVec_mulVec, Matrix.mul_assoc]

include hO0 hO1 hg1 hg in
theorem sched_blocks (s : List (ℝ × ℕ)) (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ p.1 ≤ 1)
    (v : EuclideanSpace ℂ (Bool × Fin n)) :
    blocksKraus O (s.flatMap fun p => filterBlocks hn p.1 p.2) *ᵥ
        toFinVec (tens (k0 (Emb a n (ccn n) *ᵥ WithLp.ofLp v)) (WithLp.ofLp g)) =
      toFinVec (tens (k0 (Emb a n (ccn n) *ᵥ WithLp.ofLp (runFilters (Emb a n (ccn n))
        (fun t => Ut (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) t)
        (betaVec (normalizedVec bvec)) s v))) (WithLp.ofLp g)) := by
  induction s generalizing v with
  | nil => simp [blocksKraus, runFilters]
  | cons p s ih =>
    rw [List.flatMap_cons, blocksKraus_append, ← Matrix.mulVec_mulVec,
      filter_blocks hn O hO0 hO1 bvec g hg1 hg p.1 (hs p List.mem_cons_self).1
        (hs p List.mem_cons_self).2 p.2 v,
      ih (fun p' hp' => hs p' (List.mem_cons_of_mem _ hp'))]
    rfl

end Fold

end QLST6

end

-- ===== Main =====

/-! # Assembly of Theorem 6 -/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QLST6

open QAlgorithms QAlgorithms.OptimalQLSPPaper

variable {a n w : ℕ}

/-! ### Start state, init and final blocks -/

def startVec (a w : ℕ) (hn : 0 < n) : EuclideanSpace ℂ (Fin (IN a n w)) :=
  WithLp.toLp 2 (toFinVec (Pi.single (zpt hn false : Xp a n w) (1 : ℂ)))

theorem startVec_norm (hn : 0 < n) : ‖startVec a w hn‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have : ∑ i, ‖(startVec a w hn) i‖ ^ 2 = ∑ x : Xp a n w, ‖(Pi.single (zpt hn false) (1 : ℂ) : Xp a n w → ℂ) x‖ ^ 2 :=
    Fintype.sum_equiv (Φ a n w) _ _ (fun _ => rfl)
  rw [this, Finset.sum_eq_single (zpt hn false)]
  · simp
  · intro x _ hx; simp [Pi.single_apply, hx]
  · simp

theorem init_block (hn : 0 < n) (O : (k : Fin 2) → Matrix (JR a n w k) (JR a n w k) ℂ)
    (bvec : EuclideanSpace ℂ (Fin n)) (g : EuclideanSpace ℂ (Qubits w))
    (hg : ∀ z, act (O 1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ) (zeroKet _) z =
      padState (ccn n) (normalizedVec bvec) (qubitsAppendEquiv (ccn n) w z).1 *
        g (qubitsAppendEquiv (ccn n) w z).2) :
    blocksKraus O [initBlock hn] *ᵥ WithLp.ofLp (startVec a w hn) =
      toFinVec (tens (k0 (Emb a n (ccn n) *ᵥ WithLp.ofLp (betaVec (normalizedVec bvec))))
        (WithLp.ofLp g)) := by
  have m2 : (qO1 hn false : Step a n w).mat O =
      toFin (O1X hn (O 1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ)) := by
    rw [qO1_mat]; rfl
  rw [blocksKraus_single]
  simp only [initBlock, Matrix.one_mul, circ_cons, circ_nil, Matrix.one_mul, m2]
  show toFin _ *ᵥ toFinVec _ = _
  rw [toFin_mulVec]
  congr 1
  funext x
  rw [show (O1X hn (O 1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ) *ᵥ
      Pi.single (zpt hn false) (1 : ℂ)) x = O1X hn (O 1) x (zpt hn false) by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]]
  rw [O1_col hn (O 1) bvec g hg false x]
  congr 1
  funext xr
  obtain ⟨kk, xx⟩ := xr
  cases kk <;> simp [k0]

theorem fin_block (O : (k : Fin 2) → Matrix (JR a n w k) (JR a n w k) ℂ) (g : Qubits w → ℂ)
    (v : Bool × Fin n → ℂ) :
    blocksKraus O [(finBlock : BlockT a n w)] *ᵥ toFinVec (tens (k0 (Emb a n (ccn n) *ᵥ v)) g) =
      toFinVec (tens (k0 (Emb a n (ccn n) *ᵥ fun p => if p.1 then v p else 0)) g) := by
  rw [blocksKraus_single]
  simp only [finBlock, circ_nil, Matrix.mul_one]
  rw [toFin_mulVec, liftw_mulVec, Phm_k0]

/-! ### Matrix facts -/

theorem conj_pure {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    K * pureDensity ψ * Kᴴ = pureDensity (WithLp.toLp 2 (K *ᵥ WithLp.ofLp ψ)) := by
  ext i j
  simp only [pureDensity, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp; ring

theorem trace_traceRight {α β : Type*} [Fintype α] [Fintype β] (X : Matrix (α × β) (α × β) ℂ) :
    (traceRight X).trace = X.trace := by
  simp [traceRight, Matrix.trace, Fintype.sum_prod_type]

theorem trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α α ℂ) (e : β ≃ α) :
    (X.submatrix e e).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem traceRight_psd {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix (α × β) (α × β) ℂ) (hX : X.PosSemidef) : (traceRight X).PosSemidef := by
  have e : traceRight X = ∑ h : β, (Matrix.of fun (p : α × β) (x : α) =>
      if p = (x, h) then (1 : ℂ) else 0)ᴴ * X * (Matrix.of fun (p : α × β) (x : α) =>
      if p = (x, h) then (1 : ℂ) else 0) := by
    ext x y
    simp only [traceRight, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.sum_eq_single (y, h)]
    · rw [Finset.sum_eq_single (x, h)] <;> simp (config := { contextual := true })
    · intro p _ hp; simp [hp]
    · simp
  rw [e]
  exact Matrix.posSemidef_sum _ (fun h _ => hX.conjTranspose_mul_mul_same _)

theorem trace_pure_re {ι : Type*} [Fintype ι] (y : EuclideanSpace ℂ ι) :
    (pureDensity y).trace.re = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem normalize_smul_pos {ι : Type*} [Fintype ι] (c : ℝ) (hc : 0 < c) (x : EuclideanSpace ℂ ι) :
    normalize (((c : ℝ) : ℂ) • x) = normalize x := by
  simp only [normalize, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · congr 1
    rw [← Complex.ofReal_mul]; congr 1; field_simp

/-! ### Query count -/

theorem stepW_knU (wt : Fin 2 → ℕ) (G : Matrix (Xp a n w) (Xp a n w) ℂ) : stepW wt (knU G) = 0 := by
  unfold knU; split <;> rfl

theorem totalW_append {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I] (wt : Fin r → ℕ)
    (l1 l2 : List (Block J ctl I)) : totalW wt (l1 ++ l2) = totalW wt l1 + totalW wt l2 := by
  simp [totalW]

theorem cW_weight (hn : 0 < n) (t : ℝ) :
    ((cWsteps hn t : List (Step a n w)).map (stepW fun _ => 1)).sum = 6 := by
  have h1 : ∀ adj, stepW (fun _ => 1) (cqO0 adj : Step a n w) = 1 := fun _ => rfl
  have h2 : ∀ adj, stepW (fun _ => 1) (qO1 hn adj : Step a n w) = 1 := fun _ => rfl
  simp only [cWsteps, UtSteps, UtdSteps, gK, gC, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, stepW_knU, h1, h2]
  norm_num

theorem had_weight (hn : 0 < n) (t : ℝ) (q : ℕ) :
    totalW (fun _ => 1) [(hadBlock hn t q : BlockT a n w)] = 6 * 2 ^ q := by
  simp only [totalW, hadBlock, hadSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.map_append, List.sum_append, stepW_knU, List.map_flatten, List.sum_flatten, List.map_replicate,
    List.sum_replicate, cW_weight, smul_eq_mul]
  ring

theorem filter_weight (hn : 0 < n) (t : ℝ) (r : ℕ) :
    totalW (fun _ => 1) (filterBlocks hn t r : List (BlockT a n w)) + 6 ≤ 6 * 2 ^ r := by
  have hp : totalW (fun _ => 1) [(pBlock : BlockT a n w)] = 0 := by simp [totalW, pBlock]
  induction r with
  | zero => simp [filterBlocks, hp]
  | succ r ih =>
    simp only [filterBlocks, List.range_succ, List.map_append, totalW_append] at ih ⊢
    rw [List.map_singleton, had_weight] at *
    rw [pow_succ]; omega

theorem total_weight (hn : 0 < n) (kap : ℝ) (R : ℕ) :
    totalW (fun _ => 1) (allBlocks hn kap R : List (BlockT a n w)) ≤
      1 + 6 * ((schedule kap R).map fun p => 2 ^ p.2).sum := by
  have hi : totalW (fun _ => 1) [(initBlock hn : BlockT a n w)] = 1 := by
    simp [totalW, initBlock, stepW, qO1]
  have hf : totalW (fun _ => 1) [(finBlock : BlockT a n w)] = 0 := by simp [totalW, finBlock]
  have hm : ∀ s : List (ℝ × ℕ), totalW (fun _ => 1)
      (s.flatMap fun p => (filterBlocks hn p.1 p.2 : List (BlockT a n w))) ≤
      6 * (s.map fun p => 2 ^ p.2).sum := by
    intro s
    induction s with
    | nil => simp [totalW]
    | cons p s ih =>
      rw [List.flatMap_cons, totalW_append, List.map_cons, List.sum_cons]
      have := filter_weight (a := a) (w := w) hn p.1 p.2
      omega
  rw [allBlocks, totalW_append, totalW_append, hi, hf]
  have := hm (schedule kap R)
  omega

/-! ### Output state -/

/-- The postselected garbage/ancilla state on the work register. -/
def phiZ (g : Qubits w → ℂ) (z : Z3 a n w) : ℂ :=
  if z.1 = false ∧ z.2.1 = (true, false) ∧ z.2.2.1 = zq a ∧ z.2.2.2.1 = zq (ccn n) then g z.2.2.2.2
  else 0

theorem phiZ_norm (g : Qubits w → ℂ) (hg1 : star g ⬝ᵥ g = 1) :
    ∑ j : Fin (workN a n w), phiZ g ((Fintype.equivFin (Z3 a n w)).symm j) *
      star (phiZ g ((Fintype.equivFin (Z3 a n w)).symm j)) = 1 := by
  refine (Fintype.sum_equiv (Fintype.equivFin (Z3 a n w)).symm _
    (fun z => phiZ g z * star (phiZ g z)) (fun _ => rfl)).trans ?_
  simp only [Fintype.sum_prod_type, phiZ, ite_and]
  have hm : ∀ (c : Prop) [Decidable c] (A : ℂ), (if c then A else 0) * star (if c then A else 0) =
      if c then A * star A else 0 := by
    intro c _ A; split_ifs <;> simp
  simp only [Fintype.sum_bool, hm, Prod.mk.injEq]
  simp only [Bool.true_eq_false, Bool.false_eq_true, and_true, and_false, true_and, ite_true, ite_false,
    Finset.sum_const_zero, add_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ]
  rw [Finset.sum_eq_single (zq a) (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single (zq (ccn n)) (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  rw [← hg1]
  simp only [dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl (fun x _ => mul_comm (g x) (star (g x)))

theorem psi_out (g : Qubits w → ℂ) (v : Bool × Fin n → ℂ) (s : Fin n) (j : Fin (workN a n w)) :
    toFinVec (tens (k0 (Emb a n (ccn n) *ᵥ fun p => if p.1 then v p else 0)) g)
        ((outLayout a n w).symm (s, j)) =
      v (true, s) * phiZ g ((Fintype.equivFin (Z3 a n w)).symm j) := by
  have hΦ : Φ a n w ((outLayout a n w).symm (s, j)) =
      (eOut a n w).symm (s, (Fintype.equivFin (Z3 a n w)).symm j) := by
    rw [Φ, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
  simp only [toFinVec, hΦ]
  obtain ⟨k, ⟨h, l⟩, A, aux, gw⟩ := (Fintype.equivFin (Z3 a n w)).symm j
  simp only [eOut, Equiv.coe_fn_symm_mk, tens, k0, Emb_mulVec, phiZ]
  cases k <;> cases h <;> cases l <;> by_cases hA : A = zq a <;> by_cases hx : aux = zq (ccn n) <;>
    simp [hA, hx]

theorem traceRight_pure_prod {α β : Type*} [Fintype α] [Fintype β] (Y : α → ℂ) (φ : β → ℂ)
    (hφ : ∑ j, φ j * star (φ j) = 1) :
    traceRight (pureDensity (WithLp.toLp 2 (fun p : α × β => Y p.1 * φ p.2) : EuclideanSpace ℂ (α × β))) =
      pureDensity (WithLp.toLp 2 Y : EuclideanSpace ℂ α) := by
  ext s s'
  simp only [traceRight, pureDensity, Matrix.of_apply]
  have : ∀ j, Y s * φ j * (starRingEnd ℂ) (Y s' * φ j) = Y s * (starRingEnd ℂ) (Y s') * (φ j * star (φ j)) := by
    intro j; simp [map_mul, Complex.star_def]; ring
  simp only [this, ← Finset.mul_sum, hφ, mul_one]

end QLST6

end

-- ===== Final =====

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

noncomputable section

namespace QLST6

open QAlgorithms QAlgorithms.OptimalQLSPPaper Matrix

theorem mact_le_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    ‖mact A v‖ ≤ specNorm A * ‖v‖ := Matrix.l2_opNorm_mulVec A v

theorem specNorm_herm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : specNorm Aᴴ = specNorm A :=
  Matrix.l2_opNorm_conjTranspose A

theorem mact_mul' {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    mact (A * B) v = mact A (mact B v) := by
  simp [mact, Matrix.mulVec_mulVec]

theorem lower_of_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M) (kap : ℝ)
    (hk : specNorm M⁻¹ ≤ kap) (w : EuclideanSpace ℂ (Fin n)) : ‖w‖ ≤ kap * ‖mact M w‖ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have e : mact (M⁻¹ * M) w = w := by rw [Matrix.nonsing_inv_mul M hdet]; simp [mact]
  calc ‖w‖ = ‖mact M⁻¹ (mact M w)‖ := by rw [← mact_mul', e]
    _ ≤ specNorm M⁻¹ * ‖mact M w‖ := mact_le_spec _ _
    _ ≤ kap * ‖mact M w‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)

theorem smul_pure {ι : Type*} [Fintype ι] (y : EuclideanSpace ℂ ι) (hy : y ≠ 0) :
    ((‖y‖ ^ 2 : ℝ) : ℂ)⁻¹ • pureDensity y = pureDensity (normalize y) := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  ext i j
  simp only [pureDensity, normalize, Matrix.smul_apply, Matrix.of_apply, PiLp.smul_apply,
    smul_eq_mul, map_mul, Complex.conj_ofReal]
  push_cast
  field_simp

end QLST6

open QAlgorithms QAlgorithms.OptimalQLSPPaper QLST6 in

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n a w : ℕ) (hn : 0 < n) (kappa eps : ℝ), 1 ≤ kappa → 0 < eps → eps < 1 →
      ∃ (I work : ℕ) (layout : Fin I ≃ Fin n × Fin work) (start : EuclideanSpace ℂ (Fin I))
        (_ : IsState start)
        (P : RetainedOracle.QueryProgram (BlockQLSPRegs a n w) (fun _ => true) (Fin I)),
        ∀ (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M), specNorm M ≤ 1 → specNorm M⁻¹ ≤ kappa →
        ∀ (bvec : EuclideanSpace ℂ (Fin n)) (hb : bvec ≠ 0)
          (O : (k : Fin 2) → Matrix (BlockQLSPRegs a n w k) (BlockQLSPRegs a n w k) ℂ),
          IsBlockEncoding (zeroAnc a) (O 0) 1 0 M →
          LinearSystemAccess.IsWorkspaceStatePrep bvec (O 1) →
            OptimalQLSP.IsTraceHeraldedSolution hn M hM bvec hb
              (RetainedOracle.retainedOutput layout P O (pureDensity start) true)
              (RetainedOracle.retainedOutput layout P O (pureDensity start) false) eps ∧
            (RetainedOracle.worstCaseQueries P O (fun _ => 1) (pureDensity start) : ℝ) ≤
              C * kappa * Real.log (2 / eps) := by
  refine ⟨4000000, by norm_num, ?_⟩
  intro n a w hn kappa eps hk he0 he1
  refine ⟨IN a n w, workN a n w, outLayout a n w, startVec a w hn, startVec_norm hn,
    theProg hn kappa (⌈Real.logb 2 (2 / eps)⌉₊), ?_⟩
  intro M hM hM1 hMk bvec hb O hBE hSP
  set R := ⌈Real.logb 2 (2 / eps)⌉₊ with hRdef
  obtain ⟨_, _, hO1mem, g, hgs, hg⟩ := hSP
  have hO0mem : (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) ∈ Matrix.unitaryGroup _ ℂ := hBE.1
  have hO1 : (O 1 : Matrix (Qubits (ccn n + w)) (Qubits (ccn n + w)) ℂ)ᴴ * O 1 = 1 := by
    exact Matrix.mem_unitaryGroup_iff'.mp hO1mem
  have hOall : ∀ k, (O k)ᴴ * O k = 1 := by
    intro k; fin_cases k
    · exact Matrix.mem_unitaryGroup_iff'.mp hBE.1
    · exact hO1
  have hg1 : star (WithLp.ofLp g) ⬝ᵥ WithLp.ofLp g = 1 := by
    have h := hgs
    rw [IsState, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simp only [dotProduct, Pi.star_apply]
    have : ∀ x, star (g x) * g x = ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
      intro x; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [this, ← Complex.ofReal_sum, h, Complex.ofReal_one]
  have hMent : ∀ s s', (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) (zq a, s) (zq a, s') = M s s' := by
    have h := hBE.2
    unfold specNorm at h
    have h0 := (@norm_le_zero_iff _ Matrix.instL2OpNormedAddCommGroup.toNormedAddGroup _).mp h
    intro s s'
    have := congrFun (congrFun h0 s) s'
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Complex.ofReal_one, one_smul,
      Matrix.zero_apply, sub_eq_zero] at this
    exact this
  -- logical part
  set bh := normalizedVec bvec with hbh_def
  have hbh : ‖bh‖ = 1 := by
    simp only [hbh_def, normalizedVec, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hb)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]
  have hM1' : ∀ v, ‖mact M v‖ ≤ ‖v‖ := fun v =>
    (mact_le_spec M v).trans (by simpa using mul_le_mul_of_nonneg_right hM1 (norm_nonneg v))
  have hMinv := lower_of_inv M hM kappa hMk
  have hMinvH : ∀ v, ‖v‖ ≤ kappa * ‖mact Mᴴ v‖ := by
    have hMH : IsUnit Mᴴ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
      exact ((Matrix.isUnit_iff_isUnit_det M).mp hM).star
    refine lower_of_inv Mᴴ hMH kappa ?_
    rw [← Matrix.conjTranspose_nonsing_inv, specNorm_herm]; exact hMk
  have hL := logical_main hn M kappa hk hM1' hMinv hMinvH bh hbh (Emb a n (ccn n)) Emb_one
    (fun t => Ut (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) t)
    (fun t h0 h1 => Ut_mem _ hO0mem t h0 h1)
    (fun t h0 h1 => Emb_Ut_Emb _ hO0mem M hMent t h0 h1) R
  set vf := runFilters (Emb a n (ccn n))
    (fun t => Ut (ccn n) (O 0 : Matrix (Qubits a × Fin n) (Qubits a × Fin n) ℂ) t) (betaVec bh)
    (schedule kappa R) (betaVec bh) with hvf
  have hbh0 : bh ≠ 0 := by intro h; rw [h, norm_zero] at hbh; norm_num at hbh
  rw [pathSol_zero M hM bh hbh0] at hL
  set sol := QLST6.normalize (mact M⁻¹ bh) with hsol_def
  -- final state
  have hfs : blocksKraus O (allBlocks hn kappa R) *ᵥ WithLp.ofLp (startVec a w hn) =
      toFinVec (tens (k0 (Emb a n (ccn n) *ᵥ fun p => if p.1 then vf p else 0)) (WithLp.ofLp g)) := by
    rw [allBlocks, blocksKraus_append, blocksKraus_append, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, init_block hn O bvec g hg,
      sched_blocks hn O hO0mem hO1 bvec g hg1 hg _ (schedule_mem kappa R), fin_block]
  have hsucc : RetainedOracle.retainedOutput (outLayout a n w) (theProg hn kappa R) O
      (pureDensity (startVec a w hn)) true =
      pureDensity (WithLp.toLp 2 fun s => vf (true, s) : EuclideanSpace ℂ (Fin n)) := by
    show traceRight ((flagSum O (blockProg (allBlocks hn kappa R)) _ true).submatrix _ _) = _
    rw [flagSum_true, conj_pure, hfs]
    have e : (pureDensity (WithLp.toLp 2 (toFinVec (tens (k0 (Emb a n (ccn n) *ᵥ
        fun p => if p.1 then vf p else 0)) (WithLp.ofLp g))) :
          EuclideanSpace ℂ (Fin (IN a n w)))).submatrix (outLayout a n w).symm (outLayout a n w).symm =
        pureDensity (WithLp.toLp 2 (fun p : Fin n × Fin (workN a n w) =>
          vf (true, p.1) * phiZ (WithLp.ofLp g) ((Fintype.equivFin (Z3 a n w)).symm p.2)) :
            EuclideanSpace ℂ (Fin n × Fin (workN a n w))) := by
      ext ⟨s, j⟩ ⟨s', j'⟩
      simp only [pureDensity, Matrix.submatrix_apply, Matrix.of_apply]
      rw [psi_out, psi_out]
    rw [e]
    exact traceRight_pure_prod (fun s => vf (true, s))
      (fun j => phiZ (WithLp.ofLp g) ((Fintype.equivFin (Z3 a n w)).symm j)) (phiZ_norm _ hg1)
  set Y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun s => vf (true, s) with hY
  have hsolnorm : ‖sol‖ = 1 := by
    have hne : mact M⁻¹ bh ≠ 0 := by
      intro h0
      have := hMinv bh
      have hm : mact M (mact M⁻¹ bh) = bh := by
        rw [← mact_mul', Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]
        simp [mact]
      rw [h0] at hm
      apply hbh0; rw [← hm]; simp [mact]
    simp only [hsol_def, QLST6.normalize, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hfm := final_math sol hsolnorm vf R eps he0 (R_spec eps he0 he1) hL.2.1 hL.2.2
  have hYne : Y ≠ 0 := by
    intro h0; have := hfm.1; rw [← hY, h0, norm_zero] at this; norm_num at this
  have hlss : linearSystemSolution hn M hM bvec hb = sol := by
    show normalizedVec (act M⁻¹ bvec) = QLST6.normalize (mact M⁻¹ (normalizedVec bvec))
    have : mact M⁻¹ (normalizedVec bvec) = ((‖bvec‖⁻¹ : ℝ) : ℂ) • act M⁻¹ bvec := by
      simp [mact, act, normalizedVec, Matrix.mulVec_smul]
    rw [this, normalize_smul_pos _ (inv_pos.mpr (norm_pos_iff.mpr hb))]
    rfl
  refine ⟨⟨?_, ?_, ?_, he0.le, ?_, ?_⟩, ?_⟩
  · rw [hsucc]; exact pureDensity_posSemidef _
  · show (traceRight ((flagSum O (blockProg (allBlocks hn kappa R)) _ false).submatrix _ _)).PosSemidef
    exact traceRight_psd _ ((flagSum_psd O _ _ (pureDensity_posSemidef _) false).submatrix _)
  · show (traceRight ((flagSum O (blockProg (allBlocks hn kappa R)) _ true).submatrix _ _)).trace.re +
      (traceRight ((flagSum O (blockProg (allBlocks hn kappa R)) _ false).submatrix _ _)).trace.re = 1
    rw [trace_traceRight, trace_traceRight, trace_submatrix_equiv, trace_submatrix_equiv,
      ← Complex.add_re, ← Matrix.trace_add,
      flagSum_trace O _ (fun b _ => circ_unit O hOall b.steps), trace_pure_re, startVec_norm]
    norm_num
  · rw [hsucc, trace_pure_re]; exact hfm.1
  · rw [hsucc, trace_pure_re, smul_pure Y hYne, hlss]
    exact (traceNorm_outer_sub (QLST6.normalize Y) sol
      (by simp only [QLST6.normalize, norm_smul, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hYne)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hYne)]) hsolnorm).trans hfm.2
  · have h1 := worstCase_le O (fun _ => 1) (allBlocks hn kappa R) (pureDensity (startVec a w hn))
    have h2 := total_weight (a := a) (w := w) hn kappa R
    have h3 := schedule_cost kappa hk R
    have h4 := cost_arith kappa eps hk he0 he1
    have h12 : (RetainedOracle.worstCaseQueries (theProg hn kappa R) O (fun _ => 1)
        (pureDensity (startVec a w hn)) : ℝ) ≤
        1 + 6 * (((schedule kappa R).map fun p => 2 ^ p.2).sum : ℕ) := by
      exact_mod_cast h1.trans h2
    have hcast : ((((schedule kappa R).map fun p => 2 ^ p.2).sum : ℕ) : ℝ) =
        (((schedule kappa R).map fun p => 2 ^ p.2).sum : ℝ) := by
      rw [Nat.cast_list_sum, List.map_map]; congr 1; apply List.map_congr_left; intro p _; simp
    rw [hcast] at h12
    linarith

