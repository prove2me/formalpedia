-- Prove2me | solution 1 for CityQOTP.pqc_iff_one_design
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:34:43.93881+00:00
-- url     : https://prove2.me/submissions/9fa26fd5-8f3f-428f-abd7-1f541abbe327

import Mathlib
import Definitions.hex_fa.hex_16.Def_CityQOTP

open scoped BigOperators Matrix ComplexOrder

namespace QOTPLib

open CityQOTP

/-! ## Linearity: density matrices span all operators -/

/-- `PQC.enc` as a linear map. -/
noncomputable def encLin {A : Type} [Fintype A] (P : PQC A) :
    Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun := P.enc
  map_add' M N := by
    simp [PQC.enc, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [PQC.enc, Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]

theorem lin_rank_one {A : Type} [Fintype A] [DecidableEq A]
    (g : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) (h : ∀ ρ, IsState ρ → g ρ = 0) (v : A → ℂ) :
    g (Matrix.vecMulVec v (star v)) = 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  set t : ℝ := ∑ i, Complex.normSq (v i) with ht
  have htr : (Matrix.vecMulVec v (star v)).trace = (t : ℂ) := by
    rw [Matrix.trace_vecMulVec, dotProduct, ht]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj]
  have htpos : 0 < t := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv (funext hc)
    have h1 : 0 < Complex.normSq (v i) := Complex.normSq_pos.mpr hi
    have h2 : Complex.normSq (v i) ≤ t :=
      Finset.single_le_sum (f := fun i => Complex.normSq (v i))
        (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    linarith
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
  have hstate : IsState ((t : ℂ)⁻¹ • Matrix.vecMulVec v (star v)) := by
    refine ⟨(Matrix.posSemidef_vecMulVec_self_star v).smul ?_, ?_⟩
    · have : (0 : ℝ) ≤ t⁻¹ := inv_nonneg.mpr htpos.le
      have h2 : ((0 : ℝ) : ℂ) ≤ ((t⁻¹ : ℝ) : ℂ) := by exact_mod_cast this
      simpa using h2
    · rw [Matrix.trace_smul, htr, smul_eq_mul, inv_mul_cancel₀ htne]
  have h0 := h _ hstate
  rw [map_smul] at h0
  have := congrArg (fun X => (t : ℂ) • X) h0
  simpa [smul_smul, htne] using this

theorem lin_vecMulVec {A : Type} [Fintype A] [DecidableEq A]
    (g : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) (h : ∀ ρ, IsState ρ → g ρ = 0) (u w : A → ℂ) :
    g (Matrix.vecMulVec u (star w)) = 0 := by
  have h1 := lin_rank_one g h (u + w)
  have h2 := lin_rank_one g h (u + Complex.I • w)
  have hu := lin_rank_one g h u
  have hw := lin_rank_one g h w
  simp only [star_add, star_smul, Matrix.add_vecMulVec, Matrix.vecMulVec_add,
    Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, map_add, map_smul, hu, hw, smul_zero,
    add_zero, zero_add] at h1 h2
  ext i j
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    Complex.star_def, Complex.conj_I] at e1 e2
  rw [Matrix.zero_apply]
  linear_combination (Complex.I / 2) * e2 + (1 / 2) * e1 +
    ((g (Matrix.vecMulVec u (star w)) i j - g (Matrix.vecMulVec w (star u)) i j) / 2) *
      Complex.I_sq

theorem lin_zero_of_states {A : Type} [Fintype A] [DecidableEq A]
    (g : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) (h : ∀ ρ, IsState ρ → g ρ = 0) (M : Matrix A A ℂ) :
    g M = 0 := by
  have hs : ∀ x y, g (Matrix.single x y (1 : ℂ)) = 0 := by
    intro x y
    have := lin_vecMulVec g h (Pi.single x 1) (Pi.single y 1)
    rw [Matrix.single_eq_single_vecMulVec_single]
    have e : star (Pi.single y (1 : ℂ) : A → ℂ) = Pi.single y 1 := by
      ext i; by_cases hi : i = y <;> simp [Pi.single_apply, hi]
    rwa [e] at this
  rw [Matrix.matrix_eq_sum_single M, map_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun y _ => ?_
  have e : Matrix.single x y (M x y) = M x y • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single]; simp
  rw [e, map_smul, hs, smul_zero]

/-- A perfectly private channel acts as `M ↦ tr M • ρ₀` on all operators. -/
theorem enc_eq_trace_smul {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (ρ₀ : Matrix A A ℂ) (hpriv : P.IsPrivate ρ₀) (M : Matrix A A ℂ) :
    P.enc M = M.trace • ρ₀ := by
  have := lin_zero_of_states
    (encLin P - (Matrix.traceLinearMap A ℂ ℂ).smulRight ρ₀) (fun ρ hρ => by
      have h1 : P.enc ρ = ρ₀ := hpriv ρ hρ
      simp [encLin, h1, hρ.2]) M
  simpa [encLin, sub_eq_zero] using this

/-! ## Blocks of an operator on `A ⊗ R` -/

def blk {A R : Type*} (M : Matrix (A × R) (A × R) ℂ) (r r' : R) : Matrix A A ℂ :=
  fun a b => M (a, r) (b, r')

theorem tensL_conj_apply {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (U V : Matrix A A ℂ) (M : Matrix (A × R) (A × R) ℂ) (x y : A) (r r' : R) :
    (tensL U * M * (tensL V)ᴴ : Matrix (A × R) (A × R) ℂ) (x, r) (y, r') =
      (U * blk M r r' * Vᴴ) x y := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, tensL, Matrix.conjTranspose_apply, blk,
    apply_ite, Finset.sum_ite_eq]

theorem encL_apply {A : Type} [Fintype A] (P : PQC A) (R : Type) [Fintype R] [DecidableEq R]
    (M : Matrix (A × R) (A × R) ℂ) (x y : A) (r r' : R) :
    P.encL R M (x, r) (y, r') = P.enc (blk M r r') x y := by
  simp only [PQC.encL, PQC.enc, Matrix.sum_apply, Matrix.smul_apply, tensL_conj_apply]

theorem side_info {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (ρ₀ : Matrix A A ℂ) (hpriv : P.IsPrivate ρ₀)
    (R : Type) [Fintype R] [DecidableEq R] (M : Matrix (A × R) (A × R) ℂ) :
    P.encL R M = tens ρ₀ (ptrA M) := by
  ext ⟨x, r⟩ ⟨y, r'⟩
  rw [encL_apply, enc_eq_trace_smul P ρ₀ hpriv]
  simp [tens, ptrA, blk, Matrix.trace, mul_comm]

/-! ## The output is maximally mixed -/

theorem enc_one {A : Type} [Fintype A] [DecidableEq A] (P : PQC A) (hP : P.IsValid) :
    P.enc 1 = 1 := by
  obtain ⟨-, hsum, hU⟩ := hP
  have h1 : ∀ k, P.U k * 1 * (P.U k)ᴴ = 1 := fun k => by
    rw [Matrix.mul_one]; exact mul_eq_one_comm.mp (hU k)
  simp only [PQC.enc, h1, ← Finset.sum_smul]
  have : (∑ k, (P.p k : ℂ)) = 1 := by exact_mod_cast hsum
  rw [this, one_smul]

theorem output_mixed {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (hP : P.IsValid) (ρ₀ : Matrix A A ℂ) (hpriv : P.IsPrivate ρ₀) :
    ρ₀ = ((Fintype.card A : ℂ))⁻¹ • (1 : Matrix A A ℂ) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact Subsingleton.elim _ _
  have h := enc_eq_trace_smul P ρ₀ hpriv 1
  rw [enc_one P hP, Matrix.trace_one] at h
  have hc : (Fintype.card A : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem one_design {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (hP : P.IsValid) (ρ₀ : Matrix A A ℂ) (hpriv : P.IsPrivate ρ₀) (M : Matrix A A ℂ) :
    P.enc M = (M.trace / (Fintype.card A : ℂ)) • (1 : Matrix A A ℂ) := by
  have h := enc_eq_trace_smul P ρ₀ hpriv M
  rw [h, output_mixed P hP ρ₀ hpriv, smul_smul, div_eq_mul_inv]

/-! ## Key lower bounds -/

theorem key_identity {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (hP : P.IsValid) (ρ₀ : Matrix A A ℂ) (hpriv : P.IsPrivate ρ₀) (q q' : A × A) :
    ∑ k, (P.p k : ℂ) * (P.U k q.1 q.2 * star (P.U k q'.1 q'.2)) =
      if q = q' then ((Fintype.card A : ℂ))⁻¹ else 0 := by
  obtain ⟨x, r⟩ := q
  obtain ⟨y, r'⟩ := q'
  have h := congrFun (congrFun (one_design P hP ρ₀ hpriv (Matrix.single r r' 1)) x) y
  have e : ∀ k, (P.U k * Matrix.single r r' (1 : ℂ) * (P.U k)ᴴ) x y
      = P.U k x r * star (P.U k y r') := by
    intro k
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
      Finset.sum_ite_eq, ite_mul]
  simp only [PQC.enc, Matrix.sum_apply, Matrix.smul_apply, e, smul_eq_mul] at h
  rw [h]
  by_cases hr : r = r' <;> by_cases hx : x = y <;>
    simp [Matrix.trace, Matrix.single_apply, Matrix.one_apply, hr, hx]

theorem frob_self {A : Type} [Fintype A] [DecidableEq A] (U : Matrix A A ℂ)
    (hU : Uᴴ * U = 1) : ∑ q : A × A, star (U q.1 q.2) * U q.1 q.2 = (Fintype.card A : ℂ) := by
  have h := congrArg Matrix.trace hU
  rw [Matrix.trace_one] at h
  rw [← h, Fintype.sum_prod_type_right]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem prob_bound {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (hP : P.IsValid) (ρ₀ : Matrix A A ℂ) (hpriv : P.IsPrivate ρ₀) (j : P.K) :
    P.p j * (Fintype.card A : ℝ) ^ 2 ≤ 1 := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp
  have hc : (Fintype.card A : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  set t : P.K → ℂ := fun k => ∑ q : A × A, star (P.U j q.1 q.2) * P.U k q.1 q.2 with ht
  have hmain : ∑ k, (P.p k : ℂ) * (t k * star (t k)) = 1 := by
    have e1 : ∀ k, (P.p k : ℂ) * (t k * star (t k)) =
        ∑ q : A × A, ∑ q' : A × A, star (P.U j q.1 q.2) * P.U j q'.1 q'.2 *
          ((P.p k : ℂ) * (P.U k q.1 q.2 * star (P.U k q'.1 q'.2))) := by
      intro k
      rw [show t k = ∑ q : A × A, star (P.U j q.1 q.2) * P.U k q.1 q.2 from rfl, star_sum,
        Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [star_mul', star_star]
      ring
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ q : A × A, ∑ k, ∑ q' : A × A, star (P.U j q.1 q.2) * P.U j q'.1 q'.2 *
          ((P.p k : ℂ) * (P.U k q.1 q.2 * star (P.U k q'.1 q'.2)))
        = star (P.U j q.1 q.2) * P.U j q.1 q.2 * ((Fintype.card A : ℂ))⁻¹ := by
      intro q
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, key_identity P hP ρ₀ hpriv]
      simp
    simp only [e2, ← Finset.sum_mul]
    rw [frob_self _ (hP.2.2 j), mul_inv_cancel₀ hc]
  have htj : t j = (Fintype.card A : ℂ) := frob_self _ (hP.2.2 j)
  have hreal : ∑ k, P.p k * Complex.normSq (t k) = 1 := by
    have : ∀ k, (P.p k : ℂ) * (t k * star (t k)) = ((P.p k * Complex.normSq (t k) : ℝ) : ℂ) := by
      intro k
      rw [Complex.star_def, Complex.mul_conj]; push_cast; ring
    simp only [this] at hmain
    exact_mod_cast hmain
  have hle : P.p j * Complex.normSq (t j) ≤ ∑ k, P.p k * Complex.normSq (t k) :=
    Finset.single_le_sum (f := fun k => P.p k * Complex.normSq (t k))
      (fun k _ => mul_nonneg (hP.1 k) (Complex.normSq_nonneg _)) (Finset.mem_univ j)
  rw [hreal, htj] at hle
  have : Complex.normSq (Fintype.card A : ℂ) = (Fintype.card A : ℝ) ^ 2 := by
    rw [Complex.normSq_natCast]; ring
  rwa [this] at hle

theorem key_count {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (hP : P.IsValid) (ρ₀ : Matrix A A ℂ) (hpriv : P.IsPrivate ρ₀) :
    Fintype.card A ^ 2 ≤ Set.ncard {k : P.K | 0 < P.p k} := by
  classical
  rcases isEmpty_or_nonempty A with hA | hA
  · simp
  have hd : (0 : ℝ) < (Fintype.card A : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    positivity
  have hcard : Set.ncard {k : P.K | 0 < P.p k} =
      (Finset.univ.filter fun k => 0 < P.p k).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext k; simp
  rw [hcard]
  have h1 : ∑ k ∈ Finset.univ.filter (fun k => 0 < P.p k), P.p k = 1 := by
    rw [Finset.sum_filter_of_ne]
    · exact hP.2.1
    · intro k _ hk; exact lt_of_le_of_ne (hP.1 k) (Ne.symm hk)
  have h2 : ∑ k ∈ Finset.univ.filter (fun k => 0 < P.p k), P.p k ≤
      ∑ _k ∈ Finset.univ.filter (fun k => 0 < P.p k), ((Fintype.card A : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum fun k _ => by
      rw [← one_div, le_div_iff₀ hd]
      exact prob_bound P hP ρ₀ hpriv k
  rw [h1, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, le_div_iff₀ hd, one_mul] at h2
  exact_mod_cast h2

theorem entropy_bound {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (hP : P.IsValid) (ρ₀ : Matrix A A ℂ) (hpriv : P.IsPrivate ρ₀) :
    2 * Real.log (Fintype.card A) ≤ ∑ k, Real.negMulLog (P.p k) := by
  classical
  have hle1 : ∀ k, P.p k ≤ 1 := fun k => by
    rw [← hP.2.1]
    exact Finset.single_le_sum (f := P.p) (fun i _ => hP.1 i) (Finset.mem_univ k)
  have key : ∀ k, P.p k * (2 * Real.log (Fintype.card A)) ≤ Real.negMulLog (P.p k) := by
    intro k
    rcases isEmpty_or_nonempty A with hA | hA
    · simpa using Real.negMulLog_nonneg (hP.1 k) (hle1 k)
    rcases (hP.1 k).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    have hb := prob_bound P hP ρ₀ hpriv k
    have hlog : Real.log (P.p k * (Fintype.card A : ℝ) ^ 2) ≤ 0 :=
      Real.log_nonpos (by positivity) hb
    rw [Real.log_mul hpos.ne' (by positivity), Real.log_pow] at hlog
    rw [Real.negMulLog]
    push_cast at hlog
    nlinarith
  calc 2 * Real.log (Fintype.card A)
      = ∑ k, P.p k * (2 * Real.log (Fintype.card A)) := by
        rw [← Finset.sum_mul, hP.2.1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ => key k

/-! ## Pauli operators -/

def chi {n : ℕ} (b u : Fin n → Bool) : ℂ := ∏ i, (if b i && u i then (-1 : ℂ) else 1)

def bxor {n : ℕ} (x a : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (a i)

theorem pauli_apply {n : ℕ} (a b x u : Fin n → Bool) :
    pauli a b x u = if x = bxor u a then chi b u else 0 := by
  have hiff : (∀ i, x i = xor (u i) (a i)) ↔ x = bxor u a := by
    rw [funext_iff]; rfl
  unfold pauli chi
  by_cases h : x = bxor u a
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

theorem bxor_bxor {n : ℕ} (x a : Fin n → Bool) : bxor (bxor x a) a = x := by
  funext i; simp [bxor]

theorem eq_bxor_iff {n : ℕ} (x u a : Fin n → Bool) : x = bxor u a ↔ u = bxor x a := by
  constructor
  · rintro rfl; exact (bxor_bxor u a).symm
  · rintro rfl; exact (bxor_bxor x a).symm

theorem bxor_inj {n : ℕ} (x y a : Fin n → Bool) : bxor x a = bxor y a ↔ x = y := by
  constructor
  · intro h
    have := congrArg (fun z => bxor z a) h
    simpa [bxor_bxor] using this
  · rintro rfl; rfl

theorem bxor_comm {n : ℕ} (x a : Fin n → Bool) : bxor x a = bxor a x := by
  funext i; simp [bxor, Bool.xor_comm]

theorem chi_star {n : ℕ} (b u : Fin n → Bool) : star (chi b u) = chi b u := by
  unfold chi
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem chi_sq {n : ℕ} (b u : Fin n → Bool) : chi b u * chi b u = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs <;> simp

theorem chi_orth {n : ℕ} (u v : Fin n → Bool) :
    ∑ b : Fin n → Bool, chi b u * chi b v = if u = v then (2 : ℂ) ^ n else 0 := by
  have h1 : ∀ b : Fin n → Bool, chi b u * chi b v =
      ∏ i, ((if b i && u i then (-1 : ℂ) else 1) * (if b i && v i then (-1 : ℂ) else 1)) := by
    intro b; unfold chi; rw [← Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum
    (fun (i : Fin n) (c : Bool) =>
      ((if c && u i then (-1 : ℂ) else 1) * (if c && v i then (-1 : ℂ) else 1)))]
  have h2 : ∀ i : Fin n, (∑ c : Bool,
      ((if c && u i then (-1 : ℂ) else 1) * (if c && v i then (-1 : ℂ) else 1)))
      = if u i = v i then (2 : ℂ) else 0 := by
    intro i
    rw [Fintype.sum_bool]
    cases u i <;> cases v i <;> norm_num
  simp only [h2]
  rw [Fintype.prod_ite_zero]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h, if_neg]
    exact fun h' => h (funext h')

theorem pauli_conj_apply {n : ℕ} (a b : Fin n → Bool)
    (N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    (pauli a b * N * (pauli a b)ᴴ) x y =
      N (bxor x a) (bxor y a) * (chi b (bxor x a) * chi b (bxor y a)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauli_apply, eq_bxor_iff x _ a,
    eq_bxor_iff y _ a, apply_ite star, star_zero, chi_star, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem twirl_apply {n : ℕ} (N : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x y : Fin n → Bool) :
    (∑ a : Fin n → Bool, ∑ b : Fin n → Bool, pauli a b * N * (pauli a b)ᴴ) x y =
      if x = y then (2 : ℂ) ^ n * N.trace else 0 := by
  simp only [Matrix.sum_apply, pauli_conj_apply, ← Finset.mul_sum, chi_orth, bxor_inj]
  by_cases h : x = y
  · subst h
    simp only [if_true, ← Finset.sum_mul]
    rw [mul_comm]
    congr 1
    simp only [bxor_comm x]
    exact Equiv.sum_comp (Function.Involutive.toPerm (fun a => bxor a x)
      (fun a => bxor_bxor a x)) (fun z => N z z)
  · simp [h]

theorem twirl {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ((4 : ℂ) ^ n)⁻¹ • ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        pauli a b * M * (pauli a b)ᴴ
      = (M.trace / (2 : ℂ) ^ n) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext x y
  rw [Matrix.smul_apply, twirl_apply, Matrix.smul_apply, Matrix.one_apply]
  have h4 : (4 : ℂ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases h : x = y
  · simp only [h, if_true, smul_eq_mul, h4]
    field_simp
  · simp [h]

theorem twirl_side {n : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (M : Matrix ((Fin n → Bool) × R) ((Fin n → Bool) × R) ℂ) :
    ((4 : ℂ) ^ n)⁻¹ • ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        tensL (pauli a b) * M * (tensL (pauli a b))ᴴ
      = tens (((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (ptrA M) := by
  ext ⟨x, r⟩ ⟨y, r'⟩
  have h := congrFun (congrFun (twirl (blk M r r')) x) y
  simp only [Matrix.smul_apply, Matrix.sum_apply, tensL_conj_apply] at h ⊢
  rw [h]
  simp [tens, ptrA, blk, Matrix.trace, Matrix.one_apply]
  ring

theorem pauli_unitary {n : ℕ} (a b : Fin n → Bool) : (pauli a b)ᴴ * pauli a b = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauli_apply, apply_ite star,
    star_zero, chi_star, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.one_apply, bxor_inj]
  by_cases h : u = v
  · subst h; simp [chi_sq]
  · simp [h, Ne.symm h]

theorem qotp_valid (n : ℕ) : (qotp n).IsValid := by
  refine ⟨fun k => ?_, ?_, fun k => pauli_unitary _ _⟩
  · show (0 : ℝ) ≤ ((4 : ℝ) ^ n)⁻¹
    positivity
  · show ∑ _k : (Fin n → Bool) × (Fin n → Bool), ((4 : ℝ) ^ n)⁻¹ = 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]
    norm_num

theorem qotp_enc {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (qotp n).enc M = (M.trace / (2 : ℂ) ^ n) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [← twirl M]
  show ∑ k : (Fin n → Bool) × (Fin n → Bool),
    ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • (pauli k.1 k.2 * M * (pauli k.1 k.2)ᴴ) = _
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  rfl

end QOTPLib

open CityQOTP in
theorem solution {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (hP : P.IsValid) :
    (∃ ρ₀ : Matrix A A ℂ, P.IsPrivate ρ₀) ↔
      ∀ M : Matrix A A ℂ, P.enc M = (M.trace / (Fintype.card A : ℂ)) • (1 : Matrix A A ℂ) := by
  constructor
  · rintro ⟨ρ₀, hpriv⟩ M
    exact QOTPLib.one_design P hP ρ₀ hpriv M
  · intro h
    refine ⟨((Fintype.card A : ℂ))⁻¹ • (1 : Matrix A A ℂ), fun ρ hρ => ?_⟩
    rw [h ρ, hρ.2, one_div]
