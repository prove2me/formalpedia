-- Prove2me | Definitions.hex_84.hex_56.Def_ZLIPPadding_Padding_Red_E
-- name    : ZLIPPadding_Padding_Red_E
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:27:07.510692+00:00
-- url     : https://prove2.me/theorems/84564b46-3cc6-43d4-b1b3-97f87f4165c8
-- title:
--   Dimension padding (Thm 7.1): probability bounds of the reduction
-- statement:
--   The probabilistic part of the proof of Theorem 7.1: (1) a padding trial succeeds with probability at least $5n/(8N)$ up to the randomizer's total-variation error, so $L$ independent trials fail with probability at most $(1-5n/8N)^L+\beta/2$, and successful outputs are unit vectors of $G$; (2) the dyadic choice $b=\lceil\log_2(2/\delta)\rceil+3$, $u\le32$ with $7\delta/8\le u2^{-b}\le\delta$; (3) the source call cap $\mathrm{vectorTrials}\le\lceil(2N/n)\log(2/\delta)\rceil$; (4) the basis reduction outputs a basis answer with probability at least $1-\beta/2$ (coupon collection over axes); (5) the sampler is conditionally uniform on the $2n$ unit vectors and succeeds with probability at least $1-\delta$.
--
--   **Formalization Note** Supporting library module (definitions together with their proofs), one of five units whose union proves Theorem 7.1 (`ZLIPPadding.Padding.dimension_padding_reduction`) in the platform's bit-machine model.
-- source:
--   S. Jiang, On ZLIP: Combinatorial Structures and Reduction to sqrt(n)-ZSVP, Section 7 (dimension padding), Theorem 7.1 and its proof (Sections 7.1-7.6); this unit is part of the machine-checked proof of the platform theorem ZLIPPadding.Padding.dimension_padding_reduction.

import Definitions.hex_5c.hex_49.Def_ZLIPPadding_Padding_ReductionSpec
section
namespace ZLIPPadding.Padding
open scoped ENNReal
namespace F3
theorem mass_eq_tsum {α : Type} (μ : PMF α) (E : Set α) [DecidablePred (· ∈ E)] :
    mass μ E = ∑' x, if x ∈ E then μ x else 0 := by
  unfold mass; congr 1; funext x; congr
theorem mass_ne_none {α : Type} (ν : PMF (Option α)) :
    mass ν {x | x ≠ none} = 1 - ν none := by
  classical
  rw [mass_eq_tsum]
  have h1 : (∑' x, if x ∈ {x : Option α | x ≠ none} then ν x else 0) + ν none = 1 := by
    have : ∑' x, ν x = 1 := ν.tsum_coe
    rw [← this]
    have h2 : ν none = ∑' x : Option α, if x = none then ν x else 0 := by
      rw [tsum_ite_eq]
    rw [h2, ← ENNReal.tsum_add]
    congr 1; funext x
    by_cases hx : x = none <;> simp [hx]
  have hne : ν none ≠ ⊤ := PMF.apply_ne_top ν none
  rw [← h1, ENNReal.add_sub_cancel_right hne]
theorem success_eq {α : Type} (ν : PMF (Option α)) :
    Success ν = 1 - (ν none).toReal := by
  unfold Success prob
  rw [mass_ne_none, ENNReal.toReal_sub_of_le (PMF.coe_le_one ν none) ENNReal.one_ne_top]
  simp
theorem firstSuccess_none {α : Type} (μ : PMF (Option α)) (t : ℕ) :
    firstSuccess μ t none = μ none ^ t := by
  induction t with
  | zero => simp [firstSuccess]
  | succ t ih =>
    rw [firstSuccess, PMF.bind_apply, tsum_eq_single none]
    · simp [ih, pow_succ, mul_comm]
    · intro x hx
      cases x with
      | none => exact absurd rfl hx
      | some a => simp
theorem firstSuccess_some {α : Type} (μ : PMF (Option α)) (t : ℕ) (a : α)
    (h : firstSuccess μ t (some a) ≠ 0) : μ (some a) ≠ 0 := by
  induction t with
  | zero => simp [firstSuccess] at h
  | succ t ih =>
    rw [firstSuccess, PMF.bind_apply] at h
    obtain ⟨x, hx⟩ : ∃ x, μ x * (match x with | some a => PMF.pure (some a) | none => firstSuccess μ t) (some a) ≠ 0 := by
      by_contra hc; push Not at hc; exact h (ENNReal.tsum_eq_zero.2 hc)
    have hx1 : μ x ≠ 0 := left_ne_zero_of_mul hx
    have hx2 := right_ne_zero_of_mul hx
    cases x with
    | none => exact ih hx2
    | some b =>
      simp only [PMF.pure_apply] at hx2
      by_cases hab : some a = some b
      · cases hab; exact hx1
      · simp [hab] at hx2
theorem rationalTrials_le (n N : ℕ) (β : ℚ) (limit T : ℕ) (hT : T ≤ limit)
    (hp : (1 - (5*n : ℚ)/(8*N))^T ≤ β/2) : rationalTrials n N β limit ≤ T := by
  unfold rationalTrials
  cases h : (List.range (limit+1)).find? (fun t => decide ((1 - (5*n : ℚ)/(8*N))^t ≤ β/2)) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simpa using hp) (h T (by simp; omega))
  | some i =>
    rw [List.find?_range_eq_some] at h
    simp only [Option.getD_some]
    by_contra hlt
    push Not at hlt
    have := h.2.2 T hlt
    simp [hp] at this
theorem rationalTrials_spec (n N : ℕ) (β : ℚ) (limit : ℕ)
    (hp : (1 - (5*n : ℚ)/(8*N))^limit ≤ β/2) :
    (1 - (5*n : ℚ)/(8*N))^(rationalTrials n N β limit) ≤ β/2 := by
  unfold rationalTrials
  cases h : (List.range (limit+1)).find? (fun t => decide ((1 - (5*n : ℚ)/(8*N))^t ≤ β/2)) with
  | none => simpa using hp
  | some i =>
    rw [List.find?_range_eq_some] at h
    simpa using h.1
end F3
open F3 in
theorem prob_dyadic (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) : ∃ u : ℕ,
    let b := ⌈Real.log (2/δ) / Real.log 2⌉₊ + 3
    0 < u ∧ u ≤ 32 ∧ 0 < errorBudget b u ∧ errorBudget b u < 1 ∧
    7*δ/8 ≤ (errorBudget b u : ℝ) ∧ (errorBudget b u : ℝ) ≤ δ := by
  set x := Real.log (2/δ) / Real.log 2 with hxdef
  set c := ⌈x⌉₊ with hc
  have h2δ : 2 < 2/δ := by rw [lt_div_iff₀ hδ0]; nlinarith
  have hx : 0 ≤ x := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  have e : (2:ℝ) ^ x = 2/δ := by
    rw [hxdef, ← Real.logb]; exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have h2c : 2/δ ≤ (2:ℝ)^c := by
    calc 2/δ = (2:ℝ) ^ x := e.symm
      _ ≤ (2:ℝ)^(c:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2:ℝ)^c := Real.rpow_natCast 2 c
  have h2c' : (2:ℝ)^c < 4/δ := by
    calc (2:ℝ)^c = (2:ℝ)^(c:ℝ) := (Real.rpow_natCast 2 c).symm
      _ < (2:ℝ)^(x+1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.ceil_lt_add_one hx)
      _ = 4/δ := by rw [Real.rpow_add (by norm_num), e, Real.rpow_one]; ring
  have hpos : (0:ℝ) < 2^c := by positivity
  have h16 : (16:ℝ) ≤ δ * 2^(c+3) := by
    rw [pow_add]; rw [div_le_iff₀ hδ0] at h2c; nlinarith
  have h32 : δ * 2^(c+3) < 32 := by
    rw [pow_add]; rw [lt_div_iff₀ hδ0] at h2c'; nlinarith
  refine ⟨⌊δ * 2^(c+3)⌋₊, ?_⟩
  intro b
  set u := ⌊δ * 2^(c+3)⌋₊ with hu
  have hu16 : 16 ≤ u := Nat.le_floor (by exact_mod_cast h16)
  have hu32 : u < 32 := (Nat.floor_lt (by positivity)).2 (by exact_mod_cast h32)
  have hfl : (u:ℝ) ≤ δ * 2^(c+3) := Nat.floor_le (by positivity)
  have hfl2 : δ * 2^(c+3) < u + 1 := Nat.lt_floor_add_one _
  have hcast : ((errorBudget b u : ℚ) : ℝ) = (u:ℝ) / 2^(c+3) := by
    simp [errorBudget, b]
  have hp2 : (0:ℝ) < 2^(c+3) := by positivity
  have hle : (errorBudget b u : ℝ) ≤ δ := by
    rw [hcast, div_le_iff₀ hp2]; linarith
  refine ⟨by omega, by omega, ?_, ?_, ?_, hle⟩
  · unfold errorBudget; have : (0:ℚ) < u := by exact_mod_cast (show 0 < u by omega)
    positivity
  · have : (errorBudget b u : ℝ) < 1 := lt_of_le_of_lt hle hδ1
    exact_mod_cast this
  · rw [hcast, le_div_iff₀ hp2]
    have : 16 ≤ δ * 2^(c+3) := h16
    nlinarith
open F3 in
theorem prob_callcap (n N : ℕ) (hn : 0 < n) (hnN : 4*n ≤ N) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (b u : ℕ) (hb : b = ⌈Real.log (2/δ) / Real.log 2⌉₊ + 3)
    (hβ : 7*δ/8 ≤ (errorBudget b u : ℝ)) (hu : u ≤ 32) :
    vectorTrials n N b u ≤ sourceCap n N δ := by
  unfold vectorTrials sourceCap
  set L := Real.log (2/δ) with hL
  set T0 := ⌈(2*(N:ℝ)/(n:ℝ)) * L⌉₊ with hT0
  have h2δ : 2 < 2/δ := by rw [lt_div_iff₀ hδ0]; nlinarith
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hNR : (4:ℝ) * n ≤ N := by exact_mod_cast hnN
  have hNpos : (0:ℝ) < N := by linarith
  apply rationalTrials_le
  · 
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hLc : L ≤ (b:ℝ) := by
      have h1 : L ≤ L / Real.log 2 := by
        rw [le_div_iff₀ (Real.log_pos (by norm_num))]; nlinarith
      have h2 : L / Real.log 2 ≤ (⌈L / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
      rw [hb]; push_cast; linarith
    have hA : 0 ≤ (2*(N:ℝ)/(n:ℝ)) * L := by positivity
    have h1 : (T0:ℝ) < (2*(N:ℝ)/(n:ℝ)) * L + 1 := Nat.ceil_lt_add_one hA
    have h2 : (2*(N:ℝ)/(n:ℝ)) * L ≤ 2 * N * L := by
      have : 2*(N:ℝ)/(n:ℝ) ≤ 2 * N := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact mul_le_mul_of_nonneg_right this hLpos.le
    have h3 : (T0:ℝ) < 8 * N * (b + u + 10) := by
      have : (0:ℝ) ≤ u := by positivity
      nlinarith
    have : T0 < 8 * N * (b + u + 10) := by exact_mod_cast h3
    omega
  · 
    have key : ((1 - (5*n : ℚ)/(8*N))^T0 : ℝ) ≤ (errorBudget b u : ℝ)/2 := by
      push_cast
      set x : ℝ := 5*n/(8*N) with hx
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by rw [hx, div_le_one (by linarith)]; linarith
      have hexp : (1 - x)^T0 ≤ Real.exp (-(x * T0)) := by
        calc (1 - x)^T0 ≤ (Real.exp (-x))^T0 := by
              apply pow_le_pow_left₀ (by linarith)
              have := Real.add_one_le_exp (-x); linarith
          _ = Real.exp (-(x*T0)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hxT : (5/4) * L ≤ x * T0 := by
        have hc : (2*(N:ℝ)/(n:ℝ)) * L ≤ T0 := Nat.le_ceil _
        have : x * ((2*(N:ℝ)/(n:ℝ)) * L) = (5/4) * L := by
          rw [hx]; field_simp; ring
        rw [← this]; exact mul_le_mul_of_nonneg_left hc hx0
      have hexp2 : Real.exp (-(x * T0)) ≤ Real.exp (-((5/4) * L)) := Real.exp_le_exp.2 (by linarith)
      have hsplit : Real.exp (-((5/4) * L)) = Real.exp (-L) * Real.exp (-(L/4)) := by
        rw [← Real.exp_add]; ring_nf
      have heL : Real.exp (-L) = δ/2 := by
        rw [Real.exp_neg, hL, Real.exp_log (by positivity)]; field_simp
      have hq : Real.exp (-(L/4)) ≤ 7/8 := by
        set y := Real.exp (L/4) with hy
        have hy0 : 0 < y := Real.exp_pos _
        have hy4 : y^4 = 2/δ := by
          rw [hy, ← Real.exp_nat_mul]; push_cast; rw [show (4:ℝ) * (L/4) = L by ring, hL,
            Real.exp_log (by positivity)]
        have hy87 : 8/7 ≤ y := by
          by_contra hlt; push Not at hlt
          have : y^4 < (8/7)^4 := by
            apply pow_lt_pow_left₀ hlt hy0.le (by norm_num)
          rw [hy4] at this; norm_num at this; linarith
        rw [Real.exp_neg, ← hy]
        rw [inv_le_comm₀ hy0 (by norm_num)]; linarith
      calc (1 - x)^T0 ≤ Real.exp (-(x * T0)) := hexp
        _ ≤ Real.exp (-((5/4) * L)) := hexp2
        _ = Real.exp (-L) * Real.exp (-(L/4)) := hsplit
        _ ≤ (δ/2) * (7/8) := by rw [heL]; exact mul_le_mul_of_nonneg_left hq (by positivity)
        _ ≤ (errorBudget b u : ℝ)/2 := by linarith
    exact_mod_cast key
end ZLIPPadding.Padding
namespace ZLIPPadding.Padding
open scoped ENNReal
namespace F3
def padM {n : ℕ} (X : ZMat n) (N : ℕ) : ZMat N := fun i j =>
  if hi : i.val < n then (if hj : j.val < n then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0)
  else if i = j then 1 else 0
theorem padGram_eq {n : ℕ} (G : ZMat n) (N : ℕ) : padGram G N = padM G N := rfl
theorem sum_castLE {n N : ℕ} (hnN : n ≤ N) (f : Fin N → ℤ) (hf : ∀ k : Fin N, n ≤ k.val → f k = 0) :
    ∑ k, f k = ∑ k : Fin n, f (Fin.castLE hnN k) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE hnN) (Fin.castLE_injective hnN) _ f ?_ (fun _ => rfl)
  intro k hk
  apply hf
  by_contra h; push Not at h
  exact hk ⟨⟨k.val, h⟩, Fin.ext rfl⟩
theorem padM_mul {n N : ℕ} (hnN : n ≤ N) (X Y : ZMat n) : padM X N * padM Y N = padM (X * Y) N := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < n
  · rw [sum_castLE hnN]
    · by_cases hj : j.val < n
      · simp only [padM, hi, hj, dif_pos, Fin.val_castLE, Fin.is_lt, Matrix.mul_apply]
      · simp only [padM, hi, hj, dif_pos, dif_neg, not_false_eq_true, Fin.val_castLE, Fin.is_lt]
        rw [Finset.sum_eq_zero]
        intro k _
        have : Fin.castLE hnN k ≠ j := by intro h; apply hj; rw [← h]; simp
        simp [this]
    · intro k hk
      simp [padM, hi, show ¬ k.val < n by omega]
  · have : ∀ k, padM X N i k = if i = k then 1 else 0 := by intro k; simp [padM, hi]
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [padM, hi]
theorem padM_one {n N : ℕ} : padM (1 : ZMat n) N = 1 := by
  ext i j
  simp only [padM, Matrix.one_apply]
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · simp [hi, hj, Fin.ext_iff]
    · have : i ≠ j := by intro h; apply hj; rw [← h]; exact hi
      simp [hi, hj, this]
  · simp [hi]
theorem padM_transpose {n N : ℕ} (X : ZMat n) : (padM X N).transpose = padM X.transpose N := by
  ext i j
  simp only [Matrix.transpose_apply, padM]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp [hi, hj]
  · have : j ≠ i := by intro h; apply hj; rw [h]; exact hi
    simp [hi, hj, this]
  · have : i ≠ j := by intro h; apply hi; rw [h]; exact hj
    simp [hi, hj, this]
  · simp [hi, hj, eq_comm]
def permM {N : ℕ} (σ : Equiv.Perm (Fin N)) : ZMat N := fun i j => if j = σ i then 1 else 0
theorem permM_mulVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (y : ZVec N) :
    (permM σ).mulVec y = fun i => y (σ i) := by
  funext i
  simp [Matrix.mulVec, dotProduct, permM]
theorem permM_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) : permM σ * permM τ = permM (τ * σ) := by
  ext i j
  simp only [Matrix.mul_apply, permM, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases h : j = τ (σ i) <;> simp [h]
  · intro b _ hb; simp [hb]
  · simp
theorem permM_one {N : ℕ} : permM (1 : Equiv.Perm (Fin N)) = 1 := by
  ext i j; simp [permM, Matrix.one_apply, eq_comm]
theorem permM_transpose {N : ℕ} (σ : Equiv.Perm (Fin N)) : (permM σ).transpose = permM σ⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, permM]
  congr 1
  apply propext
  constructor
  · intro h; rw [h]; simp
  · intro h; rw [h]; simp
theorem conj_stab {N : ℕ} (W Winv P Pinv : ZMat N) (h1 : W * Winv = 1) (h2 : Winv * W = 1)
    (h3 : P * Pinv = 1) (h4 : Pinv * P = 1) (h5 : P.transpose * P = 1) :
    Stabilizes (W.transpose * W) (Winv * P * W) := by
  have e1 : ∀ X : ZMat N, Winv.transpose * (W.transpose * X) = X := by
    intro X; rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul]
  have e2 : ∀ X : ZMat N, W * (Winv * X) = X := by
    intro X; rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have e2' : ∀ X : ZMat N, Winv * (W * X) = X := by
    intro X; rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have e3 : ∀ X : ZMat N, P.transpose * (P * X) = X := by
    intro X; rw [← Matrix.mul_assoc, h5, Matrix.one_mul]
  have e4 : ∀ X : ZMat N, P * (Pinv * X) = X := by
    intro X; rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  have e5 : ∀ X : ZMat N, Pinv * (P * X) = X := by
    intro X; rw [← Matrix.mul_assoc, h4, Matrix.one_mul]
  refine ⟨⟨Winv * Pinv * W, ?_, ?_⟩, ?_⟩
  · simp only [Matrix.mul_assoc, e2, e4, h2]
  · simp only [Matrix.mul_assoc, e2, e5, h2]
  · simp only [Matrix.transpose_mul, Matrix.mul_assoc, e1, e2, e3]
theorem qnorm_conj {n m : ℕ} (X : Matrix (Fin m) (Fin n) ℤ) (G : ZMat m) (v : ZVec n) :
    qnorm (X.transpose * G * X) v = qnorm G (X.mulVec v) := by
  unfold qnorm
  change v ⬝ᵥ ((X.transpose * G * X).mulVec v) = (X.mulVec v) ⬝ᵥ (G.mulVec (X.mulVec v))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
theorem qnorm_one {n : ℕ} (y : ZVec n) : qnorm (1 : ZMat n) y = ∑ i, y i * y i := by
  simp [qnorm]
theorem qnorm_gram {n : ℕ} (X : ZMat n) (v : ZVec n) :
    qnorm (X.transpose * X) v = ∑ i, (X.mulVec v) i * (X.mulVec v) i := by
  rw [← qnorm_one, ← qnorm_conj, Matrix.mul_one]
theorem mulVec_project {n N : ℕ} (hnN : n ≤ N) (M : ZMat n) (c : ZVec N) (i : Fin n) :
    M.mulVec (project c : ZVec n) i = (padM M N).mulVec c (Fin.castLE hnN i) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_castLE hnN]
  · apply Finset.sum_congr rfl
    intro k _
    have hk : k.val < N := by omega
    simp [padM, project, hk]
    left; rfl
  · intro k hk
    simp [padM, show ¬ k.val < n by omega]
theorem foldl_gcd_dvd (l : List ℕ) (acc : ℕ) :
    l.foldl Nat.gcd acc ∣ acc ∧ ∀ x ∈ l, l.foldl Nat.gcd acc ∣ x := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (Nat.gcd acc x)
    exact ⟨dvd_trans h1 (Nat.gcd_dvd_left _ _), dvd_trans h1 (Nat.gcd_dvd_right _ _), h2⟩
theorem dvd_foldl_gcd (l : List ℕ) (acc d : ℕ) (h : d ∣ acc) (hl : ∀ x ∈ l, d ∣ x) :
    d ∣ l.foldl Nat.gcd acc := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons x l ih =>
    simp only [List.foldl_cons]
    exact ih _ (Nat.dvd_gcd h (hl x (by simp))) (fun y hy => hl y (by simp [hy]))
theorem coordGcd_dvd {n : ℕ} (a : ZVec n) (i : Fin n) : ((coordGcd a : ℕ) : ℤ) ∣ a i := by
  rw [Int.natCast_dvd]
  exact (foldl_gcd_dvd _ 0).2 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
theorem dvd_coordGcd {n : ℕ} (a : ZVec n) (d : ℕ) (h : ∀ i, (d : ℤ) ∣ a i) : d ∣ coordGcd a := by
  apply dvd_foldl_gcd _ 0 d (dvd_zero d)
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact Int.natCast_dvd.1 (h i)
theorem screen_unit {n : ℕ} (G : ZMat n) (a x : ZVec n) (h : screen G a = some x) :
    UnitAnswer G x := by
  unfold screen at h
  split_ifs at h with h1 h2
  cases h; exact h2
theorem screen_isSome {n : ℕ} (M Minv : ZMat n) (h1 : M * Minv = 1) (h2 : Minv * M = 1)
    (a : ZVec n) (i0 : Fin n) (hs : ∀ i, M.mulVec a i ≠ 0 ↔ i = i0) :
    (screen (M.transpose * M) a).isSome := by
  set v := M.mulVec a with hv
  set t := v i0 with ht
  have ht0 : t ≠ 0 := (hs i0).2 rfl
  have hvi : ∀ i, v i = if i = i0 then t else 0 := by
    intro i
    by_cases hi : i = i0
    · simp [hi, ht]
    · have := (hs i).not.2 hi; push Not at this; simp [hi, this]
  have ha : a = Minv.mulVec v := by
    rw [hv, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have haj : ∀ j, a j = t * Minv j i0 := by
    intro j
    rw [ha]
    simp only [Matrix.mulVec, dotProduct, hvi, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have hane : a ≠ 0 := by
    intro h0; apply ht0; rw [ht, hv, h0, Matrix.mulVec_zero]; rfl
  have hg : coordGcd a = t.natAbs := by
    apply Nat.dvd_antisymm
    · have : ((coordGcd a : ℕ) : ℤ) ∣ t := by
        rw [ht, hv]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (coordGcd_dvd a j) _)
      exact Int.natCast_dvd.1 this
    · apply dvd_coordGcd
      intro j; rw [haj j]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd.2 dvd_rfl) _
  have hprim : primitive a = fun j => t.sign * Minv j i0 := by
    funext j
    unfold primitive
    rw [hg, haj j]
    have habs : (t.natAbs : ℤ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.2 ht0
    have : t * Minv j i0 = (t.natAbs : ℤ) * (t.sign * Minv j i0) := by
      conv_lhs => rw [← Int.sign_mul_natAbs t]
      ring
    rw [this, Int.mul_ediv_cancel_left _ habs]
  have hMp : M.mulVec (primitive a) = fun i => if i = i0 then t.sign else 0 := by
    rw [hprim]
    funext i
    have : (M * Minv) i i0 = if i = i0 then 1 else 0 := by rw [h1, Matrix.one_apply]
    rw [Matrix.mul_apply] at this
    simp only [Matrix.mulVec, dotProduct]
    have e : ∑ x, M i x * (t.sign * Minv x i0) = t.sign * ∑ x, M i x * Minv x i0 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [e, this]; split_ifs <;> simp
  have hq : qnorm (M.transpose * M) (primitive a) = 1 := by
    rw [qnorm_gram, hMp]
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rcases lt_or_gt_of_ne ht0 with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
    · rw [Int.sign_eq_one_of_pos h]; norm_num
  unfold screen
  simp [hane, hq]
end F3
end ZLIPPadding.Padding
namespace ZLIPPadding.Padding
namespace F3
open Finset
theorem card_perm_left {N : ℕ} (τ : Equiv.Perm (Fin N)) (P Q : Equiv.Perm (Fin N) → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ σ, P σ ↔ Q (τ * σ)) :
    #(univ.filter P) = #(univ.filter Q) :=
  Finset.card_equiv (Equiv.mulLeft τ) (by intro σ; simp [h σ])
theorem card_fix1_mul {N : ℕ} (i s : Fin N) :
    #(univ.filter fun σ : Equiv.Perm (Fin N) => σ i = s) * N = N.factorial := by
  have hc : ∀ t, #(univ.filter fun σ : Equiv.Perm (Fin N) => σ i = t) =
      #(univ.filter fun σ : Equiv.Perm (Fin N) => σ i = s) := by
    intro t
    apply card_perm_left (Equiv.swap t s)
    intro σ
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff]
  have h1 : #(univ : Finset (Equiv.Perm (Fin N))) =
      ∑ t ∈ (univ : Finset (Fin N)), #(univ.filter fun σ : Equiv.Perm (Fin N) => σ i = t) :=
    Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin N) => σ i) (by intro _ _; simp)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  rw [h1, Finset.sum_congr rfl (fun t _ => hc t), sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm]
theorem card_fix2_mul {N : ℕ} (i i' s s' : Fin N) (hi : i ≠ i') (hs : s ≠ s') :
    #(univ.filter fun σ : Equiv.Perm (Fin N) => σ i = s ∧ σ i' = s') * (N * (N - 1)) =
      N.factorial := by
  have hc : ∀ t t' : Fin N, t ≠ t' → #(univ.filter fun σ : Equiv.Perm (Fin N) => σ i = t ∧ σ i' = t') =
      #(univ.filter fun σ : Equiv.Perm (Fin N) => σ i = s ∧ σ i' = s') := by
    intro t t' ht
    set u := Equiv.swap t s t' with hu
    have hus : u ≠ s := by
      intro h; apply ht
      have : Equiv.swap t s t' = Equiv.swap t s t := by rw [← hu, h, Equiv.swap_apply_left]
      exact ((Equiv.swap t s).injective this).symm
    set τ := Equiv.swap u s' * Equiv.swap t s with hτ
    have hτ1 : τ t = s := by
      simp only [hτ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hus) hs
    have hτ2 : τ t' = s' := by
      simp only [hτ, Equiv.Perm.mul_apply, ← hu, Equiv.swap_apply_left]
    apply card_perm_left τ
    intro σ
    simp only [Equiv.Perm.mul_apply]
    rw [← hτ1, ← hτ2]
    simp [τ.injective.eq_iff]
  have h1 : #(univ : Finset (Equiv.Perm (Fin N))) =
      ∑ p ∈ (univ : Finset (Fin N)).offDiag,
        #(univ.filter fun σ : Equiv.Perm (Fin N) => (σ i, σ i') = p) :=
    Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin N) => (σ i, σ i'))
      (by intro σ _; simp [σ.injective.ne hi])
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  rw [h1]
  rw [Finset.sum_congr rfl (g := fun _ => #(univ.filter fun σ : Equiv.Perm (Fin N) => σ i = s ∧ σ i' = s'))]
  · rw [sum_const, offDiag_card, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
      Nat.mul_sub_one]
  · intro p hp
    rw [mem_offDiag] at hp
    rw [← hc p.1 p.2 hp.2.2]
    congr 1; ext σ; simp [Prod.ext_iff]
theorem nat_le_aux (j : ℕ) : j ≤ (if j = 1 then 1 else 0) + j * (j - 1) := by
  by_cases h : j = 1
  · subst h; simp
  · rw [if_neg h, zero_add]
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · interval_cases j <;> simp_all
    · have : 1 ≤ j - 1 := by omega
      calc j = j * 1 := (mul_one j).symm
        _ ≤ j * (j - 1) := Nat.mul_le_mul_left j this
theorem perm_count (N n : ℕ) (hnN : n ≤ N) (S : Finset (Fin N)) (hk : 1 ≤ #S)
    (h4 : 4 * n * #S ≤ N) :
    3 * n * #S * N.factorial ≤
      4 * N * #(univ.filter fun σ : Equiv.Perm (Fin N) =>
        #(univ.filter fun i : Fin N => i.val < n ∧ σ i ∈ S) = 1) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  set I : Finset (Fin N) := univ.filter fun i : Fin N => i.val < n with hI
  have hIc : #I = n := by rw [hI, Fin.card_filter_val_lt]; omega
  set k := #S with hkdef
  set J : Equiv.Perm (Fin N) → ℕ := fun σ => #(I.filter fun i => σ i ∈ S) with hJ
  have hJeq : ∀ σ : Equiv.Perm (Fin N),
      #(univ.filter fun i : Fin N => i.val < n ∧ σ i ∈ S) = J σ := by
    intro σ; simp only [hJ, hI, Finset.filter_filter]
  simp only [hJeq]
  set C1 := #(univ.filter fun σ : Equiv.Perm (Fin N) => J σ = 1) with hC1
  set A := ∑ σ : Equiv.Perm (Fin N), J σ with hA
  set B := ∑ σ : Equiv.Perm (Fin N), J σ * (J σ - 1) with hB
  have hABC : A ≤ C1 + B := by
    rw [hA, hB, hC1, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun σ _ => nat_le_aux (J σ))
  have hAN : A * N = n * k * N.factorial := by
    have e1 : A = ∑ i ∈ I, #(univ.filter fun σ : Equiv.Perm (Fin N) => σ i ∈ S) := by
      rw [hA]
      simp only [hJ, Finset.card_filter]
      rw [Finset.sum_comm]
    have e2 : ∀ i, #(univ.filter fun σ : Equiv.Perm (Fin N) => σ i ∈ S) * N = k * N.factorial := by
      intro i
      have hf := Finset.card_eq_sum_card_fiberwise (s := univ.filter fun σ : Equiv.Perm (Fin N) => σ i ∈ S)
        (t := S) (f := fun σ : Equiv.Perm (Fin N) => σ i) (by intro σ hσ; simpa using hσ)
      rw [hf, Finset.sum_mul]
      rw [Finset.sum_congr rfl (g := fun _ => N.factorial)]
      · rw [sum_const, smul_eq_mul]
      · intro s hs
        rw [← card_fix1_mul i s]
        congr 2; ext σ; simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hs, h⟩
    rw [e1, Finset.sum_mul, Finset.sum_congr rfl (fun i _ => e2 i), sum_const, smul_eq_mul, hIc]
    ring
  have hBN : B * (N * (N - 1)) = (n * (n - 1)) * (k * (k - 1)) * N.factorial := by
    have e0 : ∀ σ : Equiv.Perm (Fin N), J σ * (J σ - 1) =
        #(I.offDiag.filter fun p => σ p.1 ∈ S ∧ σ p.2 ∈ S) := by
      intro σ
      rw [hJ]; dsimp only
      rw [Nat.mul_sub_one, ← offDiag_card]
      congr 1; ext p; simp [mem_offDiag]; tauto
    have e1 : B = ∑ p ∈ I.offDiag, #(univ.filter fun σ : Equiv.Perm (Fin N) => σ p.1 ∈ S ∧ σ p.2 ∈ S) := by
      rw [hB, Finset.sum_congr rfl (fun σ _ => e0 σ)]
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    have e2 : ∀ p ∈ I.offDiag, #(univ.filter fun σ : Equiv.Perm (Fin N) => σ p.1 ∈ S ∧ σ p.2 ∈ S) *
        (N * (N - 1)) = (k * (k - 1)) * N.factorial := by
      intro p hp
      rw [mem_offDiag] at hp
      have hf := Finset.card_eq_sum_card_fiberwise
        (s := univ.filter fun σ : Equiv.Perm (Fin N) => σ p.1 ∈ S ∧ σ p.2 ∈ S)
        (t := S.offDiag) (f := fun σ : Equiv.Perm (Fin N) => (σ p.1, σ p.2))
        (by intro σ hσ; simp at hσ; simp [hσ, σ.injective.ne hp.2.2])
      rw [hf, Finset.sum_mul]
      rw [Finset.sum_congr rfl (g := fun _ => N.factorial)]
      · rw [sum_const, smul_eq_mul, offDiag_card, Nat.mul_sub_one]
      · intro q hq
        rw [mem_offDiag] at hq
        rw [← card_fix2_mul p.1 p.2 q.1 q.2 hp.2.2 hq.2.2]
        congr 2; ext σ; simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨⟨h.1 ▸ hq.1, h.2 ▸ hq.2.1⟩, h⟩
    rw [e1, Finset.sum_mul, Finset.sum_congr rfl e2, sum_const, smul_eq_mul, offDiag_card, hIc,
      ← Nat.mul_sub_one]
    ring
  have hN2 : 2 ≤ N := by nlinarith
  have hk1 : (1:ℤ) ≤ k := by exact_mod_cast hk
  have hn1 : (1:ℤ) ≤ n := by exact_mod_cast hn
  have hNz : (2:ℤ) ≤ N := by exact_mod_cast hN2
  have h4z : 4 * (n:ℤ) * k ≤ N := by exact_mod_cast h4
  have hABCz : (A:ℤ) ≤ C1 + B := by exact_mod_cast hABC
  have hANz : (A:ℤ) * N = n * k * (N.factorial : ℤ) := by exact_mod_cast hAN
  have hBNz : (B:ℤ) * (N * (N - 1)) = (n * (n - 1)) * (k * (k - 1)) * (N.factorial : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hBN
    push_cast [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_sub hn, Nat.cast_sub hk] at this
    linarith
  have hF : (0:ℤ) ≤ N.factorial := by positivity
  have key : 4 * ((n:ℤ) - 1) * (k - 1) ≤ N - 1 := by nlinarith
  have E : ((N:ℤ) - 1) * (4 * N * C1 - 3 * n * k * N.factorial) =
      4 * N * (N - 1) * (C1 + B - A) +
        (n * k * N.factorial) * ((N - 1) - 4 * (n - 1) * (k - 1)) := by
    linear_combination (4 * ((N:ℤ) - 1)) * hANz - 4 * hBNz
  have hpos1 : (0:ℤ) ≤ 4 * N * (N - 1) * (C1 + B - A) := by
    apply mul_nonneg
    · apply mul_nonneg <;> linarith
    · linarith
  have hpos2 : (0:ℤ) ≤ (n * k * N.factorial) * ((N - 1) - 4 * (n - 1) * (k - 1)) := by
    apply mul_nonneg
    · apply mul_nonneg; apply mul_nonneg <;> linarith; exact hF
    · linarith
  have : (0:ℤ) ≤ ((N:ℤ) - 1) * (4 * N * C1 - 3 * n * k * N.factorial) := by rw [E]; linarith
  have h5 : (0:ℤ) ≤ 4 * N * C1 - 3 * n * k * N.factorial := by
    by_contra hc; push Not at hc
    have : ((N:ℤ) - 1) * (4 * N * C1 - 3 * n * k * N.factorial) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hc
    linarith
  have : (3 * n * k * N.factorial : ℤ) ≤ 4 * N * C1 := by linarith
  exact_mod_cast this
end F3
end ZLIPPadding.Padding
namespace ZLIPPadding.Padding
open scoped ENNReal
namespace F3
noncomputable def sm {α : Type} (ν : PMF (Option α)) : ℝ≥0∞ := ∑' a, ν (some a)
theorem sm_eq {α : Type} (ν : PMF (Option α)) : sm ν = 1 - ν none := by
  classical
  rw [← mass_ne_none, mass_eq_tsum, sm]
  have := (Option.some_injective α).tsum_eq (f := fun x : Option α => if x ∈ {x : Option α | x ≠ none} then ν x else 0)
    (by intro x hx; cases x with
        | none => simp at hx
        | some a => exact ⟨a, rfl⟩)
  rw [← this]; simp
theorem sm_le_one {α : Type} (ν : PMF (Option α)) : sm ν ≤ 1 := by
  rw [sm_eq]; exact tsub_le_self
theorem none_eq_sub {α : Type} (ν : PMF (Option α)) : ν none = 1 - sm ν := by
  rw [sm_eq, ENNReal.sub_sub_cancel ENNReal.one_ne_top (PMF.coe_le_one ν none)]
theorem sm_bind {α β : Type} (μ : PMF β) (f : β → PMF (Option α)) :
    sm (μ.bind f) = ∑' x, μ x * sm (f x) := by
  unfold sm
  simp only [PMF.bind_apply]
  rw [ENNReal.tsum_comm]
  congr 1; funext x; rw [ENNReal.tsum_mul_left]
theorem sm_pure {α : Type} (x : Option α) : sm (PMF.pure x) = if x.isSome then 1 else 0 := by
  unfold sm
  cases x with
  | none => simp [PMF.pure_apply]
  | some b =>
    simp only [PMF.pure_apply, Option.isSome_some, if_true]
    rw [tsum_eq_single b]
    · simp
    · intro a ha; simp [ha]
theorem sm_map {α β : Type} (ν : PMF β) (g : β → Option α) :
    sm (ν.map g) = ∑' q, ν q * (if (g q).isSome then 1 else 0) := by
  rw [← PMF.bind_pure_comp, sm_bind]
  congr 1; funext q; rw [Function.comp_apply, sm_pure]
theorem tsum_map_mul {α β : Type} (μ : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    ∑' x, (μ.map g) x * f x = ∑' a, μ a * f (g a) := by
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  congr 1; funext a
  simp_rw [ite_mul, zero_mul]
  rw [tsum_eq_single (g a)]
  · simp
  · intro b hb; simp [hb]
theorem mass_le_one {α : Type} (μ : PMF α) (E : Set α) : mass μ E ≤ 1 := by
  classical
  rw [mass_eq_tsum, ← μ.tsum_coe]
  apply ENNReal.tsum_le_tsum; intro x; split_ifs <;> simp
theorem tv_bound {β : Type} (fin ideal : PMF β) (ε : ℝ) (h : TVClose fin ideal ε)
    (φ : β → ℝ≥0∞) (hφ : ∀ x, φ x ≤ 1) :
    ∑' x, ideal x * φ x ≤ ∑' x, fin x * φ x + ENNReal.ofReal ε := by
  classical
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) (h ∅)
  have h1 : ∀ x, ideal x * φ x ≤ fin x * φ x + (ideal x - fin x) := by
    intro x
    calc ideal x * φ x ≤ (fin x + (ideal x - fin x)) * φ x := mul_le_mul_left le_add_tsub _
      _ = fin x * φ x + (ideal x - fin x) * φ x := add_mul _ _ _
      _ ≤ fin x * φ x + (ideal x - fin x) * 1 := add_le_add_right (mul_le_mul_right (hφ x) _) _
      _ = _ := by rw [mul_one]
  set E : Set β := {x | fin x < ideal x} with hE
  have hm : mass fin E ≤ mass ideal E := by
    rw [mass_eq_tsum, mass_eq_tsum]
    apply ENNReal.tsum_le_tsum; intro x
    by_cases hx : x ∈ E
    · simp only [hx, if_true]; exact le_of_lt hx
    · simp [hx]
  have hd : ∑' x, (ideal x - fin x) = mass ideal E - mass fin E := by
    apply ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one fin E))
    rw [mass_eq_tsum, mass_eq_tsum, ← ENNReal.tsum_add]
    congr 1; funext x
    by_cases hx : x ∈ E
    · simp only [hx, if_true]; exact tsub_add_cancel_of_le (le_of_lt hx)
    · simp only [hx, if_false, add_zero]
      simp only [hE, Set.mem_setOf_eq, not_lt] at hx
      exact tsub_eq_zero_of_le hx
  have hd2 : ∑' x, (ideal x - fin x) ≤ ENNReal.ofReal ε := by
    rw [hd, ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_trans tsub_le_self (mass_le_one ideal E))) hε,
      ENNReal.toReal_sub_of_le hm (ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one ideal E))]
    have := h E; unfold prob at this; rw [abs_le] at this; linarith
  calc ∑' x, ideal x * φ x ≤ ∑' x, (fin x * φ x + (ideal x - fin x)) := ENNReal.tsum_le_tsum h1
    _ = ∑' x, fin x * φ x + ∑' x, (ideal x - fin x) := ENNReal.tsum_add
    _ ≤ _ := add_le_add_right hd2 _
noncomputable def acc {n N : ℕ} (H : ZMat n) (c : ZVec N) : ℝ≥0∞ :=
  if (screen H (project c : ZVec n)).isSome then 1 else 0
noncomputable def φf {n N : ℕ} (A : Oracle) (H : ZMat n) :
    Option (ZMat N × ZMat N) → PMF (Option (ZVec n))
  | none => PMF.pure none
  | some hu => (A N hu.1).map fun q => screen H (project (hu.2.mulVec q))
theorem paddingTrial_eq (R : RandomizerCode) (A : Oracle) {n : ℕ} (H : ZMat n) (N : ℕ) :
    paddingTrial R A H N = (finiteLaw R (padGram H N) (8*N)).bind (φf A H) := by
  unfold paddingTrial; congr 1; funext x; rcases x with _ | ⟨H', U⟩ <;> rfl
theorem sm_φf_some {n N : ℕ} (A : Oracle) (H : ZMat n) (hu : ZMat N × ZMat N) :
    sm (φf A H (some hu)) = ∑' q, A N hu.1 q * acc H (hu.2.mulVec q) := by
  rw [φf, sm_map]; rfl
theorem count_bound {n N : ℕ} (Γ : ℕ → ℝ) (H M Minv : ZMat n) (hM1 : M * Minv = 1)
    (hM2 : Minv * M = 1) (hHM : H = M.transpose * M) (hnN : n ≤ N)
    (h4 : 4 * (n:ℝ) * Γ N ^ 2 ≤ N) (c : ZVec N)
    (hc0 : (padM M N).mulVec c ≠ 0)
    (hcq : (∑ i, (padM M N).mulVec c i * (padM M N).mulVec c i : ℤ) ≤ Γ N ^ 2) :
    (3 * n * N.factorial : ℝ≥0∞) ≤
      4 * N * ∑ σ : Equiv.Perm (Fin N), acc H ((padM Minv N * permM σ * padM M N).mulVec c) := by
  classical
  set W := padM M N with hWdef
  set Winv := padM Minv N with hWinv
  have hW1 : W * Winv = 1 := by rw [hWdef, hWinv, padM_mul hnN, hM1, padM_one]
  set y := W.mulVec c with hy
  set S : Finset (Fin N) := Finset.univ.filter fun i => y i ≠ 0 with hS
  have hk1 : 1 ≤ S.card := by
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra h; push Not at h; exact hc0 (funext h)
    exact Finset.card_pos.2 ⟨i, by simp [hS, hi]⟩
  have hkq : (S.card : ℤ) ≤ ∑ i, y i * y i := by
    calc (S.card : ℤ) = ∑ i ∈ S, (1 : ℤ) := by simp
      _ ≤ ∑ i ∈ S, y i * y i := by
          apply Finset.sum_le_sum; intro i hi
          have : y i ≠ 0 := (Finset.mem_filter.1 hi).2
          rcases lt_or_gt_of_ne this with h | h <;> nlinarith
      _ ≤ ∑ i, y i * y i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => mul_self_nonneg (y i))
  have hkΓ : (S.card : ℝ) ≤ Γ N ^ 2 := by
    have : ((S.card : ℤ) : ℝ) ≤ ((∑ i, y i * y i : ℤ) : ℝ) := by exact_mod_cast hkq
    push_cast at this hcq ⊢; linarith
  have hn0 : (0:ℝ) ≤ n := by positivity
  have h4k : 4 * n * S.card ≤ N := by
    have : 4 * (n:ℝ) * S.card ≤ N := by nlinarith
    exact_mod_cast this
  have hpc := perm_count N n hnN S hk1 h4k
  have hacc : ∀ σ : Equiv.Perm (Fin N),
      (Finset.univ.filter fun i : Fin N => i.val < n ∧ σ i ∈ S).card = 1 →
      acc H ((Winv * permM σ * W).mulVec c) = 1 := by
    intro σ hJ
    set c' := (Winv * permM σ * W).mulVec c with hc'
    have hWc' : W.mulVec c' = fun i => y (σ i) := by
      rw [hc', Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW1, Matrix.one_mul,
        ← Matrix.mulVec_mulVec, permM_mulVec]
    obtain ⟨i1, hi1⟩ := Finset.card_eq_one.1 hJ
    have hi1m : i1 ∈ Finset.univ.filter fun i : Fin N => i.val < n ∧ σ i ∈ S := by
      rw [hi1]; exact Finset.mem_singleton_self _
    have hi1n : i1.val < n := (Finset.mem_filter.1 hi1m).2.1
    set i0 : Fin n := ⟨i1.val, hi1n⟩
    have hs : ∀ i : Fin n, M.mulVec (project c' : ZVec n) i ≠ 0 ↔ i = i0 := by
      intro i
      rw [mulVec_project hnN, hWc']
      dsimp only
      have h1 : y (σ (Fin.castLE hnN i)) ≠ 0 ↔ Fin.castLE hnN i ∈
          Finset.univ.filter fun i : Fin N => i.val < n ∧ σ i ∈ S := by
        simp [hS, Fin.val_castLE]
      rw [h1, hi1, Finset.mem_singleton]
      constructor
      · intro h; ext; simp only [i0]; rw [← h]; simp
      · intro h; ext; rw [h]; simp [i0]
    unfold acc
    rw [hHM, if_pos (screen_isSome M Minv hM1 hM2 _ i0 hs)]
  have hle : ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
      (Finset.univ.filter fun i : Fin N => i.val < n ∧ σ i ∈ S).card = 1).card : ℝ≥0∞) ≤
      ∑ σ : Equiv.Perm (Fin N), acc H ((Winv * permM σ * W).mulVec c) := by
    rw [← Finset.sum_boole]
    apply Finset.sum_le_sum; intro σ _
    split_ifs with h
    · rw [hacc σ h]
    · exact bot_le
  have hcast : (3 * n * N.factorial : ℝ≥0∞) ≤ ((3 * n * S.card * N.factorial : ℕ) : ℝ≥0∞) := by
    push_cast
    have : (3 * n : ℝ≥0∞) * N.factorial = 3 * n * 1 * N.factorial := by ring
    rw [this]
    gcongr
    exact_mod_cast hk1
  calc (3 * n * N.factorial : ℝ≥0∞) ≤ ((3 * n * S.card * N.factorial : ℕ) : ℝ≥0∞) := hcast
    _ ≤ ((4 * N * (Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
          (Finset.univ.filter fun i : Fin N => i.val < n ∧ σ i ∈ S).card = 1).card : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hpc
    _ ≤ _ := by push_cast; gcongr
end F3
end ZLIPPadding.Padding
namespace ZLIPPadding.Padding
open scoped ENNReal
namespace F3
theorem ideal_accept {n N : ℕ} (Γ : ℕ → ℝ) (H M Minv : ZMat n) (hM1 : M * Minv = 1)
    (hM2 : Minv * M = 1) (hHM : H = M.transpose * M) (hn : 0 < n) (hnN : n ≤ N) (A : Oracle)
    (hA : CorrectOracle Γ A) (h4 : 4 * (n:ℝ) * Γ N ^ 2 ≤ N) (μ : PMF (ZMat N × ZMat N))
    (hμ : IdealRandomization (padGram H N) μ) :
    (3 * n : ℝ≥0∞) ≤ 4 * N * ∑' hu, μ hu * ∑' q, A N hu.1 q * acc H (hu.2.mulVec q) := by
  classical
  set W := padM M N with hWdef
  set Winv := padM Minv N with hWinv
  have hW1 : W * Winv = 1 := by rw [hWdef, hWinv, padM_mul hnN, hM1, padM_one]
  have hW2 : Winv * W = 1 := by rw [hWdef, hWinv, padM_mul hnN, hM2, padM_one]
  have hK : padGram H N = W.transpose * W := by
    rw [padGram_eq, hHM, ← padM_mul hnN, ← padM_transpose]
  have hNpos : 0 < N := lt_of_lt_of_le hn hnN
  set V : Equiv.Perm (Fin N) → ZMat N := fun σ => Winv * permM σ * W with hV
  have hstab : ∀ σ, Stabilizes (padGram H N) (V σ) := by
    intro σ; rw [hK]
    apply conj_stab W Winv (permM σ) (permM σ⁻¹) hW1 hW2
    · rw [permM_mul]; simp [permM_one]
    · rw [permM_mul]; simp [permM_one]
    · rw [permM_transpose, permM_mul]; simp [permM_one]
  set ψ : ZMat N × ZMat N → ℝ≥0∞ := fun hu => ∑' q, A N hu.1 q * acc H (hu.2.mulVec q) with hψ
  set X := ∑' hu, μ hu * ψ hu with hX
  have hinv : ∀ σ, X = ∑' hu, μ hu * ψ (hu.1, V σ * hu.2) := by
    intro σ
    have := hμ.2 (V σ) (hstab σ)
    rw [hX]; conv_lhs => rw [← this]
    rw [tsum_map_mul]
  have hsum : (N.factorial : ℝ≥0∞) * X =
      ∑' hu, μ hu * ∑ σ : Equiv.Perm (Fin N), ψ (hu.1, V σ * hu.2) := by
    have : (N.factorial : ℝ≥0∞) * X = ∑ σ : Equiv.Perm (Fin N), X := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [this, Finset.sum_congr rfl (fun σ _ => hinv σ)]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    congr 1; funext hu; rw [Finset.mul_sum]
  have hpt : ∀ hu, μ hu ≠ 0 → (3 * n * N.factorial : ℝ≥0∞) ≤
      4 * N * ∑ σ : Equiv.Perm (Fin N), ψ (hu.1, V σ * hu.2) := by
    intro hu hhu
    obtain ⟨⟨Uinv, hU1, hU2⟩, hH'⟩ := hμ.1 hu hhu
    have hvalid : ValidGram hu.1 := by
      refine ⟨hNpos, W * hu.2, ⟨Uinv * Winv, ?_, ?_⟩, ?_⟩
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc hu.2, hU1, Matrix.one_mul, hW1]
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Winv, hW2, Matrix.one_mul, hU2]
      · rw [hH', hK, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have e1 : ∑ σ : Equiv.Perm (Fin N), ψ (hu.1, V σ * hu.2) =
        ∑' q, A N hu.1 q * ∑ σ : Equiv.Perm (Fin N), acc H ((V σ).mulVec (hu.2.mulVec q)) := by
      simp only [hψ]
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      congr 1; funext q; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ _; rw [Matrix.mulVec_mulVec]
    rw [e1, ← ENNReal.tsum_mul_left]
    calc (3 * n * N.factorial : ℝ≥0∞) = ∑' q, A N hu.1 q * (3 * n * N.factorial) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ _ := by
          apply ENNReal.tsum_le_tsum; intro q
          by_cases hq : A N hu.1 q = 0
          · simp [hq]
          · obtain ⟨hq0, hqn⟩ := hA N hu.1 hvalid q hq
            rw [mul_left_comm (4 * (N:ℝ≥0∞))]
            refine mul_le_mul' le_rfl ?_
            apply count_bound Γ H M Minv hM1 hM2 hHM hnN h4
            · intro h0
              apply hq0
              have hq' : q = (Uinv * Winv).mulVec (W.mulVec (hu.2.mulVec q)) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
                have : Uinv * Winv * W * hu.2 = 1 := by
                  rw [Matrix.mul_assoc Uinv, hW2, Matrix.mul_one, hU2]
                rw [this, Matrix.one_mulVec]
              rw [hq', h0, Matrix.mulVec_zero]
            · have e := qnorm_conj hu.2 (padGram H N) q
              rw [← hH', hK, qnorm_gram] at e
              rw [← e]; exact hqn
  have hmain : (3 * n * N.factorial : ℝ≥0∞) ≤ 4 * N * X * N.factorial := by
    calc (3 * n * N.factorial : ℝ≥0∞) = ∑' hu, μ hu * (3 * n * N.factorial) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ∑' hu, μ hu * (4 * N * ∑ σ : Equiv.Perm (Fin N), ψ (hu.1, V σ * hu.2)) := by
          apply ENNReal.tsum_le_tsum; intro hu
          by_cases hhu : μ hu = 0
          · simp [hhu]
          · exact mul_le_mul' le_rfl (hpt hu hhu)
      _ = 4 * N * X * N.factorial := by
          rw [mul_assoc (4 * (N:ℝ≥0∞)), mul_comm X, hsum, ← ENNReal.tsum_mul_left]
          congr 1; funext hu; ring
  have hF0 : (N.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  have hFt : (N.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact (ENNReal.mul_le_mul_iff_left hF0 hFt).1 hmain
theorem trial_fail (Γ : ℕ → ℝ) (R : RandomizerCode) (hR : FiniteImplementation R)
    {n : ℕ} (H : ZMat n) (hH : ValidGram H) (A : Oracle) (hA : CorrectOracle Γ A)
    (N : ℕ) (hnN : n ≤ N) (h4 : 4 * (n:ℝ) * Γ N ^ 2 ≤ N) :
    (paddingTrial R A H N none).toReal ≤ 1 - 5 * n / (8 * N) := by
  obtain ⟨hn, M, ⟨Minv, hM1, hM2⟩, hHM⟩ := hH
  have hNpos : 0 < N := lt_of_lt_of_le hn hnN
  have hKv : ValidGram (padGram H N) := by
    refine ⟨hNpos, padM M N, ⟨padM Minv N, ?_, ?_⟩, ?_⟩
    · rw [padM_mul hnN, hM1, padM_one]
    · rw [padM_mul hnN, hM2, padM_one]
    · rw [padGram_eq, hHM, ← padM_mul hnN, ← padM_transpose]
  obtain ⟨-, -, μ, hμ, hTV⟩ := hR.2 N (padGram H N) hKv (8*N) (by omega)
  set fin := finiteLaw R (padGram H N) (8*N) with hfin
  have hsm : sm (paddingTrial R A H N) = ∑' x, fin x * sm (φf A H x) := by
    rw [paddingTrial_eq, sm_bind]
  have htv := tv_bound fin (μ.map some) _ hTV (fun x => sm (φf A H x)) (fun x => sm_le_one _)
  rw [tsum_map_mul] at htv
  simp only [sm_φf_some] at htv
  rw [← hsm] at htv
  have hX := ideal_accept Γ H M Minv hM1 hM2 hHM hn hnN A hA h4 μ hμ
  set X := ∑' hu, μ hu * ∑' q, A N hu.1 q * acc H (hu.2.mulVec q) with hXdef
  set S := sm (paddingTrial R A H N) with hS
  have hS1 : S ≤ 1 := sm_le_one _
  have hεpos : (0:ℝ) ≤ 1 / ((8*N : ℕ) : ℝ) := by positivity
  have hX1 : X ≤ 1 + ENNReal.ofReal (1 / ((8*N : ℕ) : ℝ)) := le_trans htv (add_le_add_left hS1 _)
  have hXt : X ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩) hX1
  have hXr : (3 * n : ℝ) ≤ 4 * N * X.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top N)) hXt) hX
    simpa [ENNReal.toReal_mul] using this
  have hSr : X.toReal ≤ S.toReal + 1 / (8 * N) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top hS1, ENNReal.ofReal_ne_top⟩) htv
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top hS1) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hεpos] at this
    push_cast at this; exact this
  have hnone : (paddingTrial R A H N none).toReal = 1 - S.toReal := by
    rw [none_eq_sub, ← hS, ENNReal.toReal_sub_of_le hS1 ENNReal.one_ne_top]; simp
  rw [hnone]
  have hNR : (0:ℝ) < N := by exact_mod_cast hNpos
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have : 5 * n / (8 * N) + 1 / (8 * N) ≤ X.toReal := by
    rw [← add_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith
end F3
open F3 in
theorem prob_trials (Γ : ℕ → ℝ) (R : RandomizerCode) (hR : FiniteImplementation R)
    {n : ℕ} (H : ZMat n) (hH : ValidGram H) (A : Oracle) (hA : CorrectOracle Γ A)
    (N : ℕ) (hnN : n ≤ N) (hΓN : 1 ≤ Γ N) (hpad : (n : ℝ) * Γ N ^ 2 / (N : ℝ) ≤ 1/4)
    (β : ℚ) (hβ : 0 < β) (L : ℕ)
    (hL : (1 - (5*n : ℚ)/(8*N))^L ≤ β/2) :
    OneSided (firstSuccess (paddingTrial R A H N) (rationalTrials n N β L)) (UnitAnswer H) ∧
    Success (firstSuccess (paddingTrial R A H N) (rationalTrials n N β L)) ≥ 1 - (β : ℝ)/2 := by
  have hn : 0 < n := hH.1
  have hNpos : 0 < N := lt_of_lt_of_le hn hnN
  have hNR : (0:ℝ) < N := by exact_mod_cast hNpos
  have h4 : 4 * (n:ℝ) * Γ N ^ 2 ≤ N := by rw [div_le_iff₀ hNR] at hpad; linarith
  have hΓ2 : 1 ≤ Γ N ^ 2 := by nlinarith
  have h4n : 4 * (n:ℝ) ≤ N := by
    have : (0:ℝ) ≤ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hΓ2 this]
  constructor
  · intro x hx
    have h1 := firstSuccess_some _ _ _ hx
    rw [paddingTrial_eq, PMF.bind_apply] at h1
    obtain ⟨y, hy⟩ : ∃ y, (finiteLaw R (padGram H N) (8*N)) y * φf A H y (some x) ≠ 0 := by
      by_contra hc; push Not at hc; exact h1 (ENNReal.tsum_eq_zero.2 hc)
    have hy2 := right_ne_zero_of_mul hy
    cases y with
    | none => simp [φf] at hy2
    | some hu =>
      simp only [φf, PMF.map_apply] at hy2
      have hex := mt ENNReal.tsum_eq_zero.2 hy2
      push Not at hex
      obtain ⟨q, hq⟩ := hex
      by_cases hxq : some x = screen H (project (hu.2.mulVec q))
      · exact screen_unit H _ x hxq.symm
      · exact (hq (if_neg hxq)).elim
  · rw [success_eq, firstSuccess_none, ENNReal.toReal_pow]
    have ht := rationalTrials_spec n N β L hL
    set t := rationalTrials n N β L
    have htR : ((1 - (5*n : ℚ)/(8*N))^t : ℝ) ≤ (β : ℝ)/2 := by exact_mod_cast ht
    push_cast at htR
    have hf := trial_fail Γ R hR H hH A hA N hnN h4
    have hb0 : (0:ℝ) ≤ 1 - 5 * n / (8 * N) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have := pow_le_pow_left₀ ENNReal.toReal_nonneg hf t
    linarith
end ZLIPPadding.Padding
end
section
namespace ZLIPPadding.Padding.F4
open ZLIPPadding.Padding
open scoped ENNReal
lemma mass_eq {α : Type} (μ : PMF α) (E : Set α) : mass μ E = μ.toOuterMeasure E := by
  rw [PMF.toOuterMeasure_apply]; unfold mass; congr 1
lemma prob_eq {α : Type} (μ : PMF α) (E : Set α) : prob μ E = (μ.toOuterMeasure E).toReal := by
  unfold prob; rw [mass_eq]
lemma om_le_one {α : Type} (μ : PMF α) (E : Set α) : μ.toOuterMeasure E ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
  exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x
lemma om_ne_top {α : Type} (μ : PMF α) (E : Set α) : μ.toOuterMeasure E ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (om_le_one μ E)
lemma om_add_compl {α : Type} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure E + μ.toOuterMeasure Eᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← μ.tsum_coe]
  congr 1; ext x; exact Set.indicator_self_add_compl_apply _ _ _
lemma om_compl {α : Type} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure Eᶜ = 1 - μ.toOuterMeasure E := by
  rw [← om_add_compl μ E, ENNReal.add_sub_cancel_left (om_ne_top μ E)]
lemma om_someSet {α : Type} (μ : PMF (Option α)) :
    μ.toOuterMeasure {x | x ≠ none} = 1 - μ none := by
  have : {x : Option α | x ≠ none} = ({none} : Set (Option α))ᶜ := by ext x; simp
  rw [this, om_compl, PMF.toOuterMeasure_apply_singleton]
lemma success_eq {α : Type} (μ : PMF (Option α)) : Success μ = 1 - (μ none).toReal := by
  unfold Success; rw [prob_eq, om_someSet, ENNReal.toReal_sub_of_le (μ.coe_le_one none)
    ENNReal.one_ne_top, ENNReal.toReal_one]
lemma none_le_of_success {α : Type} (μ : PMF (Option α)) (c : ℝ) (h : Success μ ≥ 1 - c) :
    (μ none).toReal ≤ c := by rw [success_eq] at h; linarith
lemma tv_bind {α β : Type} (μ ν : PMF α) (ε : ℝ) (h : TVClose μ ν ε) (g : α → PMF β)
    (E : Set β) : prob (ν.bind g) E ≤ prob (μ.bind g) E + ε := by
  classical
  set S : Set α := {a | μ a < ν a}
  set D : ℝ≥0∞ := ∑' a, S.indicator (fun a => ν a - μ a) a
  have hνS : ν.toOuterMeasure S = μ.toOuterMeasure S + D := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    congr 1; ext a; by_cases ha : a ∈ S
    · simp only [Set.indicator_of_mem ha]
      exact (add_tsub_cancel_of_le (le_of_lt ha)).symm
    · simp [Set.indicator_of_notMem ha]
  have hmain : (ν.bind g).toOuterMeasure E ≤ (μ.bind g).toOuterMeasure E + D := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    have hf := om_le_one (g a) E
    by_cases ha : a ∈ S
    · simp only [Set.indicator_of_mem ha]
      calc ν a * (g a).toOuterMeasure E
          = (μ a + (ν a - μ a)) * (g a).toOuterMeasure E := by
            rw [add_tsub_cancel_of_le (le_of_lt ha)]
        _ = μ a * (g a).toOuterMeasure E + (ν a - μ a) * (g a).toOuterMeasure E := add_mul _ _ _
        _ ≤ μ a * (g a).toOuterMeasure E + (ν a - μ a) := by
            gcongr; exact mul_le_of_le_one_right' hf
    · simp only [Set.indicator_of_notMem ha, add_zero]
      have : ν a ≤ μ a := not_lt.mp ha
      gcongr
  have hDtop : D ≠ ∞ := by
    have : D ≤ ν.toOuterMeasure S := by rw [hνS]; exact le_add_self
    exact ne_top_of_le_ne_top (om_ne_top ν S) this
  have hTV := h S
  rw [prob_eq, prob_eq] at hTV
  rw [hνS, ENNReal.toReal_add (om_ne_top μ S) hDtop] at hTV
  rw [prob_eq, prob_eq]
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨om_ne_top _ _, hDtop⟩) hmain
  rw [ENNReal.toReal_add (om_ne_top _ _) hDtop] at h1
  have : D.toReal ≤ ε := by
    have := abs_le.mp hTV; linarith [this.1]
  linarith
lemma iid_avoid {α : Type} (μ : PMF α) (E : Set α) (t : ℕ) :
    (iid μ t).toOuterMeasure {l | ∀ x ∈ l, x ∉ E} = (μ.toOuterMeasure Eᶜ) ^ t := by
  classical
  induction t with
  | zero => simp [iid, PMF.toOuterMeasure_pure_apply]
  | succ t ih =>
    simp only [iid]
    rw [PMF.toOuterMeasure_bind_apply, pow_succ', PMF.toOuterMeasure_apply μ Eᶜ,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hx : x ∈ E
    · have : ((fun l => x :: l) ⁻¹' {l | ∀ y ∈ l, y ∉ E}) = ∅ := by
        ext l; simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_cons, Set.mem_empty_iff_false,
          iff_false, not_forall]
        exact ⟨x, Or.inl rfl, fun h => h hx⟩
      rw [this, Set.indicator_of_notMem (by simpa using hx)]; simp
    · have : ((fun l => x :: l) ⁻¹' {l | ∀ y ∈ l, y ∉ E}) = {l | ∀ y ∈ l, y ∉ E} := by
        ext l; simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_cons]
        constructor
        · intro h y hy; exact h y (Or.inr hy)
        · rintro h y (rfl | hy); exacts [hx, h y hy]
      rw [this, ih, Set.indicator_of_mem (by simpa using hx), PMF.toOuterMeasure_apply]
lemma iid_support {α : Type} (μ : PMF α) (t : ℕ) (l : List α) (hl : l ∈ (iid μ t).support) :
    ∀ x ∈ l, x ∈ μ.support := by
  induction t generalizing l with
  | zero =>
    simp only [iid, PMF.support_pure, Set.mem_singleton_iff] at hl; subst hl; simp
  | succ t ih =>
    simp only [iid, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hl
    obtain ⟨y, hy, l', hl', rfl⟩ := hl
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact ih l' hl' x hx
lemma fs_none {α : Type} (μ : PMF (Option α)) (t : ℕ) :
    firstSuccess μ t none = (μ none) ^ t := by
  induction t with
  | zero => simp [firstSuccess]
  | succ t ih =>
    simp only [firstSuccess, PMF.bind_apply]
    rw [tsum_eq_single none]
    · simp [ih, pow_succ']
    · intro x hx
      cases x with
      | none => exact absurd rfl hx
      | some a => simp
lemma fs_some {α : Type} (μ : PMF (Option α)) (t : ℕ) (a : α) :
    firstSuccess μ t (some a) = μ (some a) * ∑ i ∈ Finset.range t, (μ none) ^ i := by
  induction t with
  | zero => simp [firstSuccess]
  | succ t ih =>
    simp only [firstSuccess, PMF.bind_apply]
    rw [ENNReal.tsum_eq_add_tsum_ite none, tsum_eq_single (some a)]
    · rw [Finset.sum_range_succ']
      simp only [ih, pow_succ, pow_zero, ← Finset.sum_mul, PMF.pure_apply]
      simp
      ring
    · intro x hx
      cases x with
      | none => simp
      | some c =>
        have : c ≠ a := fun h => hx (by rw [h])
        have h2 : a ≠ c := Ne.symm this
        simp [h2]
lemma fs_support {α : Type} (μ : PMF (Option α)) (t : ℕ) (a : α)
    (h : firstSuccess μ t (some a) ≠ 0) : μ (some a) ≠ 0 := by
  rw [fs_some] at h; intro h0; exact h (by rw [h0, zero_mul])
open Matrix
lemma qnorm_eq {n : ℕ} (G : ZMat n) (a : ZVec n) : qnorm G a = a ⬝ᵥ (G *ᵥ a) := rfl
lemma inner_eq {n : ℕ} (G : ZMat n) (a c : ZVec n) : innerProduct G a c = a ⬝ᵥ (G *ᵥ c) := rfl
lemma dot_gram {n : ℕ} (M : ZMat n) (a c : ZVec n) :
    a ⬝ᵥ ((Mᵀ * M) *ᵥ c) = (M *ᵥ a) ⬝ᵥ (M *ᵥ c) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
lemma dot_congr {n : ℕ} (G U : ZMat n) (a c : ZVec n) :
    a ⬝ᵥ ((Uᵀ * G * U) *ᵥ c) = (U *ᵥ a) ⬝ᵥ (G *ᵥ (U *ᵥ c)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
lemma signed_single_of_dot {n : ℕ} (y : ZVec n) (h : y ⬝ᵥ y = 1) :
    ∃ i s, (s = 1 ∨ s = -1) ∧ y = Pi.single i s := by
  classical
  have hex : ∃ i, y i ≠ 0 := by
    by_contra hc; push Not at hc
    have : y ⬝ᵥ y = 0 := by simp [dotProduct, hc]
    omega
  obtain ⟨i, hi⟩ := hex
  have hsum : y ⬝ᵥ y = y i * y i + ∑ j ∈ Finset.univ.erase i, y j * y j := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, y j * y j :=
    Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hi1 : 1 ≤ y i * y i := by
    rcases lt_or_gt_of_ne hi with h1 | h1 <;> nlinarith
  have hii : y i * y i = 1 := by omega
  have hrest : ∑ j ∈ Finset.univ.erase i, y j * y j = 0 := by omega
  have hz : ∀ j ∈ Finset.univ.erase i, y j * y j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).1 hrest
  refine ⟨i, y i, ?_, ?_⟩
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one hii with h | h <;> simp [h]
  · funext j
    by_cases hj : j = i
    · subst hj; simp
    · have := hz j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
      rw [Pi.single_eq_of_ne hj]; exact mul_self_eq_zero.mp this
lemma single_dot_single {n : ℕ} (i j : Fin n) (s t : ℤ) :
    (Pi.single i s : ZVec n) ⬝ᵥ Pi.single j t = if i = j then s * t else 0 := by
  classical
  rw [single_dotProduct]
  by_cases h : i = j
  · subst h; simp
  · rw [Pi.single_eq_of_ne h]; simp [h]
def axisSet {n : ℕ} (M : ZMat n) (i : Fin n) : Set (Option (ZVec n)) :=
  {x | ∃ z, x = some z ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ M *ᵥ z = Pi.single i s}
lemma det_sq_of_unimodular {n : ℕ} (M : ZMat n) (hM : Unimodular M) : M.det * M.det = 1 := by
  obtain ⟨W, hMW, _⟩ := hM
  have h := congrArg Matrix.det hMW
  rw [det_mul, det_one] at h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h1 | h1 <;> rw [h1] <;> norm_num
lemma unimodular_of_det {n : ℕ} (A : ZMat n) (h : A.det.natAbs = 1) : Unimodular A := by
  have hd : A.det * A.det = 1 := by
    rcases Int.natAbs_eq_iff.mp h with h1 | h1 <;> rw [h1] <;> norm_num
  refine ⟨A.det • A.adjugate, ?_, ?_⟩
  · rw [Matrix.mul_smul, mul_adjugate, smul_smul, hd, one_smul]
  · rw [Matrix.smul_mul, adjugate_mul, smul_smul, hd, one_smul]
lemma basisAnswer_of_finish {n : ℕ} (G : ZMat n) (l : List (Option (ZVec n))) (A : ZMat n)
    (h : finishBasis G l = some A) : BasisAnswer G A := by
  unfold finishBasis at h
  simp only at h
  split_ifs at h with hc
  · cases h; exact ⟨unimodular_of_det _ hc.2.1, hc.2.2⟩
lemma collect_props {n : ℕ} (M G : ZMat n) (hG : G = Mᵀ * M) (l : List (Option (ZVec n)))
    (hl : ∀ z, some z ∈ l → qnorm G z = 1) :
    (∀ v ∈ collectAxes G l, qnorm G v = 1) ∧
    (collectAxes G l).Pairwise (fun a c => innerProduct G a c = 0) ∧
    (∀ i, (∃ x ∈ l, x ∈ axisSet M i) → ∃ v ∈ collectAxes G l, some v ∈ axisSet M i) := by
  classical
  induction l with
  | nil => simp [collectAxes]
  | cons x xs ih =>
    have hl' : ∀ z, some z ∈ xs → qnorm G z = 1 := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    obtain ⟨ih1, ih2, ih3⟩ := ih hl'
    cases x with
    | none =>
      simp only [collectAxes]
      refine ⟨ih1, ih2, fun i ⟨y, hy, hyE⟩ => ih3 i ⟨y, ?_, hyE⟩⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨z, hz, _⟩ := hyE; exact absurd hz (by simp)
      · exact hy
    | some a =>
      have ha : qnorm G a = 1 := hl a (by simp)
      simp only [collectAxes]
      split_ifs with hc
      · refine ⟨?_, ?_, ?_⟩
        · intro v hv; rcases List.mem_cons.mp hv with rfl | hv
          · exact ha
          · exact ih1 v hv
        · exact List.pairwise_cons.2 ⟨hc.2, ih2⟩
        · rintro i ⟨y, hy, hyE⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨a, List.mem_cons_self, hyE⟩
          · obtain ⟨v, hv, hvE⟩ := ih3 i ⟨y, hy, hyE⟩
            exact ⟨v, List.mem_cons_of_mem _ hv, hvE⟩
      · refine ⟨ih1, ih2, ?_⟩
        rintro i ⟨y, hy, hyE⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · 
          have : ¬ ∀ c ∈ collectAxes G xs, innerProduct G a c = 0 := fun h => hc ⟨ha, h⟩
          push Not at this
          obtain ⟨c, hc1, hc2⟩ := this
          obtain ⟨z, hz, s, hs, hMz⟩ := hyE
          cases hz
          have hcq := ih1 c hc1
          rw [qnorm_eq, hG, dot_gram] at hcq
          obtain ⟨j, t, ht, hMc⟩ := signed_single_of_dot _ hcq
          rw [inner_eq, hG, dot_gram, hMz, hMc, single_dot_single] at hc2
          by_cases hij : i = j
          · subst hij; exact ⟨c, hc1, c, rfl, t, ht, hMc⟩
          · exact absurd (by simp [hij]) hc2
        · obtain ⟨v, hv, hvE⟩ := ih3 i ⟨y, hy, hyE⟩
          exact ⟨v, hv, hvE⟩
lemma gram_entry {n : ℕ} (A G : ZMat n) (j k : Fin n) :
    (Aᵀ * G * A) j k = innerProduct G (fun i => A i j) (fun i => A i k) := by
  simp only [inner_eq, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
lemma inner_symm {n : ℕ} (M G : ZMat n) (hG : G = Mᵀ * M) (a c : ZVec n) :
    innerProduct G a c = innerProduct G c a := by
  rw [inner_eq, inner_eq, hG, dot_gram, dot_gram, dotProduct_comm]
lemma single_inj {n : ℕ} (i j : Fin n) (s t : ℤ) (hs : s ≠ 0)
    (h : (Pi.single i s : ZVec n) = Pi.single j t) : i = j := by
  classical
  by_contra hij
  have := congrFun h i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
  exact hs this
lemma finish_some {n : ℕ} (hn : 0 < n) (M G : ZMat n) (hM : Unimodular M) (hG : G = Mᵀ * M)
    (l : List (Option (ZVec n))) (hl : ∀ z, some z ∈ l → qnorm G z = 1)
    (hcov : ∀ i, ∃ x ∈ l, x ∈ axisSet M i) : ∃ A, finishBasis G l = some A := by
  classical
  obtain ⟨h1, h2, h3⟩ := collect_props M G hG l hl
  set vs := collectAxes G l with hvs
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hunit : ∀ v ∈ vs, ∃ i s, (s = 1 ∨ s = -1) ∧ M *ᵥ v = Pi.single i s := by
    intro v hv
    have := h1 v hv
    rw [qnorm_eq, hG, dot_gram] at this
    exact signed_single_of_dot _ this
  let ax : ZVec n → Fin n := fun v =>
    Classical.epsilon (fun i => ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ M *ᵥ v = Pi.single i s)
  have hax : ∀ v ∈ vs, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ M *ᵥ v = Pi.single (ax v) s := by
    intro v hv
    obtain ⟨i, s, hs, he⟩ := hunit v hv
    exact Classical.epsilon_spec (p := fun i => ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ M *ᵥ v = Pi.single i s)
      ⟨i, s, hs, he⟩
  have hsne : ∀ s : ℤ, (s = 1 ∨ s = -1) → s ≠ 0 := by rintro s (rfl | rfl) <;> norm_num
  have hnodup : (vs.map ax).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ h2
    intro a c ha hc hac heq
    obtain ⟨s, hs, hMa⟩ := hax a ha
    obtain ⟨t, ht, hMc⟩ := hax c hc
    rw [inner_eq, hG, dot_gram, hMa, hMc, single_dot_single, if_pos heq] at hac
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num at hac
  have hcover : ∀ i, i ∈ vs.map ax := by
    intro i
    obtain ⟨v, hv, z, hz, s, hs, hMz⟩ := h3 i (hcov i)
    have hvz : v = z := Option.some.inj hz
    subst hvz
    obtain ⟨s', hs', hMv⟩ := hax v hv
    refine List.mem_map.2 ⟨v, hv, ?_⟩
    exact single_inj _ _ _ _ (hsne s' hs') (hMv.symm.trans hMz)
  have hlen : vs.length = n := by
    have hfs : (vs.map ax).toFinset = Finset.univ := by
      ext i; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]; exact hcover i
    have := List.toFinset_card_of_nodup hnodup
    rw [hfs, Finset.card_univ, Fintype.card_fin, List.length_map] at this
    exact this.symm
  set A : ZMat n := fun i j => ((vs[j.val]?).getD 0) i with hA
  have hcol : ∀ j : Fin n, (fun i => A i j) = vs[j.val]'(by rw [hlen]; exact j.isLt) := by
    intro j; funext i
    simp only [hA, List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt), Option.getD_some]
  have horth : Aᵀ * G * A = 1 := by
    ext j k
    rw [gram_entry, hcol j, hcol k, Matrix.one_apply]
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · rw [if_neg (ne_of_lt hjk)]
      exact List.pairwise_iff_getElem.1 h2 _ _ _ _ hjk
    · rw [if_pos rfl]; exact h1 _ (List.getElem_mem _)
    · rw [if_neg (ne_of_gt hjk), inner_symm M G hG]
      exact List.pairwise_iff_getElem.1 h2 _ _ _ _ hjk
  have hdet : A.det.natAbs = 1 := by
    have h := congrArg Matrix.det horth
    rw [det_mul, det_mul, det_transpose, det_one, hG, det_mul, det_transpose] at h
    have hM2 := det_sq_of_unimodular M hM
    have : A.det * A.det = 1 := by
      calc A.det * A.det = A.det * (M.det * M.det) * A.det := by rw [hM2]; ring
        _ = 1 := h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h1 | h1 <;> rw [h1] <;> rfl
  refine ⟨A, ?_⟩
  unfold finishBasis
  simp only []
  rw [if_pos ⟨hlen, hdet, horth⟩]
def permM {n : ℕ} (σ : Equiv.Perm (Fin n)) : ZMat n := fun k l => if l = σ k then 1 else 0
lemma permM_mulVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : ZVec n) :
    permM σ *ᵥ y = fun k => y (σ k) := by
  funext k; simp [permM, Matrix.mulVec, dotProduct]
lemma permM_mul_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) : permM σ * permM σ.symm = 1 := by
  ext k m
  simp only [permM, Matrix.mul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ k)]
  · simp [eq_comm]
  · intro l _ hl; simp [hl]
  · simp
lemma permM_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) : (permM σ)ᵀ = permM σ.symm := by
  ext k l; simp only [permM, Matrix.transpose_apply]
  congr 1; apply propext; constructor
  · intro h; rw [h]; simp
  · intro h; rw [h]; simp
lemma mul_cancel' {n : ℕ} {A B : ZMat n} (h : A * B = 1) (X : ZMat n) : A * (B * X) = X := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]
lemma perm_stab {n : ℕ} (M W : ZMat n) (hMW : M * W = 1) (hWM : W * M = 1)
    (σ : Equiv.Perm (Fin n)) : Stabilizes (Mᵀ * M) (W * permM σ * M) := by
  have hP1 := permM_mul_symm σ
  have hP2 : permM σ.symm * permM σ = 1 := by simpa using permM_mul_symm σ.symm
  refine ⟨⟨W * permM σ.symm * M, ?_, ?_⟩, ?_⟩
  · simp only [Matrix.mul_assoc]; rw [mul_cancel' hMW, mul_cancel' hP1, hWM]
  · simp only [Matrix.mul_assoc]; rw [mul_cancel' hMW, mul_cancel' hP2, hWM]
  · simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have hWt : Wᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMW, Matrix.transpose_one]
    rw [mul_cancel' hWt, mul_cancel' hMW, permM_transpose, mul_cancel' hP2]
lemma comp_perm_single {n : ℕ} (y : ZVec n) (σ : Equiv.Perm (Fin n)) (j : Fin n) (s : ℤ) :
    (fun k => y (σ k)) = Pi.single j s ↔ y = Pi.single (σ j) s := by
  classical
  constructor
  · intro h; funext m
    have := congrFun h (σ.symm m)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; simp only [Pi.single_apply]
    congr 1; apply propext; constructor
    · intro h'; rw [← h']; simp
    · intro h'; rw [h']; simp
  · intro h; funext k; rw [h]; simp only [Pi.single_apply]
    congr 1; apply propext; exact σ.injective.eq_iff
lemma axis_preimage {n : ℕ} (M W : ZMat n) (hMW : M * W = 1) (σ : Equiv.Perm (Fin n))
    (j : Fin n) :
    Option.map (W * permM σ * M).mulVec ⁻¹' axisSet M j = axisSet M (σ j) := by
  ext x
  cases x with
  | none => simp [axisSet]
  | some z =>
    simp only [axisSet, Set.mem_preimage, Set.mem_ofPred_eq, Option.map_some, Option.some.injEq,
      exists_eq_left']
    have : M *ᵥ ((W * permM σ * M) *ᵥ z) = fun k => (M *ᵥ z) (σ k) := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMW, Matrix.one_mul,
        ← mulVec_mulVec, permM_mulVec]
    rw [this]
    simp only [comp_perm_single]
lemma axis_mass_eq {n : ℕ} (M W G : ZMat n) (hMW : M * W = 1) (hWM : W * M = 1)
    (hG : G = Mᵀ * M) (ν : PMF (Option (ZVec n)))
    (hinv : ∀ V, Stabilizes G V → ν.map (Option.map V.mulVec) = ν) (i j : Fin n) :
    ν.toOuterMeasure (axisSet M i) = ν.toOuterMeasure (axisSet M j) := by
  classical
  have hV := perm_stab M W hMW hWM (Equiv.swap i j)
  rw [← hG] at hV
  have h := hinv _ hV
  conv_rhs => rw [← h]
  rw [PMF.toOuterMeasure_map_apply, axis_preimage M W hMW, Equiv.swap_apply_right]
lemma axis_lower {n : ℕ} (M W G : ZMat n) (hMW : M * W = 1) (hWM : W * M = 1)
    (hG : G = Mᵀ * M) (ν : PMF (Option (ZVec n)))
    (hinv : ∀ V, Stabilizes G V → ν.map (Option.map V.mulVec) = ν)
    (hsupp : ∀ z, ν (some z) ≠ 0 → qnorm G z = 1) (i : Fin n) :
    1 - ν none ≤ (n : ℝ≥0∞) * ν.toOuterMeasure (axisSet M i) := by
  rw [← om_someSet]
  calc ν.toOuterMeasure {x | x ≠ none} ≤ ν.toOuterMeasure (⋃ j, axisSet M j) := by
        apply PMF.toOuterMeasure_mono
        rintro x ⟨hx, hxs⟩
        cases x with
        | none => exact absurd rfl hx
        | some z =>
          have hq := hsupp z ((PMF.mem_support_iff _ _).1 hxs)
          rw [qnorm_eq, hG, dot_gram] at hq
          obtain ⟨j, s, hs, he⟩ := signed_single_of_dot _ hq
          exact Set.mem_iUnion.2 ⟨j, z, rfl, s, hs, he⟩
    _ ≤ ∑ j, ν.toOuterMeasure (axisSet M j) := MeasureTheory.measure_iUnion_fintype_le _ _
    _ = ∑ _j : Fin n, ν.toOuterMeasure (axisSet M i) := by
        refine Finset.sum_congr rfl fun j _ => axis_mass_eq M W G hMW hWM hG ν hinv j i
    _ = (n : ℝ≥0∞) * ν.toOuterMeasure (axisSet M i) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
lemma exp_neg_le_half (t : ℝ) (ht : 1 ≤ t) : Real.exp (-t) ≤ 1/2 := by
  have h1 : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h2 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have h3 : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
  rw [h3] at h1
  have : (Real.exp 1)⁻¹ ≤ 1/2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
  linarith
lemma coupon_numeric (n b u : ℕ) (hn : 0 < n) (hu : 0 < u) :
    (n : ℝ) * (1 - 1/(2*(n:ℝ))) ^ basisRounds n b u ≤ ((u : ℝ) / 2^b) / 2 := by
  set K := b + u + n + 10
  have hs : basisRounds n b u = (2*n) * (4*K) := by unfold basisRounds; ring
  have hq0 : 0 ≤ 1 - 1/(2*(n:ℝ)) := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hq2 : (1 - 1/(2*(n:ℝ))) ^ (2*n) ≤ 1/2 := by
    have h := Real.one_sub_div_pow_le_exp_neg (n := 2*n) (t := 1)
      (by have : (1:ℝ) ≤ n := by exact_mod_cast hn
          push_cast; linarith)
    push_cast at h
    exact h.trans (exp_neg_le_half 1 le_rfl)
  rw [hs, pow_mul]
  have h4 : ((1 - 1/(2*(n:ℝ))) ^ (2*n)) ^ (4*K) ≤ (1/2) ^ (4*K) :=
    pow_le_pow_left₀ (pow_nonneg hq0 _) hq2 _
  have hnat : n * 2^(b+1) ≤ 2^(4*K) := by
    have h1 : n < 2^n := Nat.lt_two_pow_self
    calc n * 2^(b+1) ≤ 2^n * 2^(b+1) := Nat.mul_le_mul_right _ h1.le
      _ = 2^(n+(b+1)) := by rw [← pow_add]
      _ ≤ 2^(4*K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnatR : (n : ℝ) * 2^(b+1) ≤ 2^(4*K) := by exact_mod_cast hnat
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  calc (n : ℝ) * ((1 - 1/(2*(n:ℝ))) ^ (2*n)) ^ (4*K) ≤ n * (1/2) ^ (4*K) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = n / 2^(4*K) := by rw [_root_.one_div_pow, mul_one_div]
    _ ≤ 1 / 2^(b+1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    _ ≤ ((u : ℝ) / 2^b) / 2 := by
        rw [div_div, ← pow_succ]
        exact div_le_div_of_nonneg_right hu1 (by positivity)
lemma trials_numeric (n N b u : ℕ) (hn : 0 < n) (hnN : n ≤ N) (hu : 0 < u) :
    (1 - (5*n : ℚ)/(8*N)) ^ (8*N*(b+u+64*n+basisRounds n b u+10)) ≤
      (errorBudget b u / (64*n*basisRounds n b u)) / 2 := by
  set s := basisRounds n b u
  set K := b+u+64*n+s+10
  have hs0 : 0 < s := by unfold s basisRounds; positivity
  have hN : 0 < N := lt_of_lt_of_le hn hnN
  suffices h : ((1 - (5*n : ℝ)/(8*N)) ^ (8*N*K)) ≤ ((u:ℝ)/2^b / (64*n*s)) / 2 by
    have : (((1 - (5*n : ℚ)/(8*N)) ^ (8*N*K) : ℚ) : ℝ) ≤
        ((errorBudget b u / (64*n*s) / 2 : ℚ) : ℝ) := by
      unfold errorBudget; push_cast; exact h
    exact_mod_cast this
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hNR : (n:ℝ) ≤ N := by exact_mod_cast hnN
  have hx0 : 0 ≤ 1 - (5*n : ℝ)/(8*N) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hx8 : (1 - (5*n : ℝ)/(8*N)) ^ (8*N) ≤ 1/2 := by
    have h := Real.one_sub_div_pow_le_exp_neg (n := 8*N) (t := 5*n) (by push_cast; linarith)
    push_cast at h
    exact h.trans (exp_neg_le_half _ (by linarith))
  rw [pow_mul]
  have h4 : ((1 - (5*n : ℝ)/(8*N)) ^ (8*N)) ^ K ≤ (1/2) ^ K :=
    pow_le_pow_left₀ (pow_nonneg hx0 _) hx8 _
  have hnat : 2^(b+7) * n * s ≤ 2^K := by
    have h1 : n < 2^n := Nat.lt_two_pow_self
    have h2 : s < 2^s := Nat.lt_two_pow_self
    have h3 : 2^n ≤ 2^(64*n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2^(b+7) * n * s ≤ 2^(b+7) * 2^(64*n) * 2^s := by
          gcongr; exact h1.le.trans h3
      _ = 2^(b+7+64*n+s) := by rw [← pow_add, ← pow_add]
      _ ≤ 2^K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnatR : (2:ℝ)^(b+7) * n * s ≤ 2^K := by exact_mod_cast hnat
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hsR : (0:ℝ) < s := by exact_mod_cast hs0
  calc ((1 - (5*n : ℝ)/(8*N)) ^ (8*N)) ^ K ≤ (1/2) ^ K := h4
    _ = 1 / 2^K := by rw [_root_.one_div_pow]
    _ ≤ 1 / (2^(b+7) * n * s) := one_div_le_one_div_of_le (by positivity) hnatR
    _ ≤ ((u:ℝ)/2^b / (64*n*s)) / 2 := by
        rw [div_div, div_div]
        have : (2:ℝ)^(b+7) = 2^b * 128 := by rw [pow_add]; norm_num
        rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
        have hX : (0:ℝ) < 2^b * n * s := by positivity
        have := mul_le_mul_of_nonneg_right hu1 (le_of_lt hX)
        nlinarith [this]
lemma map_some_apply {α : Type} (μ : PMF α) (x : α) : (μ.map some) (some x) = μ x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y hy; simp [Ne.symm hy]
lemma map_optionMap_none {α β : Type} (p : PMF (Option α)) (f : α → β) :
    (p.map (Option.map f)) none = p none := by
  rw [PMF.map_apply, tsum_eq_single none]
  · simp
  · intro y hy; cases y with
    | none => exact absurd rfl hy
    | some a => simp
lemma valid_of_congr {n : ℕ} (M G U H : ZMat n) (hn : 0 < n) (hM : Unimodular M)
    (hG : G = Mᵀ * M) (hU : Unimodular U) (hH : H = Uᵀ * G * U) : ValidGram H := by
  obtain ⟨W, hMW, hWM⟩ := hM
  obtain ⟨W', hUW, hWU⟩ := hU
  refine ⟨hn, M * U, ⟨W' * W, ?_, ?_⟩, ?_⟩
  · rw [Matrix.mul_assoc, mul_cancel' hUW, hMW]
  · rw [Matrix.mul_assoc, mul_cancel' hWM, hWU]
  · rw [hH, hG, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
section Basis
variable (Γ : ℕ → ℝ) (R : RandomizerCode) (A : Oracle) {n : ℕ} (G : ZMat n) (N b u : ℕ)
noncomputable def innerL (H : ZMat n) : PMF (Option (ZVec n)) :=
  firstSuccess (paddingTrial R A H N) (basisTrials n N b u)
noncomputable def gax : Option (ZMat n × ZMat n) → PMF (Option (ZVec n))
  | none => PMF.pure none
  | some (H, U) => (innerL R A N b u H).map (Option.map U.mulVec)
lemma axisLaw_eq : axisLaw R A G N b u = (finiteLaw R G (32*n)).bind (gax R A N b u) := by
  unfold axisLaw; congr 1
lemma gax_support (M : ZMat n) (hn : 0 < n) (hM : Unimodular M) (hG : G = Mᵀ * M)
    (hinner : ∀ H : ZMat n, ValidGram H → OneSided (innerL R A N b u H) (UnitAnswer H))
    (p : PMF (Option (ZMat n × ZMat n)))
    (hp : ∀ hu, p (some hu) ≠ 0 → Unimodular hu.2 ∧ hu.1 = hu.2.transpose * G * hu.2)
    (z : ZVec n) (hz : (p.bind (gax R A N b u)) (some z) ≠ 0) : qnorm G z = 1 := by
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hz
  obtain ⟨x, hx, hzx⟩ := hz
  rcases x with _ | ⟨H, U⟩
  · simp [gax] at hzx
  · simp only [gax, PMF.mem_support_map_iff] at hzx
    obtain ⟨y, hy, hyz⟩ := hzx
    rcases y with _ | a
    · simp at hyz
    · simp only [Option.map_some, Option.some.injEq] at hyz
      subst hyz
      obtain ⟨hU, hH⟩ := hp (H, U) ((PMF.mem_support_iff _ _).1 hx)
      dsimp only at hU hH
      have hv := valid_of_congr M G U H hn hM hG hU hH
      have ha := hinner H hv a ((PMF.mem_support_iff _ _).1 hy)
      unfold UnitAnswer at ha
      rw [qnorm_eq, hH, dot_congr] at ha
      rw [qnorm_eq]; exact ha
end Basis
theorem prob_basis (Γ : ℕ → ℝ) (R : RandomizerCode) (hR : FiniteImplementation R)
    {n : ℕ} (G : ZMat n) (hG : ValidGram G) (A : Oracle) (hA : CorrectOracle Γ A)
    (N : ℕ) (hnN : n ≤ N) (hΓN : 1 ≤ Γ N) (hpad : (n : ℝ) * Γ N ^ 2 / (N : ℝ) ≤ 1/4)
    (b u : ℕ) (hu : 0 < u) (hβ1 : errorBudget b u < 1) :
    OneSided (basisLaw R A G N b u) (BasisAnswer G) ∧
    Success (basisLaw R A G N b u) ≥ 1 - (errorBudget b u : ℝ)/2 := by
  classical
  obtain ⟨hn, M, hM, hGM⟩ := hG
  have hGv : ValidGram G := ⟨hn, M, hM, hGM⟩
  obtain ⟨W, hMW, hWM⟩ := hM
  have hM' : Unimodular M := ⟨W, hMW, hWM⟩
  set s := basisRounds n b u with hsdef
  set β' : ℚ := errorBudget b u / (64*n*s) with hβ'def
  have hs0 : 0 < s := by rw [hsdef]; unfold basisRounds; positivity
  have hβ0 : (0:ℚ) < errorBudget b u := by unfold errorBudget; positivity
  have hβ'0 : 0 < β' := by rw [hβ'def]; positivity
  have hβ'le : (β' : ℝ) ≤ 1/64 := by
    have h1 : β' ≤ 1/64 := by
      rw [hβ'def, div_le_iff₀ (by positivity)]
      have : (1:ℚ) ≤ n * s := by
        have : 1 ≤ n * s := Nat.one_le_iff_ne_zero.2 (by positivity)
        exact_mod_cast this
      nlinarith
    have h2 : (β' : ℝ) ≤ ((1/64 : ℚ) : ℝ) := Rat.cast_le.mpr h1
    have h3 : ((1/64 : ℚ) : ℝ) = 1/64 := by norm_num
    rw [h3] at h2; exact h2
  have hinner : ∀ H : ZMat n, ValidGram H →
      OneSided (innerL R A N b u H) (UnitAnswer H) ∧
      ((innerL R A N b u H) none).toReal ≤ (β' : ℝ)/2 := by
    intro H hH
    have h := prob_trials Γ R hR H hH A hA N hnN hΓN hpad β' hβ'0
      (8*N*(b+u+64*n+basisRounds n b u+10)) (trials_numeric n N b u hn hnN hu)
    exact ⟨h.1, none_le_of_success _ _ h.2⟩
  have hinner1 : ∀ H, ValidGram H → OneSided (innerL R A N b u H) (UnitAnswer H) :=
    fun H hH => (hinner H hH).1
  obtain ⟨-, hfsupp, μ, hμ, hTV⟩ := hR.2 n G hGv (32*n) (by positivity)
  set act := axisLaw R A G N b u with hact
  have hact' : act = (finiteLaw R G (32*n)).bind (gax R A N b u) := axisLaw_eq R A G N b u
  set νI := (μ.map some).bind (gax R A N b u) with hνI
  have hactsupp : ∀ z, act (some z) ≠ 0 → qnorm G z = 1 := by
    intro z hz; rw [hact'] at hz
    exact gax_support R A G N b u M hn hM' hGM hinner1 _ hfsupp z hz
  have hIsupp : ∀ z, νI (some z) ≠ 0 → qnorm G z = 1 := by
    intro z hz
    refine gax_support R A G N b u M hn hM' hGM hinner1 _ ?_ z hz
    intro hu' h; rw [map_some_apply] at h; exact hμ.1 hu' h
  have hIinv : ∀ V, Stabilizes G V → νI.map (Option.map V.mulVec) = νI := by
    intro V hV
    have hk : ∀ hu : ZMat n × ZMat n, (gax R A N b u (some hu)).map (Option.map V.mulVec) =
        gax R A N b u (some (hu.1, V * hu.2)) := by
      rintro ⟨H, U⟩
      simp only [gax, PMF.map_comp]
      congr 1; funext x; cases x <;> simp [mulVec_mulVec]
    rw [hνI, PMF.map_bind, PMF.bind_map, PMF.bind_map]
    have : ((fun a => PMF.map (Option.map V.mulVec) (gax R A N b u a)) ∘ some) =
        (fun hu => gax R A N b u (some hu)) ∘ (fun hu : ZMat n × ZMat n => (hu.1, V * hu.2)) := by
      funext hu; exact hk hu
    rw [this, ← PMF.bind_map, hμ.2 V hV]
    rfl
  have hInone : (νI none).toReal ≤ (β' : ℝ)/2 := by
    have hle : νI none ≤ ENNReal.ofReal ((β' : ℝ)/2) := by
      rw [hνI, PMF.bind_apply]
      calc ∑' x, (μ.map some) x * gax R A N b u x none
          ≤ ∑' x, (μ.map some) x * ENNReal.ofReal ((β' : ℝ)/2) := by
            refine ENNReal.tsum_le_tsum fun x => ?_
            by_cases h0 : (μ.map some) x = 0
            · simp [h0]
            · gcongr
              rcases x with _ | ⟨H, U⟩
              · simp [PMF.map_apply] at h0
              · rw [map_some_apply] at h0
                obtain ⟨hU, hH⟩ := hμ.1 (H, U) h0
                dsimp only at hU hH
                have hv := valid_of_congr M G U H hn hM' hGM hU hH
                simp only [gax, map_optionMap_none]
                exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _)
                  (by positivity)).2 (hinner H hv).2
        _ = ENNReal.ofReal ((β' : ℝ)/2) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hle)
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have haxis : ∀ i : Fin n, 1/(2*(n:ℝ)) ≤ (act.toOuterMeasure (axisSet M i)).toReal := by
    intro i
    have hl := axis_lower M W G hMW hWM hGM νI hIinv hIsupp i
    have hl' : 1 - (νI none).toReal ≤ n * (νI.toOuterMeasure (axisSet M i)).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (om_ne_top _ _)) hl
      rwa [ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
    have htv := tv_bind (finiteLaw R G (32*n)) (μ.map some) _ hTV (gax R A N b u) (axisSet M i)
    rw [prob_eq, prob_eq, ← hνI, ← hact'] at htv
    have h32 : (1 : ℝ) / ((32*n : ℕ) : ℝ) = 1/(32*n) := by push_cast; ring
    rw [h32] at htv
    have hI : (1 - (β':ℝ)/2)/n ≤ (νI.toOuterMeasure (axisSet M i)).toReal := by
      rw [div_le_iff₀ hnR]; linarith
    have : (1 - (β':ℝ)/2)/n - 1/(32*n) ≥ 1/(2*n) := by
      rw [ge_iff_le, div_sub_div _ _ (ne_of_gt hnR) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hβ'le) (le_of_lt (mul_pos hnR hnR)), mul_pos hnR hnR]
    linarith
  have hbasis_eq : basisLaw R A G N b u = (iid act s).map (finishBasis G) := rfl
  have hnone : ((basisLaw R A G N b u) none).toReal ≤ (n : ℝ) * (1 - 1/(2*(n:ℝ))) ^ s := by
    have hle : (basisLaw R A G N b u) none ≤
        ∑ i : Fin n, (iid act s).toOuterMeasure {l | ∀ x ∈ l, x ∉ axisSet M i} := by
      rw [hbasis_eq, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      refine le_trans ?_ (MeasureTheory.measure_iUnion_fintype_le _ _)
      apply PMF.toOuterMeasure_mono
      rintro l ⟨hl1, hl2⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hl1
      have hlsupp := iid_support act s l hl2
      by_contra hc
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_forall, not_not] at hc
      obtain ⟨A', hA'⟩ := finish_some hn M G hM' hGM l
        (fun z hz => hactsupp z ((PMF.mem_support_iff _ _).1 (hlsupp _ hz)))
        (fun i => by obtain ⟨x, hx, hxE⟩ := hc i; exact ⟨x, hx, hxE⟩)
      rw [hA'] at hl1; exact absurd hl1 (by simp)
    have hterm : ∀ i : Fin n, ((iid act s).toOuterMeasure {l | ∀ x ∈ l, x ∉ axisSet M i}).toReal
        ≤ (1 - 1/(2*(n:ℝ))) ^ s := by
      intro i
      rw [iid_avoid, om_compl, ENNReal.toReal_pow,
        ENNReal.toReal_sub_of_le (om_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
      have h1 := haxis i
      have h2 : (act.toOuterMeasure (axisSet M i)).toReal ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top (om_le_one act (axisSet M i)); simpa using this
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    have hsumtop : (∑ i : Fin n, (iid act s).toOuterMeasure {l | ∀ x ∈ l, x ∉ axisSet M i}) ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun i _ => om_ne_top _ _
    calc ((basisLaw R A G N b u) none).toReal
        ≤ (∑ i : Fin n, (iid act s).toOuterMeasure {l | ∀ x ∈ l, x ∉ axisSet M i}).toReal :=
          ENNReal.toReal_mono hsumtop hle
      _ = ∑ i : Fin n, ((iid act s).toOuterMeasure {l | ∀ x ∈ l, x ∉ axisSet M i}).toReal :=
          ENNReal.toReal_sum fun i _ => om_ne_top _ _
      _ ≤ ∑ _i : Fin n, (1 - 1/(2*(n:ℝ))) ^ s := Finset.sum_le_sum fun i _ => hterm i
      _ = (n : ℝ) * (1 - 1/(2*(n:ℝ))) ^ s := by simp
  refine ⟨?_, ?_⟩
  · intro A' hA'
    rw [hbasis_eq, ← PMF.mem_support_iff, PMF.mem_support_map_iff] at hA'
    obtain ⟨l, -, hl⟩ := hA'
    exact basisAnswer_of_finish G l A' hl
  · rw [success_eq]
    have hc := coupon_numeric n b u hn hu
    have : ((errorBudget b u : ℚ) : ℝ) = (u : ℝ) / 2^b := by unfold errorBudget; push_cast; ring
    rw [this]
    linarith
lemma map_affine_apply (p : PMF ℕ) (c : ℕ) (hc : c < 2) (j : ℕ) :
    (p.map (fun t => 2*t + c)) j = if j % 2 = c then p (j/2) else 0 := by
  rw [PMF.map_apply]
  split_ifs with h
  · rw [tsum_eq_single (j/2)]
    · rw [if_pos (by omega)]
    · intro t ht; rw [if_neg (by omega)]
  · refine ENNReal.tsum_eq_zero.2 fun t => ?_
    rw [if_neg (by omega)]
lemma uniformBits_apply (L j : ℕ) :
    uniformBits L j = if j < 2^L then (2⁻¹ : ℝ≥0∞)^L else 0 := by
  induction L generalizing j with
  | zero =>
    simp only [uniformBits, PMF.pure_apply, pow_zero]
    by_cases h : j = 0 <;> simp [h]
  | succ L ih =>
    simp only [uniformBits, PMF.bind_apply, tsum_bool, PMF.bernoulli_apply]
    simp only [Bool.false_eq_true, if_false, if_true, cond_false, cond_true]
    rw [map_affine_apply _ 0 (by norm_num), map_affine_apply _ 1 (by norm_num), ih]
    have hhalf : ((1 - (1/2 : NNReal) : NNReal) : ℝ≥0∞) = 2⁻¹ := by
      rw [tsub_eq_of_eq_add (add_halves (1:NNReal)).symm]; simp
    have hhalf' : ((1/2 : NNReal) : ℝ≥0∞) = 2⁻¹ := by simp
    rw [hhalf, hhalf']
    have hlt : j / 2 < 2^L ↔ j < 2^(L+1) := by rw [pow_succ]; omega
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · have hj1 : ¬ (j % 2 = 1) := by omega
      rw [if_pos hj, if_neg hj1]
      by_cases h : j / 2 < 2^L
      · rw [if_pos h, if_pos (hlt.1 h), pow_succ']; ring
      · rw [if_neg h, if_neg (fun h' => h (hlt.2 h'))]; ring
    · have hj0 : ¬ (j % 2 = 0) := by omega
      rw [if_neg hj0, if_pos hj]
      by_cases h : j / 2 < 2^L
      · rw [if_pos h, if_pos (hlt.1 h), pow_succ']; ring
      · rw [if_neg h, if_neg (fun h' => h (hlt.2 h'))]; ring
lemma idx_bits (n : ℕ) (hn : 0 < n) :
    2*n ≤ 2^((2*n-1).log2+1) ∧ 2^((2*n-1).log2+1) ≤ 4*n := by
  have h1 : 2*n-1 < 2^((2*n-1).log2+1) := Nat.lt_log2_self
  have h2 : 2^((2*n-1).log2) ≤ 2*n-1 := Nat.log2_self_le (by omega)
  constructor
  · omega
  · rw [pow_succ]; omega
noncomputable def idxDraw (n : ℕ) : PMF (Option ℕ) :=
  (uniformBits ((2*n-1).log2+1)).map fun j => if j < 2*n then some j else none
lemma indexLaw_eq (n r : ℕ) : indexLaw n r = firstSuccess (idxDraw n) r := rfl
lemma idxDraw_some (n : ℕ) (hn : 0 < n) (j : ℕ) :
    idxDraw n (some j) = if j < 2*n then (2⁻¹ : ℝ≥0∞)^((2*n-1).log2+1) else 0 := by
  unfold idxDraw
  rw [PMF.map_apply]
  have hb := idx_bits n hn
  split_ifs with h
  · rw [tsum_eq_single j]
    · rw [if_pos (by simp [h]), uniformBits_apply, if_pos (by omega)]
    · intro t ht; split_ifs with h1 h2 <;> simp_all
  · refine ENNReal.tsum_eq_zero.2 fun t => ?_
    split_ifs with h1 h2 <;> (try simp_all) <;> omega
lemma idxDraw_none (n : ℕ) (hn : 0 < n) : (idxDraw n none).toReal ≤ 1/2 := by
  have hb := idx_bits n hn
  set L := (2*n-1).log2+1
  have hsome : (idxDraw n).toOuterMeasure {x | x ≠ none} =
      ∑ j ∈ Finset.range (2*n), (2⁻¹ : ℝ≥0∞)^L := by
    unfold idxDraw
    rw [PMF.toOuterMeasure_map_apply]
    have : ((fun j => if j < 2*n then some j else none) ⁻¹' {x | x ≠ none}) =
        ((Finset.range (2*n) : Finset ℕ) : Set ℕ) := by
      ext j; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
      split_ifs with h <;> simp [h]
    rw [this, PMF.toOuterMeasure_apply_finset]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [uniformBits_apply, if_pos (lt_of_lt_of_le (Finset.mem_range.1 hj) hb.1)]
  rw [om_someSet, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsome
  have hval : ((2*n : ℕ) : ℝ≥0∞) * (2⁻¹)^L ≤ 1 := by
    rw [← hsome]; exact tsub_le_self
  have hn1 : idxDraw n none = 1 - ((2*n : ℕ) : ℝ≥0∞) * (2⁻¹)^L := by
    rw [← hsome, ENNReal.sub_sub_cancel ENNReal.one_ne_top (PMF.coe_le_one _ _)]
  rw [hn1, ENNReal.toReal_sub_of_le hval ENNReal.one_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_one, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]
  have h4 : (2:ℝ)^L ≤ 4*n := by exact_mod_cast hb.2
  have hpos : (0:ℝ) < 2^L := by positivity
  rw [inv_pow, ← div_eq_mul_inv, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
  push_cast; nlinarith
lemma idx_some (n r : ℕ) (hn : 0 < n) (j : ℕ) :
    indexLaw n r (some j) = if j < 2*n then indexLaw n r (some 0) else 0 := by
  rw [indexLaw_eq, fs_some, fs_some, idxDraw_some n hn, idxDraw_some n hn,
    if_pos (by omega : 0 < 2*n)]
  split_ifs <;> simp
lemma idx_none_le (n r : ℕ) (hn : 0 < n) : (indexLaw n r none).toReal ≤ (1/2)^r := by
  rw [indexLaw_eq, fs_none, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (idxDraw_none n hn) r
lemma idx_mass (n r : ℕ) (hn : 0 < n) :
    1 - indexLaw n r none = (2*n : ℝ≥0∞) * indexLaw n r (some 0) := by
  rw [← om_someSet]
  have hset : {x : Option ℕ | x ≠ none} ∩ (indexLaw n r).support =
      ((Finset.image some (Finset.range (2*n)) : Finset (Option ℕ)) : Set (Option ℕ)) ∩
        (indexLaw n r).support := by
    ext x
    cases x with
    | none => simp
    | some j =>
      by_cases hj : j < 2*n <;> simp [idx_some n r hn j, hj]
  rw [PMF.toOuterMeasure_apply_eq_of_inter_support_eq _ hset, PMF.toOuterMeasure_apply_finset,
    Finset.sum_image (Option.some_injective _).injOn,
    Finset.sum_congr rfl (fun j hj => by rw [idx_some n r hn j, if_pos (Finset.mem_range.1 hj)]),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring
lemma half_pow_le (δ : ℝ) (hδ : 0 < δ) (r : ℕ) (hr : Real.log (2/δ) / Real.log 2 ≤ r) :
    (1/2 : ℝ)^r ≤ δ/2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.log (2/δ) ≤ r * Real.log 2 := (div_le_iff₀ hl2).1 hr
  have h3 : 2/δ ≤ (2:ℝ)^r := by
    rw [← Real.exp_log (by positivity : (0:ℝ) < 2/δ),
      ← Real.exp_log (by positivity : (0:ℝ) < 2^r), Real.log_pow]
    exact Real.exp_le_exp.2 h2
  have h4 : 2 ≤ (2:ℝ)^r * δ := (div_le_iff₀ hδ).1 h3
  rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
  linarith
lemma basisUnit_eq {n : ℕ} (V : ZMat n) (j : ℕ) (hj : j/2 < n) :
    basisUnit V j = V *ᵥ Pi.single ⟨j/2, hj⟩ (if j % 2 = 0 then 1 else -1) := by
  classical
  funext i
  simp [basisUnit, hj, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
lemma basisUnit_eq' {n : ℕ} (V : ZMat n) (j : ℕ) (hj : j/2 < n) (i : Fin n) (s : ℤ)
    (h1 : j/2 = i.val) (h2 : (if j % 2 = 0 then (1:ℤ) else -1) = s) :
    basisUnit V j = V *ᵥ Pi.single i s := by
  rw [basisUnit_eq V j hj]
  subst h2
  congr 2
  exact Fin.ext h1
lemma qnorm_basis {n : ℕ} (G V : ZMat n) (hV : BasisAnswer G V) (w : ZVec n) :
    qnorm G (V *ᵥ w) = w ⬝ᵥ w := by
  rw [qnorm_eq, ← dot_congr, hV.2, Matrix.one_mulVec]
lemma unit_exists {n : ℕ} (G V : ZMat n) (hV : BasisAnswer G V) (z : ZVec n)
    (hz : UnitAnswer G z) : ∃ j, j < 2*n ∧ basisUnit V j = z := by
  obtain ⟨W, hVW, hWV⟩ := hV.1
  have hzV : z = V *ᵥ (W *ᵥ z) := by rw [Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec]
  have h1 : (W *ᵥ z) ⬝ᵥ (W *ᵥ z) = 1 := by
    rw [← qnorm_basis G V hV, ← hzV]; exact hz
  obtain ⟨i, s, hs, hw⟩ := signed_single_of_dot _ h1
  have hi := i.isLt
  refine ⟨2*i.val + (if s = 1 then 0 else 1), ?_, ?_⟩
  · split_ifs <;> omega
  · rw [hzV, hw]
    refine basisUnit_eq' V _ (by split_ifs <;> omega) i s (by split_ifs <;> omega) ?_
    rcases hs with rfl | rfl
    · simp
    · simp
lemma basisUnit_inj {n : ℕ} (G V : ZMat n) (hV : BasisAnswer G V) (j j' : ℕ)
    (hj : j < 2*n) (hj' : j' < 2*n) (h : basisUnit V j = basisUnit V j') : j = j' := by
  classical
  obtain ⟨W, hVW, hWV⟩ := hV.1
  have hj2 : j/2 < n := by omega
  have hj2' : j'/2 < n := by omega
  rw [basisUnit_eq V j hj2, basisUnit_eq V j' hj2'] at h
  have h2 := congrArg (fun x => W *ᵥ x) h
  simp only [Matrix.mulVec_mulVec, hWV, Matrix.one_mulVec] at h2
  have hs : (if j % 2 = 0 then (1:ℤ) else -1) ≠ 0 := by split_ifs <;> norm_num
  have hi := single_inj _ _ _ _ hs h2
  have hi' : j/2 = j'/2 := congrArg Fin.val hi
  rw [hi] at h2
  have hv := Pi.single_injective _ h2
  split_ifs at hv <;> omega
lemma sgb_none {n : ℕ} (V : ZMat n) (b : ℕ) :
    sampleGivenBasis V b none = indexLaw n (b-3) none := map_optionMap_none _ _
lemma sgb_unit {n : ℕ} (G V : ZMat n) (hn : 0 < n) (hV : BasisAnswer G V) (b : ℕ) (z : ZVec n)
    (hz : UnitAnswer G z) : sampleGivenBasis V b (some z) = indexLaw n (b-3) (some 0) := by
  obtain ⟨j0, hj0, hz0⟩ := unit_exists G V hV z hz
  unfold sampleGivenBasis
  rw [PMF.map_apply, tsum_eq_single (some j0)]
  · rw [if_pos (by rw [← hz0]; rfl), idx_some n _ hn, if_pos hj0]
  · intro x hx
    cases x with
    | none => simp
    | some j =>
      by_cases hj : j < 2*n
      · have : z ≠ basisUnit V j := by
          intro h
          exact hx (by rw [basisUnit_inj G V hV j j0 hj hj0 (h.symm.trans hz0.symm)])
        rw [if_neg (by simpa using this)]
      · rw [idx_some n _ hn, if_neg hj]; simp
lemma sgb_onesided {n : ℕ} (G V : ZMat n) (hn : 0 < n) (hV : BasisAnswer G V) (b : ℕ) :
    OneSided (sampleGivenBasis V b) (UnitAnswer G) := by
  intro z hz
  rw [← PMF.mem_support_iff] at hz
  unfold sampleGivenBasis at hz
  rw [PMF.support_map] at hz
  obtain ⟨x, hx, hxz⟩ := hz
  cases x with
  | none => simp at hxz
  | some j =>
    have hj : j < 2*n := by
      by_contra hj
      rw [PMF.mem_support_iff, idx_some n _ hn, if_neg hj] at hx; exact hx rfl
    have hzj : basisUnit V j = z := by simpa using hxz
    rw [← hzj, basisUnit_eq V j (by omega)]
    unfold UnitAnswer
    rw [qnorm_basis G V hV, single_dot_single, if_pos rfl]
    split_ifs <;> norm_num
lemma two_n_ne_zero (n : ℕ) (hn : 0 < n) : (2*n : ℝ≥0∞) ≠ 0 :=
  mul_ne_zero two_ne_zero (by exact_mod_cast hn.ne')
lemma two_n_ne_top (n : ℕ) : (2*n : ℝ≥0∞) ≠ ∞ :=
  ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n)
lemma sgb_uniform {n : ℕ} (G V : ZMat n) (hn : 0 < n) (hV : BasisAnswer G V) (b : ℕ) :
    UniformUnits G (sampleGivenBasis V b) := by
  refine ⟨sgb_onesided G V hn hV b, fun z hz => ?_⟩
  rw [sgb_unit G V hn hV b z hz, mass_eq, om_someSet, sgb_none, idx_mass n _ hn]
  exact (ENNReal.eq_div_iff (two_n_ne_zero n hn) (two_n_ne_top n)).mpr rfl
noncomputable def kS {n : ℕ} (b : ℕ) : Option (ZMat n) → PMF (Option (ZVec n))
  | none => PMF.pure none
  | some V => sampleGivenBasis V b
lemma samplerLaw_eq (R : RandomizerCode) (A : Oracle) {n : ℕ} (G : ZMat n) (N b u : ℕ) :
    samplerLaw R A G N b u = (basisLaw R A G N b u).bind (kS b) := by
  unfold samplerLaw; congr 1
lemma tsum_opt {α : Type} (W : PMF (Option α)) (g : Option α → ℝ≥0∞) (κ : ℝ≥0∞)
    (h0 : g none = 0) (h1 : ∀ a, W (some a) ≠ 0 → g (some a) = κ) :
    ∑' x, W x * g x = κ * (1 - W none) := by
  have : ∀ x, W x * g x = κ * Set.indicator {x | x ≠ none} W x := by
    intro x
    cases x with
    | none => simp [h0]
    | some a =>
      rw [Set.indicator_of_mem (by simp)]
      by_cases ha : W (some a) = 0
      · simp [ha]
      · rw [h1 a ha]; ring
  simp_rw [this]
  rw [ENNReal.tsum_mul_left, ← PMF.toOuterMeasure_apply, om_someSet]
theorem prob_sampler (Γ : ℕ → ℝ) (R : RandomizerCode) (hR : FiniteImplementation R)
    {n : ℕ} (G : ZMat n) (hG : ValidGram G) (A : Oracle) (hA : CorrectOracle Γ A)
    (N : ℕ) (hnN : n ≤ N) (hΓN : 1 ≤ Γ N) (hpad : (n : ℝ) * Γ N ^ 2 / (N : ℝ) ≤ 1/4)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (b u : ℕ) (hb : b = ⌈Real.log (2/δ) / Real.log 2⌉₊ + 3) (hu : 0 < u)
    (hβ1 : errorBudget b u < 1) (hβδ : (errorBudget b u : ℝ) ≤ δ) :
    Success (samplerLaw R A G N b u) ≥ 1 - δ ∧ UniformUnits G (samplerLaw R A G N b u) ∧
    (∀ V₀ : ZMat n, BasisAnswer G V₀ →
      UniformUnits G (sampleGivenBasis V₀ b) ∧ Success (sampleGivenBasis V₀ b) ≥ 1 - δ/2) := by
  have hn : 0 < n := hG.1
  obtain ⟨hW1, hW2⟩ := prob_basis Γ R hR G hG A hA N hnN hΓN hpad b u hu hβ1
  have hlog : Real.log (2/δ) / Real.log 2 ≤ ((b-3 : ℕ) : ℝ) := by
    rw [show b - 3 = ⌈Real.log (2/δ) / Real.log 2⌉₊ by omega]; exact Nat.le_ceil _
  have hp0 : (indexLaw n (b-3) none).toReal ≤ δ/2 :=
    (idx_none_le n (b-3) hn).trans (half_pow_le δ hδ0 _ hlog)
  have hWn : (basisLaw R A G N b u none).toReal ≤ δ/2 := by
    have := none_le_of_success _ _ hW2; linarith
  have hS := samplerLaw_eq R A G N b u
  have hmass : (samplerLaw R A G N b u).toOuterMeasure {x | x ≠ none} =
      (1 - indexLaw n (b-3) none) * (1 - basisLaw R A G N b u none) := by
    rw [hS, PMF.toOuterMeasure_bind_apply]
    refine tsum_opt _ _ _ (by simp [kS, PMF.toOuterMeasure_pure_apply]) fun V _ => ?_
    simp only [kS]; rw [om_someSet, sgb_none]
  have hunit : ∀ z, UnitAnswer G z → samplerLaw R A G N b u (some z) =
      indexLaw n (b-3) (some 0) * (1 - basisLaw R A G N b u none) := by
    intro z hz
    rw [hS, PMF.bind_apply]
    refine tsum_opt _ _ _ (by simp [kS]) fun V hV => ?_
    simp only [kS]; exact sgb_unit G V hn (hW1 V hV) b z hz
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · unfold Success
    rw [prob_eq, hmass, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
    have ha := (indexLaw n (b-3) none).toReal_nonneg
    have hw := (basisLaw R A G N b u none).toReal_nonneg
    nlinarith [mul_nonneg ha hw]
  · intro z hz
    rw [← PMF.mem_support_iff, hS, PMF.mem_support_bind_iff] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    cases x with
    | none => simp [kS] at hzx
    | some V =>
      rw [PMF.mem_support_iff] at hx hzx
      exact sgb_onesided G V hn (hW1 V hx) b z hzx
  · intro z hz
    rw [hunit z hz, mass_eq, hmass, idx_mass n _ hn]
    refine (ENNReal.eq_div_iff (two_n_ne_zero n hn) (two_n_ne_top n)).mpr ?_
    ring
  · intro V₀ hV₀
    refine ⟨sgb_uniform G V₀ hn hV₀ b, ?_⟩
    rw [success_eq, sgb_none]; linarith
end ZLIPPadding.Padding.F4
end


