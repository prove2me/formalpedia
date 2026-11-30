-- Prove2me | solution 1 for EllipsoidGLS.Rounded.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:14:02.737138+00:00
-- url     : https://prove2.me/submissions/ca4f4634-7ffb-4ecd-b62e-485d3747e969

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run

open Matrix EllipsoidGLS.Rounded

namespace L21

lemma dot_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

lemma symm_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (u w : Fin n → ℝ) :
    w ⬝ᵥ A *ᵥ u = u ⬝ᵥ A *ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

lemma form_add_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (u w : Fin n → ℝ)
    (t : ℝ) : (u + t • w) ⬝ᵥ A *ᵥ (u + t • w) =
      (w ⬝ᵥ A *ᵥ w) * (t * t) + (2 * (u ⬝ᵥ A *ᵥ w)) * t + u ⬝ᵥ A *ᵥ u := by
  have h := symm_form A hA u w
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [h]; ring

/-- Cauchy–Schwarz for a symmetric positive semidefinite quadratic form. -/
lemma cs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hpsd : ∀ v, 0 ≤ v ⬝ᵥ A *ᵥ v) (u w : Fin n → ℝ) :
    (u ⬝ᵥ A *ᵥ w) ^ 2 ≤ (u ⬝ᵥ A *ᵥ u) * (w ⬝ᵥ A *ᵥ w) := by
  have := discrim_le_zero (K := ℝ) (a := w ⬝ᵥ A *ᵥ w) (b := 2 * (u ⬝ᵥ A *ᵥ w))
    (c := u ⬝ᵥ A *ᵥ u) (fun t => by rw [← form_add_smul A hA u w t]; exact hpsd _)
  unfold discrim at this; nlinarith

lemma dot_cs {n : ℕ} (u w : Fin n → ℝ) : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
  have := cs 1 isSymm_one (fun v => by simpa using dot_self_nonneg v) u w
  simpa using this

lemma euclNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ euclNorm v := Real.sqrt_nonneg _

lemma euclNorm_sq {n : ℕ} (v : Fin n → ℝ) : euclNorm v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dot_self_nonneg v)

lemma euclNorm_add_le {n : ℕ} (u w : Fin n → ℝ) :
    euclNorm (u + w) ≤ euclNorm u + euclNorm w := by
  have h1 := euclNorm_sq u; have h2 := euclNorm_sq w; have hcs := dot_cs u w
  have hu := euclNorm_nonneg u; have hw := euclNorm_nonneg w
  have huw : u ⬝ᵥ w ≤ euclNorm u * euclNorm w := by
    have : (u ⬝ᵥ w) ^ 2 ≤ (euclNorm u * euclNorm w) ^ 2 := by rw [mul_pow, h1, h2]; exact hcs
    nlinarith [mul_nonneg hu hw]
  rw [show euclNorm u + euclNorm w = Real.sqrt ((euclNorm u + euclNorm w) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  have : (u + w) ⬝ᵥ (u + w) = u ⬝ᵥ u + 2 * (u ⬝ᵥ w) + w ⬝ᵥ w := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_comm w u]; ring
  rw [this]; nlinarith

lemma euclNorm_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : euclNorm (c • v) = |c| * euclNorm v := by
  unfold euclNorm
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

lemma euclNorm_le_of_abs_le {n : ℕ} (e : Fin n → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (he : ∀ i, |e i| ≤ η) : euclNorm e ≤ Real.sqrt n * η := by
  unfold euclNorm
  have : e ⬝ᵥ e ≤ n * η ^ 2 := by
    calc e ⬝ᵥ e = ∑ i, e i * e i := rfl
      _ ≤ ∑ _i : Fin n, η ^ 2 := Finset.sum_le_sum fun i _ => by
          have := he i
          nlinarith [abs_nonneg (e i), sq_abs (e i)]
      _ = n * η ^ 2 := by simp
  calc Real.sqrt (e ⬝ᵥ e) ≤ Real.sqrt (n * η ^ 2) := Real.sqrt_le_sqrt this
    _ = Real.sqrt n * η := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hη]

/-- Entrywise perturbation bound for a quadratic form. -/
lemma round_form {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hD : ∀ i j, |D i j| ≤ η) (v : Fin n → ℝ) :
    |v ⬝ᵥ D *ᵥ v| ≤ n * η * (v ⬝ᵥ v) := by
  have h1 : |v ⬝ᵥ D *ᵥ v| ≤ η * (∑ i, |v i|) ^ 2 := by
    simp only [dotProduct, mulVec]
    calc |∑ i, v i * ∑ j, D i j * v j| ≤ ∑ i, |v i * ∑ j, D i j * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |v i| * η * |v j| := by
          apply Finset.sum_le_sum; intro i _
          rw [abs_mul]
          calc |v i| * |∑ j, D i j * v j| ≤ |v i| * ∑ j, η * |v j| := by
                apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hD i j) (abs_nonneg _)
            _ = ∑ j, |v i| * η * |v j| := by rw [Finset.mul_sum]; congr 1; ext j; ring
      _ = η * (∑ i, |v i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]; congr 1; ext i
          rw [Finset.mul_sum]; congr 1; ext j; ring
  have h2 : (∑ i, |v i|) ^ 2 ≤ n * (v ⬝ᵥ v) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) (fun i => |v i|)
    have hv : v ⬝ᵥ v = ∑ i, |v i| ^ 2 := by simp [dotProduct, sq]
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    rw [hv]; exact this
  calc |v ⬝ᵥ D *ᵥ v| ≤ η * (∑ i, |v i|) ^ 2 := h1
    _ ≤ η * (n * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left h2 hη
    _ = n * η * (v ⬝ᵥ v) := by ring

lemma posDef_of_lower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (m : ℝ)
    (hm : 0 < m) (hlo : ∀ v, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v) : A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hA) (fun x hx => ?_)
  rw [star_trivial]
  have : 0 < x ⬝ᵥ x := by
    rcases Function.ne_iff.mp hx with ⟨i, hi⟩
    have h0 : 0 < x i * x i := mul_self_pos.mpr (by simpa using hi)
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
        (Finset.mem_univ i))
  nlinarith [hlo x]


lemma astar_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a v : Fin n → ℝ)
    (hq : 0 < a ⬝ᵥ A *ᵥ a) :
    v ⬝ᵥ Astar A a *ᵥ v = (2 * (n:ℝ) ^ 2 + 3) / (2 * (n:ℝ) ^ 2) *
      (v ⬝ᵥ A *ᵥ v - 2 / ((n:ℝ) + 1) * ((v ⬝ᵥ A *ᵥ a) ^ 2 / (a ⬝ᵥ A *ᵥ a))) := by
  have hb : v ⬝ᵥ bvec A a = (Real.sqrt (a ⬝ᵥ A *ᵥ a))⁻¹ * (v ⬝ᵥ A *ᵥ a) := by
    simp [bvec, dotProduct_smul]
  have hvb : vecMulVec (bvec A a) (bvec A a) *ᵥ v = (bvec A a ⬝ᵥ v) • bvec A a := by
    rw [vecMulVec_mulVec, op_smul_eq_smul]
  simp only [Astar, smul_mulVec, sub_mulVec, hvb, dotProduct_smul, dotProduct_sub,
    smul_eq_mul]
  rw [dotProduct_comm (bvec A a) v, hb]
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt (a ⬝ᵥ A *ᵥ a) := ⟨_, rfl⟩
  have hs : t ^ 2 = a ⬝ᵥ A *ᵥ a := by rw [ht]; exact Real.sq_sqrt hq.le
  have htp : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr hq
  rw [← ht, ← hs]
  field_simp

lemma num_s {x : ℝ} (hx : 2 ≤ x) : (2 * x ^ 2 + 3) / (2 * x ^ 2) ≤ 11 / 8 := by
  rw [div_le_iff₀ (by positivity)]; nlinarith

lemma num_s1 {x : ℝ} (hx : 2 ≤ x) :
    1 / 3 ≤ (2 * x ^ 2 + 3) / (2 * x ^ 2) * (1 - 2 / (x + 1)) := by
  have h1 : 1 - 2 / (x + 1) = (x - 1) / (x + 1) := by field_simp; ring
  rw [h1, div_mul_div_comm, le_div_iff₀ (by positivity)]; nlinarith

/-- One update multiplies the quadratic form by a factor in `[1/3, 11/8]`. -/
lemma astar_bounds {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hpsd : ∀ v, 0 ≤ v ⬝ᵥ A *ᵥ v) (a : Fin n → ℝ) (hq : 0 < a ⬝ᵥ A *ᵥ a) (v : Fin n → ℝ) :
    1 / 3 * (v ⬝ᵥ A *ᵥ v) ≤ v ⬝ᵥ Astar A a *ᵥ v ∧
      v ⬝ᵥ Astar A a *ᵥ v ≤ 11 / 8 * (v ⬝ᵥ A *ᵥ v) := by
  rw [astar_form A a v hq]
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  set s := (2 * (n:ℝ) ^ 2 + 3) / (2 * (n:ℝ) ^ 2) with hs_def
  set γ := 2 / ((n:ℝ) + 1) with hγ
  set Q := v ⬝ᵥ A *ᵥ v
  have hQ : 0 ≤ Q := hpsd v
  have hcs := cs A hA hpsd v a
  set t := (v ⬝ᵥ A *ᵥ a) ^ 2 / (a ⬝ᵥ A *ᵥ a) with ht_def
  have ht0 : 0 ≤ t := div_nonneg (sq_nonneg _) hq.le
  have htQ : t ≤ Q := by rw [ht_def, div_le_iff₀ hq]; exact hcs
  have hs1 := num_s1 hx
  have hs2 := num_s hx
  have hs0 : 0 ≤ s := by positivity
  have hγ0 : 0 ≤ γ := by positivity
  have hsγ : 0 ≤ s * γ := mul_nonneg hs0 hγ0
  constructor
  · nlinarith [mul_nonneg hsγ (sub_nonneg.mpr htQ), mul_nonneg (sub_nonneg.mpr hs1) hQ]
  · nlinarith [mul_nonneg hsγ ht0, mul_nonneg (sub_nonneg.mpr hs2) hQ]

/-- `‖b‖ ≤ √M` when `A ≤ M I`. -/
lemma bvec_norm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hpsd : ∀ v, 0 ≤ v ⬝ᵥ A *ᵥ v) (M : ℝ) (hup : ∀ v, v ⬝ᵥ A *ᵥ v ≤ M * (v ⬝ᵥ v))
    (a : Fin n → ℝ) (hq : 0 < a ⬝ᵥ A *ᵥ a) : euclNorm (bvec A a) ≤ Real.sqrt M := by
  set w := A *ᵥ a
  set q := a ⬝ᵥ A *ᵥ a
  have hW0 : 0 ≤ w ⬝ᵥ w := dot_self_nonneg w
  have hWq : w ⬝ᵥ w ≤ M * q := by
    have h1 := cs A hA hpsd w a
    have h2 := hup w
    have h3 : (w ⬝ᵥ A *ᵥ a) = w ⬝ᵥ w := rfl
    rw [h3] at h1
    by_cases hW : w ⬝ᵥ w = 0
    · have hM : 0 < M := by
        by_contra hc; push Not at hc
        nlinarith [hup a, dot_self_nonneg a]
      rw [hW]; positivity
    · have hWp : 0 < w ⬝ᵥ w := lt_of_le_of_ne hW0 (Ne.symm hW)
      have : (w ⬝ᵥ w) * (w ⬝ᵥ w) ≤ (w ⬝ᵥ w) * (M * q) := by nlinarith
      exact le_of_mul_le_mul_left this hWp
  unfold euclNorm
  apply Real.sqrt_le_sqrt
  have hb : bvec A a ⬝ᵥ bvec A a = (w ⬝ᵥ w) / q := by
    simp only [bvec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt q := ⟨_, rfl⟩
    have hs : t ^ 2 = q := by rw [ht]; exact Real.sq_sqrt hq.le
    have htp : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr hq
    change (Real.sqrt q)⁻¹ * ((Real.sqrt q)⁻¹ * (w ⬝ᵥ w)) = (w ⬝ᵥ w) / q
    rw [← ht, ← hs]; field_simp
  rw [hb, div_le_iff₀ hq]; exact hWq

/-- Generic one-step lemma: bounds on the rounded update `A'`, `x'`. -/
lemma step {n : ℕ} (hn : 2 ≤ n) (A A' : Matrix (Fin n) (Fin n) ℝ) (a x x' : Fin n → ℝ)
    (m M η : ℝ) (hAs : A.IsSymm) (hm : 0 < m) (hlo : ∀ v, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v)
    (hup : ∀ v, v ⬝ᵥ A *ᵥ v ≤ M * (v ⬝ᵥ v)) (ha : 1 ≤ a ⬝ᵥ a) (hη : 0 ≤ η)
    (hA' : ∀ i j, |A' i j - Astar A a i j| ≤ η) (hx' : ∀ i, |x' i - xstar x A a i| ≤ η) :
    (∀ v, (m / 3 - n * η) * (v ⬝ᵥ v) ≤ v ⬝ᵥ A' *ᵥ v) ∧
    (∀ v, v ⬝ᵥ A' *ᵥ v ≤ (11 / 8 * M + n * η) * (v ⬝ᵥ v)) ∧
    euclNorm x' ≤ euclNorm x + Real.sqrt M / 3 + Real.sqrt n * η := by
  have hpsd : ∀ v, 0 ≤ v ⬝ᵥ A *ᵥ v := fun v =>
    le_trans (mul_nonneg hm.le (dot_self_nonneg v)) (hlo v)
  have hq : 0 < a ⬝ᵥ A *ᵥ a := by nlinarith [hlo a]
  have hsplit : ∀ v, v ⬝ᵥ A' *ᵥ v = v ⬝ᵥ Astar A a *ᵥ v + v ⬝ᵥ (A' - Astar A a) *ᵥ v := by
    intro v; rw [← dotProduct_add, ← add_mulVec]; congr 2; abel
  have hround : ∀ v, |v ⬝ᵥ (A' - Astar A a) *ᵥ v| ≤ n * η * (v ⬝ᵥ v) := fun v =>
    round_form _ η hη (fun i j => by simpa using hA' i j) v
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · have h1 := (astar_bounds hn A hAs hpsd a hq v).1
    have h2 := hlo v
    have h3 := (abs_le.mp (hround v)).1
    rw [hsplit]; nlinarith
  · have h1 := (astar_bounds hn A hAs hpsd a hq v).2
    have h2 := hup v
    have h3 := (abs_le.mp (hround v)).2
    rw [hsplit]; nlinarith
  · have hx'eq : x' = xstar x A a + (x' - xstar x A a) := by abel
    have he : euclNorm (x' - xstar x A a) ≤ Real.sqrt n * η :=
      euclNorm_le_of_abs_le _ η hη (fun i => by simpa using hx' i)
    have hb := bvec_norm_le A hAs hpsd M hup a hq
    have hxs : euclNorm (xstar x A a) ≤ euclNorm x + Real.sqrt M / 3 := by
      unfold xstar
      refine (euclNorm_add_le _ _).trans ?_
      rw [euclNorm_smul]
      have hx2 : (2:ℝ) ≤ n := by exact_mod_cast hn
      have hc : |1 / ((n:ℝ) + 1)| ≤ 1 / 3 := by
        rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have := euclNorm_nonneg (bvec A a)
      have hM0 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
      nlinarith [abs_nonneg (1 / ((n:ℝ) + 1))]
    rw [hx'eq]
    refine (euclNorm_add_le _ _).trans ?_
    linarith


lemma nat_bound (n N : ℕ) (hnN : n ≤ N) (h2 : 2 ≤ N) : 12 * n * 4 ^ N ≤ 2 ^ (5 * N) := by
  have h1 : 12 * n ≤ 2 ^ (3 * N) := by
    have hlt : N < 2 ^ N := Nat.lt_two_pow_self
    calc 12 * n ≤ 16 * 2 ^ N := by omega
      _ = 2 ^ (N + 4) := by rw [pow_add]; ring
      _ ≤ 2 ^ (3 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 12 * n * 4 ^ N ≤ 2 ^ (3 * N) * 4 ^ N := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (5 * N) := by
      rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring

end L21

open L21 in
theorem solution
    {n : ℕ} (hn : 2 ≤ n) (K : Set (Fin n → ℝ)) (a₀ c : Fin n → ℝ) (r R ε : ℝ)
    (hK : IsConvexBody K a₀ r R) (hc : 1 ≤ euclNorm c) (hε : 0 < ε) (hεr : ε < r)
    (hR : 1 ≤ R)
    (N : ℕ) (hN : N = itN n R r ε c)
    (x : ℕ → Fin n → ℝ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (feas : ℕ → Prop)
    (a d : ℕ → Fin n → ℝ)
    (hrun : IsRoundedRun K c a₀ R (itDelta n N R) (itP N) N x A feas a d) :
    ∀ k ≤ N, (A k).PosDef ∧
      euclNorm (x k) ≤ euclNorm a₀ + R * 2 ^ k ∧
      (∀ v : Fin n → ℝ, v ⬝ᵥ (A k).mulVec v ≤ R ^ 2 * 2 ^ k * (v ⬝ᵥ v)) ∧
      (∀ v : Fin n → ℝ, R ^ 2 * (4 : ℝ) ^ (-(k : ℤ)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A k).mulVec v) := by
  obtain ⟨_, _, hr, hrR, _, _⟩ := hK
  -- numerics on N
  have hX : 1 < 2 * R ^ 2 * euclNorm c / (r * ε) := by
    rw [one_lt_div (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hεr hr, mul_le_mul hrR hrR hr.le (by linarith)]
  have hC : 0 < ⌈Real.log (2 * R ^ 2 * euclNorm c / (r * ε))⌉₊ :=
    Nat.ceil_pos.mpr (Real.log_pos hX)
  have hN4 : 4 * n ^ 2 ≤ N := by rw [hN, itN]; exact Nat.le_mul_of_pos_right _ hC
  have hnN : n ≤ N := by nlinarith
  have h2N : 2 ≤ N := by nlinarith
  have hnat := nat_bound n N hnN h2N
  set η : ℝ := (2:ℝ) ^ (-(itP N : ℤ)) with hη_def
  have hηeq : η = ((2:ℝ) ^ (5 * N))⁻¹ := by
    rw [hη_def, itP, _root_.zpow_neg, ← zpow_natCast]
  have hη0 : 0 ≤ η := by rw [hηeq]; positivity
  have hF1 : 12 * n * η ≤ ((4:ℝ) ^ N)⁻¹ := by
    rw [hηeq, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact_mod_cast hnat
  have h4N1 : ((4:ℝ) ^ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hn1 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hsqn : Real.sqrt n ≤ n := by
    calc Real.sqrt n ≤ Real.sqrt ((n:ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = n := Real.sqrt_sq (by positivity)
  -- the invariant with `(4^k)⁻¹`
  have key : ∀ k ≤ N, (A k).PosDef ∧
      euclNorm (x k) ≤ euclNorm a₀ + R * 2 ^ k ∧
      (∀ v : Fin n → ℝ, v ⬝ᵥ (A k).mulVec v ≤ R ^ 2 * 2 ^ k * (v ⬝ᵥ v)) ∧
      (∀ v : Fin n → ℝ, R ^ 2 * ((4 : ℝ) ^ k)⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A k).mulVec v) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hform : ∀ v : Fin n → ℝ, v ⬝ᵥ (A 0).mulVec v = R ^ 2 * (v ⬝ᵥ v) := by
        intro v; rw [hrun.2.1, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine posDef_of_lower _ ?_ (R ^ 2) (by positivity) (fun v => (hform v).ge)
        rw [hrun.2.1]; exact isSymm_one.smul _
      · rw [hrun.1]; simp only [pow_zero, mul_one]; linarith
      · intro v; rw [hform]; simp
      · intro v; rw [hform]; simp
    | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      obtain ⟨hPD, hxk, hup, hlo⟩ := ih hkN.le
      obtain ⟨hor, hxr, hAr, hsym⟩ := hrun.2.2 k hkN
      have hAs : (A k).IsSymm := isHermitian_iff_isSymm.mp hPD.isHermitian
      have ha : 1 ≤ a k ⬝ᵥ a k := by
        rcases hor with ⟨_, _, hak⟩ | ⟨_, hd, _, hak⟩
        · rw [hak, ← euclNorm_sq]; exact one_le_pow₀ hc
        · rw [hak, neg_dotProduct, dotProduct_neg, neg_neg, ← euclNorm_sq]; exact one_le_pow₀ hd
      set m : ℝ := R ^ 2 * ((4:ℝ) ^ k)⁻¹ with hm_def
      set M : ℝ := R ^ 2 * 2 ^ k with hM_def
      have h4k : ((4:ℝ) ^ N)⁻¹ ≤ ((4:ℝ) ^ k)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hkN.le)
      have hm0 : 0 < m := by positivity
      have hmN : ((4:ℝ) ^ N)⁻¹ ≤ m :=
        h4k.trans (le_mul_of_one_le_left (by positivity) hR2)
      have h2k : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hR2 h2k
      obtain ⟨hlo', hup', hx'⟩ := step hn (A k) (A (k + 1)) (a k) (x k) (x (k + 1)) m M η hAs
        hm0 hlo hup ha hη0 hAr hxr
      have h12 : 12 * (n * η) ≤ m := by linarith
      have hnη : n * η ≤ 1 / 12 := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine posDef_of_lower _ hsym (m / 3 - n * η) (by linarith) hlo'
      · have hMle : M ≤ (R * 2 ^ k) ^ 2 := by
          rw [hM_def, mul_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        have hsM : Real.sqrt M ≤ R * 2 ^ k := by
          calc Real.sqrt M ≤ Real.sqrt ((R * 2 ^ k) ^ 2) := Real.sqrt_le_sqrt hMle
            _ = R * 2 ^ k := Real.sqrt_sq (by positivity)
        have hRk : 1 ≤ R * 2 ^ k := one_le_mul_of_one_le_of_one_le hR h2k
        have h1 : Real.sqrt n * η ≤ n * η := mul_le_mul_of_nonneg_right hsqn hη0
        have h2 : R * 2 ^ (k + 1) = 2 * (R * 2 ^ k) := by rw [pow_succ (2:ℝ) k]; ring
        rw [h2]; linarith
      · intro v
        have hv := dot_self_nonneg v
        have : 11 / 8 * M + n * η ≤ R ^ 2 * 2 ^ (k + 1) := by
          have h2 : R ^ 2 * 2 ^ (k + 1) = 2 * M := by rw [hM_def, pow_succ (2:ℝ) k]; ring
          rw [h2]; linarith
        exact (hup' v).trans (mul_le_mul_of_nonneg_right this hv)
      · intro v
        have hv := dot_self_nonneg v
        have : R ^ 2 * ((4:ℝ) ^ (k + 1))⁻¹ ≤ m / 3 - n * η := by
          have h2 : R ^ 2 * ((4:ℝ) ^ (k + 1))⁻¹ = m / 4 := by
            rw [hm_def, pow_succ (4:ℝ) k, mul_inv]; ring
          rw [h2]; linarith
        exact (mul_le_mul_of_nonneg_right this hv).trans (hlo' v)
  intro k hk
  obtain ⟨h1, h2, h3, h4⟩ := key k hk
  refine ⟨h1, h2, h3, fun v => ?_⟩
  rw [_root_.zpow_neg, zpow_natCast]; exact h4 v
