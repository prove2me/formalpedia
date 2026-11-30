-- Prove2me | solution 1 for CyclicForrelation.Even.Supplement.cap_constant_abs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:42:18.300621+00:00
-- url     : https://prove2.me/submissions/29641244-1e29-4d58-92f6-bcc658be02bb

import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap


namespace CyclicForrelation.Even.Supplement.Aux_L7
open CyclicForrelation.Even CyclicForrelation.Even.Supplement

/-- The sign (-1)^x of an element of F₂. -/
def zs (x : ZMod 2) : ℝ := if x = 1 then -1 else 1

theorem z01 : (0 : ZMod 2) ≠ 1 := by decide
theorem z11 : (1 : ZMod 2) + 1 = 0 := by decide

theorem zs_add (x y : ZMod 2) : zs (x + y) = zs x * zs y := by
  have h0 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  by_cases hx : x = 1 <;> by_cases hy : y = 1
  · subst hx; subst hy; simp [zs, z11]
  · rw [h0 y hy]; subst hx; simp [zs]
  · rw [h0 x hx]; subst hy; simp [zs]
  · rw [h0 x hx, h0 y hy]; simp [zs]

theorem zs_zero : zs 0 = 1 := by simp [zs]
theorem zs_one : zs 1 = -1 := by simp [zs]

theorem signValue_decide (x : ZMod 2) : signValue (decide (x = 1)) = zs x := by
  unfold signValue zs; by_cases h : x = 1 <;> simp [h]

theorem signValue_xor (a b : Bool) : signValue (Bool.xor a b) = signValue a * signValue b := by
  cases a <;> cases b <;> simp [signValue]

/-- Parity p(x) = Σ_i x_i. -/
def par {n : ℕ} (x : Cube n) : ZMod 2 := ∑ i, x i

theorem par_cons {n : ℕ} (x : ZMod 2) (s : Cube n) :
    par (Fin.cons x s : Cube (n + 1)) = x + par s := by
  simp [par, Fin.sum_univ_succ]

theorem dot_cons {n : ℕ} (x y : ZMod 2) (s t : Cube n) :
    binaryDot (Fin.cons x s : Cube (n + 1)) (Fin.cons y t) = x * y + binaryDot s t := by
  simp [binaryDot, Fin.sum_univ_succ]

theorem qe_cons {n : ℕ} (x : ZMod 2) (s : Cube n) :
    quadraticExponent (Fin.cons x s : Cube (n + 1)) = x * par s + quadraticExponent s := by
  unfold quadraticExponent par
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, lt_self_iff_false, if_false, Fin.cons_zero, Fin.cons_succ,
    Fin.succ_lt_succ_iff, Fin.succ_pos, if_true, zero_add, Finset.mul_sum]
  simp [not_lt_of_gt (Fin.succ_pos _)]

theorem sum_cube_succ {n : ℕ} (f : Cube (n + 1) → ℝ) :
    ∑ x, f x = ∑ a : ZMod 2, ∑ s : Cube n, f (Fin.cons a s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ZMod 2)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem cons_add' {n : ℕ} (x y : ZMod 2) (s t : Cube n) :
    (Fin.cons x s : Cube (n + 1)) + Fin.cons y t = Fin.cons (x + y) (s + t) := by
  funext i; refine Fin.cases ?_ ?_ i <;> simp

/-- The quadratic identity q(x+y) = q(x)+q(y)+p(x)p(y)+x·y. -/
theorem qe_add : ∀ {n : ℕ} (x y : Cube n),
    quadraticExponent (x + y) = quadraticExponent x + quadraticExponent y + par x * par y +
      binaryDot x y := by
  intro n
  induction n with
  | zero => intro x y; simp [quadraticExponent, par, binaryDot]
  | succ n ih =>
    intro x y
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, cons_add', qe_cons, qe_cons, qe_cons,
      par_cons, par_cons, dot_cons, ih]
    have hp : par (Fin.tail x + Fin.tail y) = par (Fin.tail x) + par (Fin.tail y) := by
      simp [par, Finset.sum_add_distrib]
    rw [hp]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    linear_combination (-(x 0 * y 0)) * h2 1

theorem sum_zmod2 (f : ZMod 2 → ℝ) : ∑ a, f a = f 0 + f 1 := Fin.sum_univ_two f

theorem zs_vv (v : ZMod 2) : zs v * zs (v + 1) = -1 := by
  rw [← zs_add]
  have : v + (v + 1) = 1 := by
    have h : ∀ w : ZMod 2, w + (w + 1) = 1 := by decide
    exact h v
  rw [this, zs_one]

theorem v11 (v : ZMod 2) : v + 1 + 1 = v := by
  have h : ∀ w : ZMod 2, w + 1 + 1 = w := by decide
  exact h v

/-- G_v(n) = Σ_s (-1)^{q(s) + v p(s)}. -/
noncomputable def G (n : ℕ) (v : ZMod 2) : ℝ := ∑ s : Cube n, zs (quadraticExponent s + v * par s)

theorem G_succ (n : ℕ) (v : ZMod 2) : G (n + 1) v = G n v + zs v * G n (v + 1) := by
  unfold G
  rw [sum_cube_succ, sum_zmod2, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [qe_cons, par_cons]; congr 1; ring
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [qe_cons, par_cons, ← zs_add]; congr 1; ring

theorem G_add2 (n : ℕ) (v : ZMod 2) : G (n + 2) v = 2 * zs v * G n (v + 1) := by
  rw [G_succ, G_succ, G_succ, v11]
  have := zs_vv v
  linear_combination (G n v) * this

theorem G_add4 (n : ℕ) (v : ZMod 2) : G (n + 4) v = -4 * G n v := by
  rw [show n + 4 = (n + 2) + 2 by ring, G_add2, G_add2, v11]
  have := zs_vv v
  linear_combination (4 * G n v) * this

theorem G_zero (v : ZMod 2) : G 0 v = 1 := by
  unfold G
  simp [quadraticExponent, par, zs]

theorem G_period (n : ℕ) (v : ZMod 2) : ∀ k : ℕ, G (n + 4 * k) v = (-4) ^ k * G n v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [show n + 4 * (k + 1) = (n + 4 * k) + 4 by ring, G_add4, ih]; ring

/-- The exponent twist used for c_n: v = 1 + u with u = [n ≡ 1 mod 4]. -/
def vv (n : ℕ) : ZMod 2 := if n % 4 = 1 then 0 else 1

theorem G_sq (n : ℕ) (hn : 1 ≤ n) : (G n (vv n)) ^ 2 = 2 ^ (n + n % 2) := by
  obtain ⟨r, k, hr1, hr4, rfl⟩ : ∃ r k, 1 ≤ r ∧ r ≤ 4 ∧ n = r + 4 * k :=
    ⟨(n - 1) % 4 + 1, (n - 1) / 4, by omega, by omega, by omega⟩
  have hv : vv (r + 4 * k) = vv r := by unfold vv; congr 1; simp [Nat.add_mul_mod_self_left]
  have hp : (r + 4 * k) % 2 = r % 2 := by omega
  rw [hv, hp, G_period, mul_pow, show ((-4 : ℝ)) ^ k = (-4) ^ k from rfl, ← pow_mul,
    show r + 4 * k + r % 2 = 4 * k + (r + r % 2) by ring, pow_add]
  have h16 : ((-4 : ℝ)) ^ (k * 2) = 2 ^ (4 * k) := by
    rw [mul_comm k 2, pow_mul, pow_mul]; norm_num
  rw [h16]
  congr 1
  have g1 : ∀ v : ZMod 2, G 1 v = 1 + zs v := by
    intro v; rw [G_succ, G_zero, G_zero]; ring
  have g2 : ∀ v : ZMod 2, G 2 v = 2 * zs v := by
    intro v; rw [show (2 : ℕ) = 0 + 2 from rfl, G_add2, G_zero]; ring
  have g3 : ∀ v : ZMod 2, G 3 v = 2 * zs v * (1 + zs (v + 1)) := by
    intro v; rw [show (3 : ℕ) = 1 + 2 from rfl, G_add2, g1]
  have g4 : ∀ v : ZMod 2, G 4 v = -4 := by
    intro v; rw [show (4 : ℕ) = 0 + 4 from rfl, G_add4, G_zero]; ring
  interval_cases r
  · norm_num [vv, g1, zs]
  · norm_num [vv, g2, zs]
  · norm_num [vv, g3, zs, z11, show (2 : ZMod 2) ≠ 1 from by decide]
  · norm_num [vv, g4]

theorem card_cube (n : ℕ) : (Fintype.card (Cube n) : ℝ) = 2 ^ n := by
  simp [Cube, ZMod.card]

theorem sum_par (n : ℕ) (hn : 1 ≤ n) (l : ZMod 2) :
    ∑ a : Cube n, zs (l * par a) = if l = 0 then (2 : ℝ) ^ n else 0 := by
  by_cases hl : l = 0
  · subst hl; simp [zs, card_cube]
  · rw [if_neg hl]
    have hl1 : l = 1 := by
      have h0 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact h0 l hl
    subst hl1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sum_cube_succ, sum_zmod2]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro s _
    rw [par_cons, par_cons, one_mul, one_mul, zs_add, zs_add, zs_zero, zs_one]; ring

theorem ind_eq (x : ZMod 2) : (if x = 0 then (1 : ℝ) else 0) = (1 + zs x) / 2 := by
  have h0 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  by_cases hx : x = 0
  · subst hx; simp [zs]
  · rw [h0 x hx]; norm_num [zs]

/-- Σ_{a,b} (-1)^{p(a)p(b) + κ(p(a)+p(b))} = (N²/2) (-1)^κ for n ≥ 1. -/
theorem K_sum (n : ℕ) (hn : 1 ≤ n) (κ : ZMod 2) :
    ∑ a : Cube n, ∑ b : Cube n, zs (par a * par b + κ * (par a + par b)) =
      (2 : ℝ) ^ n * 2 ^ n / 2 * zs κ := by
  rw [Finset.sum_comm]
  have h1 : ∀ b : Cube n, ∑ a : Cube n, zs (par a * par b + κ * (par a + par b)) =
      zs (κ * par b) * (if par b + κ = 0 then (2 : ℝ) ^ n else 0) := by
    intro b
    rw [← sum_par n hn, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← zs_add]; congr 1; ring
  simp only [h1]
  have h2 : ∀ b : Cube n, zs (κ * par b) * (if par b + κ = 0 then (2 : ℝ) ^ n else 0) =
      2 ^ n * zs κ * ((1 + zs (par b + κ)) / 2) := by
    intro b
    rw [← ind_eq]
    by_cases hb : par b + κ = 0
    · have : par b = κ := by
        have h : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
        exact h _ _ hb
      rw [if_pos hb, if_pos hb, this]
      have : κ * κ = κ := by
        have h : ∀ x : ZMod 2, x * x = x := by decide
        exact h κ
      rw [this]; ring
    · rw [if_neg hb, if_neg hb]; ring
  simp only [h2]
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
  have h3 : ∑ b : Cube n, zs (par b + κ) = 0 := by
    have := sum_par n hn 1
    simp only [one_mul, one_ne_zero, if_false] at this
    simp only [zs_add, ← Finset.sum_mul, this, zero_mul]
  rw [h3]
  simp [card_cube]; ring

end CyclicForrelation.Even.Supplement.Aux_L7

namespace CyclicForrelation.Even.Supplement.Aux_L7
open CyclicForrelation.Even CyclicForrelation.Even.Supplement

theorem trace6 {ι : Type} [Fintype ι] [DecidableEq ι] (d1 d2 d3 : ι → ℝ) (M : Matrix ι ι ℝ) :
    Matrix.trace (Matrix.diagonal d1 * M * Matrix.diagonal d2 * M * Matrix.diagonal d3 * M) =
      ∑ a, ∑ b, ∑ c, d1 a * M a b * (d2 b * M b c) * (d3 c * M c a) := by
  have e : Matrix.diagonal d1 * M * Matrix.diagonal d2 * M * Matrix.diagonal d3 * M =
      (Matrix.diagonal d1 * M) * (Matrix.diagonal d2 * M) * (Matrix.diagonal d3 * M) := by
    simp only [Matrix.mul_assoc]
  have hX : ∀ (d : ι → ℝ) (a b : ι), (Matrix.diagonal d * M) a b = d a * M a b :=
    fun d a b => Matrix.diagonal_mul d M a b
  obtain ⟨A, hA⟩ : ∃ A, A = Matrix.diagonal d1 * M := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Matrix.diagonal d2 * M := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Matrix.diagonal d3 * M := ⟨_, rfl⟩
  rw [e, ← hA, ← hB, ← hC]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
  rw [hA, hB, hC, hX, hX, hX]

theorem cube_add_self {n : ℕ} (x : Cube n) : x + x = 0 := by
  funext i
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact h (x i)

theorem dot_self {n : ℕ} (x : Cube n) : binaryDot x x = par x := by
  unfold binaryDot par
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h : ∀ z : ZMod 2, z * z = z := by decide
  exact h (x i)

theorem dot_comm {n : ℕ} (x y : Cube n) : binaryDot x y = binaryDot y x := by
  unfold binaryDot; refine Finset.sum_congr rfl (fun i _ => ?_); ring

theorem dot_add_left {n : ℕ} (x y z : Cube n) :
    binaryDot (x + y) z = binaryDot x z + binaryDot y z := by
  unfold binaryDot; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_); simp only [Pi.add_apply]; ring

theorem dot_add_right {n : ℕ} (x y z : Cube n) :
    binaryDot x (y + z) = binaryDot x y + binaryDot x z := by
  rw [dot_comm, dot_add_left, dot_comm y, dot_comm z]

theorem par_add {n : ℕ} (x y : Cube n) : par (x + y) = par x + par y := by
  simp [par, Finset.sum_add_distrib]

/-- u = [n ≡ 1 mod 4]. -/
def uu (n : ℕ) : ZMod 2 := if n % 4 = 1 then 1 else 0

theorem dot_eta {n : ℕ} (c : Cube n) : binaryDot (capEta n) c = uu n * par c := by
  unfold capEta uu
  split_ifs
  · simp [binaryDot, par]
  · simp [binaryDot]

theorem vv_eq (n : ℕ) : vv n = 1 + uu n := by
  unfold vv uu; split_ifs <;> decide

/-- The exponent identity after substituting c = s + a + b. -/
theorem exponent_identity {n : ℕ} (a b s : Cube n) :
    let c := s + a + b
    quadraticExponent a + binaryDot a b + (quadraticExponent b + binaryDot b c) +
        (quadraticExponent c + uu n * par c + binaryDot c a) =
      (quadraticExponent s + uu n * par s) +
        (par a * par b + (par s + 1 + uu n) * (par a + par b)) := by
  intro c
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hc : c = s + (a + b) := by simp only [c]; abel
  rw [hc, qe_add, qe_add, par_add, par_add]
  simp only [dot_add_right, dot_add_left, dot_self, par_add]
  simp only [dot_comm b a, dot_comm b s]
  linear_combination
    (quadraticExponent a + quadraticExponent b + 2 * binaryDot a b + binaryDot s a +
      binaryDot s b) * h2

theorem sqrtN_pos (n : ℕ) : 0 < Real.sqrt (cubeSize n : ℝ) := by
  apply Real.sqrt_pos.mpr
  have : 0 < cubeSize n := by unfold cubeSize; positivity
  exact_mod_cast this

theorem hadamard_eq (n : ℕ) (x y : Cube n) :
    hadamard n x y = zs (binaryDot x y) / Real.sqrt (cubeSize n : ℝ) := by
  unfold hadamard character characterBit; rw [signValue_decide]

theorem cap_formula (n : ℕ) (hn : 1 ≤ n) :
    capConstant n = (1 / Real.sqrt (cubeSize n : ℝ)) ^ 3 / (cubeSize n : ℝ) *
      ((2 : ℝ) ^ n * 2 ^ n / 2 * (zs (vv n) * G n (vv n))) := by
  unfold capConstant phaseOracle
  rw [trace6]
  set r := Real.sqrt (cubeSize n : ℝ) with hr
  have hterm : ∀ a b c : Cube n,
      signValue (quadraticBit a) * hadamard n a b * (signValue (quadraticBit b) * hadamard n b c) *
        (signValue (capLast n c) * hadamard n c a) =
      (1 / r) ^ 3 * zs (quadraticExponent a + binaryDot a b + (quadraticExponent b + binaryDot b c) +
        (quadraticExponent c + uu n * par c + binaryDot c a)) := by
    intro a b c
    unfold capLast quadraticBit
    rw [signValue_xor, signValue_decide, signValue_decide, signValue_decide]
    unfold characterBit
    rw [signValue_decide, dot_eta, hadamard_eq, hadamard_eq, hadamard_eq, ← hr]
    simp only [zs_add]
    ring
  simp only [hterm]
  have hsub : ∀ a b : Cube n, ∑ c : Cube n, (1 / r) ^ 3 * zs (quadraticExponent a + binaryDot a b +
        (quadraticExponent b + binaryDot b c) +
        (quadraticExponent c + uu n * par c + binaryDot c a)) =
      ∑ s : Cube n, (1 / r) ^ 3 * (zs (quadraticExponent s + uu n * par s) *
        zs (par a * par b + (par s + 1 + uu n) * (par a + par b))) := by
    intro a b
    symm
    apply Fintype.sum_equiv (Equiv.addRight (a + b))
    intro s
    simp only [Equiv.coe_addRight]
    rw [← zs_add, ← exponent_identity a b s]
    simp only [add_assoc]
  simp only [hsub]
  have hswap : ∀ F : Cube n → Cube n → Cube n → ℝ,
      ∑ a, ∑ b, ∑ s, F a b s = ∑ s, ∑ a, ∑ b, F a b s := by
    intro F
    calc ∑ a, ∑ b, ∑ s, F a b s = ∑ a, ∑ s, ∑ b, F a b s :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ s, ∑ a, ∑ b, F a b s := Finset.sum_comm
  rw [hswap]
  have hK : ∀ s : Cube n, ∑ a : Cube n, ∑ b : Cube n, (1 / r) ^ 3 *
      (zs (quadraticExponent s + uu n * par s) *
        zs (par a * par b + (par s + 1 + uu n) * (par a + par b))) =
      (1 / r) ^ 3 * ((2 : ℝ) ^ n * 2 ^ n / 2 *
        (zs (vv n) * zs (quadraticExponent s + vv n * par s))) := by
    intro s
    simp only [← Finset.mul_sum]
    rw [K_sum n hn]
    rw [show (2 : ℝ) ^ n * 2 ^ n / 2 * (zs (vv n) * zs (quadraticExponent s + vv n * par s)) =
      zs (quadraticExponent s + uu n * par s) * ((2 : ℝ) ^ n * 2 ^ n / 2 * zs (par s + 1 + uu n)) by
      rw [mul_comm (zs (vv n)), ← zs_add, mul_comm (zs (quadraticExponent s + uu n * par s)),
        mul_assoc, ← zs_add, vv_eq]
      congr 2; ring]
  simp only [hK]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold G
  rw [cubeSize]; push_cast; ring
end CyclicForrelation.Even.Supplement.Aux_L7

namespace CyclicForrelation.Even.Supplement.Aux_L7
open CyclicForrelation.Even CyclicForrelation.Even.Supplement

theorem cap_sq (n : ℕ) (hn : 1 ≤ n) : capConstant n ^ 2 = 2 ^ (n % 2) / 4 := by
  have hc := cap_formula n hn
  set r := Real.sqrt (cubeSize n : ℝ) with hr
  set N' : ℝ := (2 : ℝ) ^ n with hN'
  have hNc : (cubeSize n : ℝ) = N' := by rw [hN']; unfold cubeSize; push_cast; ring
  have hr2 : r ^ 2 = N' := by rw [hr, Real.sq_sqrt (by positivity), hNc]
  have hNpos : 0 < N' := by positivity
  have e1 : ((1 / r) ^ 3) ^ 2 = 1 / N' ^ 3 := by
    rw [← pow_mul, one_div_pow, show r ^ (3 * 2) = (r ^ 2) ^ 3 by ring, hr2]
  have hz : zs (vv n) ^ 2 = 1 := by unfold zs; split_ifs <;> norm_num
  have hG : G n (vv n) ^ 2 = N' * 2 ^ (n % 2) := by rw [G_sq n hn, pow_add]
  rw [hNc] at hc
  have h1 : capConstant n ^ 2 = ((1 / r) ^ 3) ^ 2 / N' ^ 2 *
      (N' * N' / 2) ^ 2 * zs (vv n) ^ 2 * G n (vv n) ^ 2 := by
    rw [hc]; ring
  rw [h1, e1, hz, hG]
  field_simp
  ring

theorem cap_abs (n : ℕ) (hn : 1 ≤ n) :
    |capConstant n| = if n % 2 = 0 then 1 / 2 else 1 / Real.sqrt 2 := by
  rw [← Real.sqrt_sq_eq_abs, cap_sq n hn]
  split_ifs with h
  · rw [h, show (2 : ℝ) ^ 0 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · have h1 : n % 2 = 1 := by omega
    have hs : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h1, show (2 : ℝ) ^ 1 / 4 = (1 / Real.sqrt 2) ^ 2 by rw [hs]; norm_num,
      Real.sqrt_sq (by positivity)]

end CyclicForrelation.Even.Supplement.Aux_L7

open CyclicForrelation.Even CyclicForrelation.Even.Supplement

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    |capConstant n| = if n % 2 = 0 then 1 / 2 else 1 / Real.sqrt 2 :=
  CyclicForrelation.Even.Supplement.Aux_L7.cap_abs n hn
