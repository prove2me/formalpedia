-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.proposition_15
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T19:59:57.026804+00:00
-- url     : https://prove2.me/submissions/fef267bf-bd8c-4d29-8701-f81b1d09385e

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open scoped Kronecker Matrix MatrixOrder ComplexOrder

namespace Prop15Proof

/-! ### Part 1: `ℤ[ω]` ring elements and algebraic norm lower bound -/

noncomputable def omega : ℂ := Complex.exp (Complex.I * Real.pi / 4)

lemma omega_eq :
    omega = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  unfold omega
  rw [show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I]
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  rw [hcos, hsin]

lemma omega_ne_zero : omega ≠ 0 := Complex.exp_ne_zero _

lemma omega_sq : omega ^ 2 = Complex.I := by
  rw [omega_eq]
  have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow]
    have : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [this]; push_cast; ring
  calc (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) ^ 2
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 * (1 + 2 * Complex.I + Complex.I ^ 2) := by ring
    _ = (1 / 2 : ℂ) * (1 + 2 * Complex.I + (-1)) := by rw [hsq, Complex.I_sq]
    _ = Complex.I := by ring

lemma omega_pow_four : omega ^ 4 = -1 := by
  calc omega ^ 4 = (omega ^ 2) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [omega_sq]
    _ = -1 := Complex.I_sq

lemma omega_pow_eight : omega ^ 8 = 1 := by
  calc omega ^ 8 = (omega ^ 4) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [omega_pow_four]
    _ = 1 := by norm_num

lemma norm_omega : ‖omega‖ = 1 := by
  unfold omega
  rw [show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma inv_sqrt2_mul_two : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (2 : ℂ)
      = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) := by rw [hsq]
    _ = ((Real.sqrt 2 : ℝ) : ℂ) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

lemma inv_sqrt2_mul_one_add_I : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) = omega := by
  rw [omega_eq]
  have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast
    field_simp [hne]
    rw [sq, hsq]
  rw [hhalf]; ring

noncomputable def evalOmega (z : ℤ × ℤ × ℤ × ℤ) : ℂ :=
  (z.1 : ℂ) + (z.2.1 : ℂ) * omega + (z.2.2.1 : ℂ) * omega ^ 2 + (z.2.2.2 : ℂ) * omega ^ 3

lemma evalOmega_zero : evalOmega (0, 0, 0, 0) = 0 := by
  simp [evalOmega]

lemma evalOmega_add (z w : ℤ × ℤ × ℤ × ℤ) :
    evalOmega (z.1 + w.1, z.2.1 + w.2.1, z.2.2.1 + w.2.2.1, z.2.2.2 + w.2.2.2) =
      evalOmega z + evalOmega w := by
  simp only [evalOmega, Int.cast_add]
  ring

lemma evalOmega_sub (z w : ℤ × ℤ × ℤ × ℤ) :
    evalOmega (z.1 - w.1, z.2.1 - w.2.1, z.2.2.1 - w.2.2.1, z.2.2.2 - w.2.2.2) =
      evalOmega z - evalOmega w := by
  simp only [evalOmega, Int.cast_sub]
  ring

def omegaPowRep (k : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  match k % 8 with
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 1, 0, 0)
  | 2 => (0, 0, 1, 0)
  | 3 => (0, 0, 0, 1)
  | 4 => (-1, 0, 0, 0)
  | 5 => (0, -1, 0, 0)
  | 6 => (0, 0, -1, 0)
  | _ => (0, 0, 0, -1)

lemma evalOmega_omegaPowRep (k : ℕ) : evalOmega (omegaPowRep k) = omega ^ k := by
  have hk : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  have hpow : omega ^ k = omega ^ (k % 8) := by
    conv_lhs => rw [hk]
    rw [pow_add, pow_mul, omega_pow_eight, one_pow, one_mul]
  rw [hpow]
  have hlt : k % 8 < 8 := Nat.mod_lt k (by norm_num)
  unfold omegaPowRep
  rcases h : k % 8 with _ | _ | _ | _ | _ | _ | _ | _ | m
  · simp [evalOmega]
  · simp [evalOmega]
  · simp [evalOmega]
  · simp [evalOmega]
  · simp [evalOmega, omega_pow_four]
  · simp [evalOmega, show omega ^ 5 = -omega by calc omega ^ 5 = omega ^ 4 * omega := by ring
      _ = -omega := by rw [omega_pow_four]; ring]
  · simp [evalOmega, show omega ^ 6 = -(omega ^ 2) by calc omega ^ 6 = omega ^ 4 * omega ^ 2 := by ring
      _ = -(omega ^ 2) := by rw [omega_pow_four]; ring]
  · simp [evalOmega, show omega ^ 7 = -(omega ^ 3) by calc omega ^ 7 = omega ^ 4 * omega ^ 3 := by ring
      _ = -(omega ^ 3) := by rw [omega_pow_four]; ring]
  · omega

lemma omegaPowRep_abs_le_one (k : ℕ) :
    |(omegaPowRep k).1| ≤ 1 ∧ |(omegaPowRep k).2.1| ≤ 1 ∧
      |(omegaPowRep k).2.2.1| ≤ 1 ∧ |(omegaPowRep k).2.2.2| ≤ 1 := by
  unfold omegaPowRep
  rcases k % 8 with _ | _ | _ | _ | _ | _ | _ | _ <;> simp

lemma norm_evalOmega_le (z : ℤ × ℤ × ℤ × ℤ) (B : ℝ)
    (h1 : |(z.1 : ℝ)| ≤ B) (h2 : |(z.2.1 : ℝ)| ≤ B)
    (h3 : |(z.2.2.1 : ℝ)| ≤ B) (h4 : |(z.2.2.2 : ℝ)| ≤ B) :
    ‖evalOmega z‖ ≤ 4 * B := by
  unfold evalOmega
  have ho1 : ‖omega‖ = 1 := norm_omega
  have ho2 : ‖omega ^ 2‖ = 1 := by rw [norm_pow, ho1, one_pow]
  have ho3 : ‖omega ^ 3‖ = 1 := by rw [norm_pow, ho1, one_pow]
  calc ‖(z.1 : ℂ) + (z.2.1 : ℂ) * omega + (z.2.2.1 : ℂ) * omega ^ 2 + (z.2.2.2 : ℂ) * omega ^ 3‖
      ≤ ‖(z.1 : ℂ) + (z.2.1 : ℂ) * omega + (z.2.2.1 : ℂ) * omega ^ 2‖ + ‖(z.2.2.2 : ℂ) * omega ^ 3‖ :=
        norm_add_le _ _
    _ ≤ ‖(z.1 : ℂ) + (z.2.1 : ℂ) * omega‖ + ‖(z.2.2.1 : ℂ) * omega ^ 2‖ + ‖(z.2.2.2 : ℂ) * omega ^ 3‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖(z.1 : ℂ)‖ + ‖(z.2.1 : ℂ) * omega‖ + ‖(z.2.2.1 : ℂ) * omega ^ 2‖ + ‖(z.2.2.2 : ℂ) * omega ^ 3‖ := by
        gcongr; exact norm_add_le _ _
    _ = |(z.1 : ℝ)| + |(z.2.1 : ℝ)| + |(z.2.2.1 : ℝ)| + |(z.2.2.2 : ℝ)| := by
        simp only [norm_mul, ho1, ho2, ho3, mul_one, Complex.norm_intCast]
    _ ≤ 4 * B := by linarith

private lemma linear_sqrt_two_eq_zero {p q : ℤ} (h : (p : ℝ) + (q : ℝ) * Real.sqrt 2 = 0) :
    p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq0
    have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq0
    have hsqrt : Real.sqrt 2 = ((-p : ℚ) / (q : ℚ) : ℚ) := by
      push_cast
      field_simp [hqR]
      linarith
    exact irrational_sqrt_two ⟨(-p : ℚ) / (q : ℚ), hsqrt.symm⟩
  subst hq
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
  exact ⟨h, rfl⟩

lemma z_omega_norm_lower_bound (z : ℤ × ℤ × ℤ × ℤ) (hz : z ≠ 0) (B : ℝ)
    (h1 : |(z.1 : ℝ)| ≤ B) (h2 : |(z.2.1 : ℝ)| ≤ B)
    (h3 : |(z.2.2.1 : ℝ)| ≤ B) (h4 : |(z.2.2.2 : ℝ)| ≤ B) :
    1 ≤ ‖evalOmega z‖ * (4 * B) := by
  rcases z with ⟨a, b, c, d⟩
  let σ₁ : ℂ := evalOmega (a, b, c, d)
  let σ₅ : ℂ := ((a : ℂ) + (c : ℂ) * Complex.I) - ((b : ℂ) + (d : ℂ) * Complex.I) * omega
  have hσ₁_eq : σ₁ = ((a : ℂ) + (c : ℂ) * Complex.I) + ((b : ℂ) + (d : ℂ) * Complex.I) * omega := by
    dsimp [σ₁, evalOmega]
    rw [show omega ^ 3 = omega ^ 2 * omega by ring, omega_sq]
    ring
  have hσ₅_eq : σ₅ = evalOmega (a, -b, c, -d) := by
    dsimp [σ₅, evalOmega]
    rw [show omega ^ 3 = omega ^ 2 * omega by ring, omega_sq]
    push_cast; ring
  have hσ₅_le : ‖σ₅‖ ≤ 4 * B := by
    rw [hσ₅_eq]
    apply norm_evalOmega_le
    · exact h1
    · simpa using h2
    · exact h3
    · simpa using h4
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]; ring
  have hprod : σ₁ * σ₅ =
      ((a ^ 2 - c ^ 2 + 2 * b * d : ℤ) : ℂ) + ((2 * a * c - b ^ 2 + d ^ 2 : ℤ) : ℂ) * Complex.I := by
    rw [hσ₁_eq]
    dsimp [σ₅]
    calc (((a : ℂ) + (c : ℂ) * Complex.I) + ((b : ℂ) + (d : ℂ) * Complex.I) * omega) *
          (((a : ℂ) + (c : ℂ) * Complex.I) - ((b : ℂ) + (d : ℂ) * Complex.I) * omega)
        = ((a : ℂ) + (c : ℂ) * Complex.I) ^ 2 - ((b : ℂ) + (d : ℂ) * Complex.I) ^ 2 * omega ^ 2 := by
            ring
      _ = ((a : ℂ) + (c : ℂ) * Complex.I) ^ 2 - ((b : ℂ) + (d : ℂ) * Complex.I) ^ 2 * Complex.I := by
            rw [omega_sq]
      _ = ((a : ℂ) ^ 2 + (c : ℂ) ^ 2 * Complex.I ^ 2 + 2 * (a : ℂ) * (c : ℂ) * Complex.I) -
            (((b : ℂ) ^ 2 * Complex.I + (d : ℂ) ^ 2 * Complex.I ^ 3 +
              2 * (b : ℂ) * (d : ℂ) * Complex.I ^ 2)) := by ring
      _ = ((a : ℂ) ^ 2 - (c : ℂ) ^ 2 + 2 * (b : ℂ) * (d : ℂ)) +
            (2 * (a : ℂ) * (c : ℂ) - (b : ℂ) ^ 2 + (d : ℂ) ^ 2) * Complex.I := by
            rw [Complex.I_sq, hI3]; ring
      _ = _ := by push_cast; ring
  have hprod_ne : σ₁ * σ₅ ≠ 0 := by
    intro h0
    have hcase : σ₁ = 0 ∨ σ₅ = 0 := mul_eq_zero.mp h0
    have hsign : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        ((a : ℂ) + (c : ℂ) * Complex.I) + (s : ℂ) * ((b : ℂ) + (d : ℂ) * Complex.I) * omega = 0 := by
      rcases hcase with h | h
      · exact ⟨1, Or.inl rfl, by simpa [hσ₁_eq] using h⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        calc ((a : ℂ) + (c : ℂ) * Complex.I) + ((-1 : ℤ) : ℂ) * ((b : ℂ) + (d : ℂ) * Complex.I) * omega
            = σ₅ := by dsimp [σ₅]; push_cast; ring
          _ = 0 := h
    rcases hsign with ⟨s, _, hs⟩
    rw [omega_eq] at hs
    have hre := congrArg Complex.re hs
    have him := congrArg Complex.im hs
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hre him
    have hre2 : ((2 * a : ℤ) : ℝ) + ((s * (b - d) : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
      push_cast; linarith
    have him2 : ((2 * c : ℤ) : ℝ) + ((s * (b + d) : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
      push_cast; linarith
    obtain ⟨ha, hbd1⟩ := linear_sqrt_two_eq_zero hre2
    obtain ⟨hc, hbd2⟩ := linear_sqrt_two_eq_zero him2
    have ha0 : a = 0 := by omega
    have hc0 : c = 0 := by omega
    have hbd1' : b - d = 0 := by
      rcases mul_eq_zero.mp hbd1 with hs0 | h
      · omega
      · exact h
    have hbd2' : b + d = 0 := by
      rcases mul_eq_zero.mp hbd2 with hs0 | h
      · omega
      · exact h
    have hb0 : b = 0 := by omega
    have hd0 : d = 0 := by omega
    exact hz (by simp [ha0, hb0, hc0, hd0])
  have hnorm_sq : ‖σ₁ * σ₅‖ ^ 2 =
      (((a ^ 2 - c ^ 2 + 2 * b * d) ^ 2 + (2 * a * c - b ^ 2 + d ^ 2) ^ 2 : ℤ) : ℝ) := by
    rw [hprod, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re,
      Complex.intCast_im, Complex.I_im, Complex.add_im, Complex.mul_im]
    push_cast; ring
  have hpos_int : (0 : ℤ) < (a ^ 2 - c ^ 2 + 2 * b * d) ^ 2 + (2 * a * c - b ^ 2 + d ^ 2) ^ 2 := by
    have hge : (0 : ℤ) ≤ (a ^ 2 - c ^ 2 + 2 * b * d) ^ 2 + (2 * a * c - b ^ 2 + d ^ 2) ^ 2 := by
      positivity
    have hne : (a ^ 2 - c ^ 2 + 2 * b * d) ^ 2 + (2 * a * c - b ^ 2 + d ^ 2) ^ 2 ≠ 0 := by
      intro h0
      have hsq0 : ‖σ₁ * σ₅‖ ^ 2 = 0 := by rw [hnorm_sq, h0]; simp
      exact hprod_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    omega
  have hge1_sq : 1 ≤ ‖σ₁ * σ₅‖ ^ 2 := by
    rw [hnorm_sq]
    exact_mod_cast hpos_int
  have hge1 : 1 ≤ ‖σ₁ * σ₅‖ := by nlinarith [norm_nonneg (σ₁ * σ₅)]
  rw [norm_mul] at hge1
  exact hge1.trans (mul_le_mul_of_nonneg_left hσ₅_le (norm_nonneg _))

/-! ### Part 2: Quadratic-form stabilizer templates (`QuadTemplate`) -/

def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0
def toZMod2 {N : ℕ} (x : Qubits N) : Fin N → ZMod 2 := fun i => boolToZ2 (x i)
def z4 (b : Bool) : ZMod 4 := if b then 1 else 0
def z2ToZ4 (t : ZMod 2) : ZMod 4 := if t = 1 then 1 else 0
def par4 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
def ipow (q : ZMod 4) : ℂ := Complex.I ^ q.val

lemma ipow_add (q₁ q₂ : ZMod 4) : ipow (q₁ + q₂) = ipow q₁ * ipow q₂ := by
  unfold ipow
  rw [ZMod.val_add]
  have hmod : ∀ n : ℕ, Complex.I ^ (n % 4) = Complex.I ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n 4]
    rw [pow_add, pow_mul, show Complex.I ^ 4 = 1 by norm_num, one_pow, one_mul]
  rw [hmod, pow_add]

lemma ipow_zero : ipow 0 = 1 := by simp [ipow]
lemma ipow_one : ipow 1 = Complex.I := by
  simp [ipow, show (1 : ZMod 4).val = 1 from rfl]
lemma ipow_two : ipow 2 = -1 := by simp [ipow, show (2 : ZMod 4).val = 2 from rfl]
lemma ipow_three : ipow 3 = -Complex.I := by
  simp only [ipow, show (3 : ZMod 4).val = 3 from rfl]
  rw [pow_succ, Complex.I_sq]; ring

lemma ipow_z4 (b : Bool) : ipow (z4 b) = if b then Complex.I else 1 := by
  cases b <;> simp [z4, ipow_zero, ipow_one]

lemma ipow_two_mul_z4 (b : Bool) : ipow (2 * z4 b) = if b then -1 else 1 := by
  cases b <;> simp [z4, ipow_zero, ipow_two]

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

@[simp] lemma par4_zero : par4 0 = 0 := by decide
@[simp] lemma par4_one : par4 1 = 1 := by decide
@[simp] lemma par4_two : par4 2 = 0 := by decide
@[simp] lemma par4_three : par4 3 = 1 := by decide
@[simp] lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
@[simp] lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

lemma sum_ite_eq_single {N : ℕ} {M : Type*} [AddCommMonoid M] (w : Fin N) (f : Fin N → M) :
    (∑ i : Fin N, if i = w then f i else 0) = f w := by
  rw [Finset.sum_eq_single w]
  · simp
  · intro b _ hb; simp [hb]
  · intro hw; exact absurd (Finset.mem_univ w) hw

lemma par4_z4 (b : Bool) : par4 (z4 b) = boolToZ2 b := by
  cases b <;> simp [z4, boolToZ2]

lemma par4_z2ToZ4 (t : ZMod 2) : par4 (z2ToZ4 t) = t := by
  rcases zmod2_cases t with rfl | rfl <;> decide

lemma two_mul_eq_two_mul_z2ToZ4_par4 (k : ZMod 4) :
    (2 : ZMod 4) * k = (2 : ZMod 4) * z2ToZ4 (par4 k) := by
  rcases zmod4_cases k with rfl | rfl | rfl | rfl <;> decide

lemma two_mul_sq_z4 (u : ZMod 4) : (2 : ZMod 4) * u ^ 2 = 2 * u := by
  rcases zmod4_cases u with rfl | rfl | rfl | rfl <;> decide

lemma z4_sq (b : Bool) : z4 b ^ 2 = z4 b := by
  cases b <;> decide

lemma z4_mul_self (b : Bool) : z4 b * z4 b = z4 b := by
  cases b <;> decide

lemma z2ToZ4_sq (t : ZMod 2) : z2ToZ4 t ^ 2 = z2ToZ4 t := by
  rcases zmod2_cases t with rfl | rfl <;> decide

lemma z2ToZ4_boolToZ2 (b : Bool) : z2ToZ4 (boolToZ2 b) = z4 b := by
  cases b <;> decide

lemma z4_xor (a b : Bool) : z4 (xor a b) = z4 a + z4 b + 2 * z4 a * z4 b := by
  cases a <;> cases b <;> decide

lemma two_mul_z4_xor (a b : Bool) : (2 : ZMod 4) * z4 (xor a b) = 2 * z4 a + 2 * z4 b := by
  cases a <;> cases b <;> decide

lemma z2ToZ4_add (a b : ZMod 2) : z2ToZ4 (a + b) = z2ToZ4 a + z2ToZ4 b + 2 * z2ToZ4 a * z2ToZ4 b := by
  fin_cases a <;> fin_cases b <;> decide

lemma z2ToZ4_sum {N : ℕ} (s : Finset (Fin N)) (t : ZMod 2) (f : Fin N → ZMod 2) :
    z2ToZ4 (t + ∑ i ∈ s, f i) = (z2ToZ4 t + ∑ i ∈ s, z2ToZ4 (f i)) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z2ToZ4_sq]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc, add_comm t (f a), add_assoc,
        z2ToZ4_add, ih]
      have h2 : (2 : ZMod 4) * z2ToZ4 (f a) * (z2ToZ4 t + ∑ i ∈ s, z2ToZ4 (f i)) ^ 2 =
          2 * z2ToZ4 (f a) * (z2ToZ4 t + ∑ i ∈ s, z2ToZ4 (f i)) := by
        calc (2 : ZMod 4) * z2ToZ4 (f a) * (z2ToZ4 t + ∑ i ∈ s, z2ToZ4 (f i)) ^ 2
            = z2ToZ4 (f a) * ((2 : ZMod 4) * (z2ToZ4 t + ∑ i ∈ s, z2ToZ4 (f i)) ^ 2) := by ring
          _ = z2ToZ4 (f a) * ((2 : ZMod 4) * (z2ToZ4 t + ∑ i ∈ s, z2ToZ4 (f i))) := by
              rw [two_mul_sq_z4]
          _ = _ := by ring
      rw [h2]
      conv_lhs => lhs; lhs; rw [← z2ToZ4_sq (f a)]
      ring

lemma sum_sq_split_lt {N : ℕ} (f : Fin N → ZMod 4) :
    (∑ i : Fin N, f i) ^ 2 =
      (∑ i : Fin N, f i ^ 2) +
        (2 : ZMod 4) * ∑ i : Fin N, ∑ j : Fin N, if i < j then f i * f j else 0 := by
  rw [sq, Finset.sum_mul]
  have hmul : (∑ i : Fin N, f i * ∑ j : Fin N, f j) = ∑ i : Fin N, ∑ j : Fin N, f i * f j := by
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hmul]
  have hsplit : ∀ i j : Fin N, f i * f j =
      (if i = j then f i * f j else 0) + (if i < j then f i * f j else 0) +
        (if j < i then f i * f j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, ne_of_lt h, not_lt.mpr (le_of_lt h)]
    · simp
    · simp [h, ne_of_gt h, not_lt.mpr (le_of_lt h)]
  have h1 : (∑ i : Fin N, ∑ j : Fin N, f i * f j) =
      (∑ i : Fin N, ∑ j : Fin N, if i = j then f i * f j else 0) +
      (∑ i : Fin N, ∑ j : Fin N, if i < j then f i * f j else 0) +
      (∑ i : Fin N, ∑ j : Fin N, if j < i then f i * f j else 0) := by
    calc (∑ i : Fin N, ∑ j : Fin N, f i * f j)
        = ∑ i : Fin N, ∑ j : Fin N,
            ((if i = j then f i * f j else 0) + (if i < j then f i * f j else 0) +
              (if j < i then f i * f j else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
      _ = _ := by simp only [Finset.sum_add_distrib]
  rw [h1]
  have hdiag : (∑ i : Fin N, ∑ j : Fin N, if i = j then f i * f j else 0) = ∑ i : Fin N, f i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj; simp [hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hswap : (∑ i : Fin N, ∑ j : Fin N, if j < i then f i * f j else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then f i * f j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [hdiag, hswap]
  ring

def quadPhase {N : ℕ} (a : Fin N → Fin N → Bool) (b : Fin N → ZMod 4) (d : ZMod 4)
    (x : Qubits N) : ZMod 4 :=
  (2 : ZMod 4) * (∑ i : Fin N, ∑ j : Fin N, if i < j ∧ a i j then z4 (x i) * z4 (x j) else 0) +
    (∑ i : Fin N, b i * z4 (x i)) + d

def symA {N : ℕ} (a : Fin N → Fin N → Bool) (i j : Fin N) : Bool :=
  if i < j then a i j else if j < i then a j i else false

lemma quadPhase_update_eq {N : ℕ} (a : Fin N → Fin N → Bool) (b : Fin N → ZMod 4) (d : ZMod 4)
    (x : Qubits N) (w : Fin N) (bit : Bool) :
    quadPhase a b d (Function.update x w bit) =
      quadPhase a b d (Function.update x w false) +
        ((2 : ZMod 4) * (∑ j : Fin N, if symA a w j then z4 (x j) else 0) + b w) * z4 bit := by
  cases bit
  · simp [z4]
  · rw [show z4 true = 1 from rfl, mul_one]
    unfold quadPhase
    have hlin : (∑ i : Fin N, b i * z4 (Function.update x w true i)) -
        (∑ i : Fin N, b i * z4 (Function.update x w false i)) = b w := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single w]
      · simp [z4]
      · intro i _ hi; simp [Function.update_of_ne hi]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    have hquad : (∑ i : Fin N, ∑ j : Fin N,
          if i < j ∧ a i j then z4 (Function.update x w true i) * z4 (Function.update x w true j) else 0) -
        (∑ i : Fin N, ∑ j : Fin N,
          if i < j ∧ a i j then z4 (Function.update x w false i) * z4 (Function.update x w false j) else 0) =
        ∑ j : Fin N, if symA a w j then z4 (x j) else 0 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin N,
          ((∑ j : Fin N, if i < j ∧ a i j then
              z4 (Function.update x w true i) * z4 (Function.update x w true j) else 0) -
            (∑ j : Fin N, if i < j ∧ a i j then
              z4 (Function.update x w false i) * z4 (Function.update x w false j) else 0)) =
          (if i = w then ∑ j : Fin N, if w < j ∧ a w j then z4 (x j) else 0
            else if i < w ∧ a i w then z4 (x i) else 0) := by
        intro i
        rw [← Finset.sum_sub_distrib]
        by_cases hiw : i = w
        · subst hiw
          rw [if_pos rfl]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjw : i < j
          · have hne : j ≠ i := ne_of_gt hjw
            simp [hjw, Function.update_of_ne hne, z4]
          · simp [hjw]
        · rw [if_neg hiw]
          rw [Finset.sum_eq_single w]
          · by_cases hiw_lt : i < w
            · simp [hiw_lt, Function.update_of_ne hiw, z4]
            · simp [hiw_lt]
          · intro j _ hjw
            rw [Function.update_of_ne hiw, Function.update_of_ne hjw,
              Function.update_of_ne hiw, Function.update_of_ne hjw, sub_self]
          · intro hw; exact absurd (Finset.mem_univ w) hw
      simp_rw [hterm]
      have hsplit1 : (∑ i : Fin N, (if i = w then ∑ j : Fin N, if w < j ∧ a w j then z4 (x j) else 0
          else if i < w ∧ a i w then z4 (x i) else 0)) =
          (∑ j : Fin N, if w < j ∧ a w j then z4 (x j) else 0) +
          (∑ i : Fin N, if i < w ∧ a i w then z4 (x i) else 0) := by
        have hsep : ∀ i : Fin N,
            (if i = w then ∑ j : Fin N, if w < j ∧ a w j then z4 (x j) else 0
              else if i < w ∧ a i w then z4 (x i) else 0) =
            (if i = w then ∑ j : Fin N, if w < j ∧ a w j then z4 (x j) else 0 else 0) +
            (if i < w ∧ a i w then z4 (x i) else 0) := by
          intro i
          by_cases h : i = w
          · subst h; simp
          · simp [h]
        simp_rw [hsep, Finset.sum_add_distrib]
        simp
      rw [hsplit1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold symA
      rcases lt_trichotomy w j with h | rfl | h
      · simp [h, not_lt.mpr (le_of_lt h)]
      · simp
      · simp [h, not_lt.mpr (le_of_lt h)]
    have hlin' : (∑ i : Fin N, b i * z4 (Function.update x w true i)) =
        (∑ i : Fin N, b i * z4 (Function.update x w false i)) + b w :=
      eq_add_of_sub_eq' hlin
    have hquad' : (∑ i : Fin N, ∑ j : Fin N,
          if i < j ∧ a i j then z4 (Function.update x w true i) * z4 (Function.update x w true j) else 0) =
        (∑ i : Fin N, ∑ j : Fin N,
          if i < j ∧ a i j then z4 (Function.update x w false i) * z4 (Function.update x w false j) else 0) +
        (∑ j : Fin N, if symA a w j then z4 (x j) else 0) :=
      eq_add_of_sub_eq' hquad
    rw [hquad', hlin']
    ring

lemma quadPhase_update_false {N : ℕ} (a : Fin N → Fin N → Bool) (b : Fin N → ZMod 4) (d : ZMod 4)
    (x : Qubits N) (w : Fin N) :
    quadPhase a b d (Function.update x w false) =
      quadPhase (fun i j => if i = w ∨ j = w then false else a i j) (Function.update b w 0) d x := by
  unfold quadPhase
  have h1 : (∑ i : Fin N, ∑ j : Fin N,
      if i < j ∧ a i j then z4 (Function.update x w false i) * z4 (Function.update x w false j) else 0) =
      ∑ i : Fin N, ∑ j : Fin N,
      if i < j ∧ (if i = w ∨ j = w then false else a i j) then z4 (x i) * z4 (x j) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i = w <;> by_cases hj : j = w <;>
      simp [hi, hj, Function.update_of_ne, z4]
  have h2 : (∑ i : Fin N, b i * z4 (Function.update x w false i)) =
      ∑ i : Fin N, Function.update b w 0 i * z4 (x i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = w
    · subst hi; simp [z4]
    · simp [Function.update_of_ne hi]
  rw [h1, h2]

lemma quadPhase_add_coeffs {N : ℕ} (a₁ a₂ : Fin N → Fin N → Bool)
    (b₁ b₂ : Fin N → ZMod 4) (d₁ d₂ : ZMod 4) (x : Qubits N) :
    quadPhase a₁ b₁ d₁ x + quadPhase a₂ b₂ d₂ x =
      quadPhase (fun i j => xor (a₁ i j) (a₂ i j)) (fun i => b₁ i + b₂ i) (d₁ + d₂) x := by
  unfold quadPhase
  have hq' : (2 : ZMod 4) * (∑ i : Fin N, ∑ j : Fin N, if i < j ∧ a₁ i j then z4 (x i) * z4 (x j) else 0) +
      (2 : ZMod 4) * (∑ i : Fin N, ∑ j : Fin N, if i < j ∧ a₂ i j then z4 (x i) * z4 (x j) else 0) =
      (2 : ZMod 4) * (∑ i : Fin N, ∑ j : Fin N, if i < j ∧ xor (a₁ i j) (a₂ i j) then z4 (x i) * z4 (x j) else 0) := by
    rw [← mul_add]
    have hs : (∑ i : Fin N, ∑ j : Fin N, if i < j ∧ a₁ i j then z4 (x i) * z4 (x j) else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if i < j ∧ a₂ i j then z4 (x i) * z4 (x j) else 0) =
        ∑ i : Fin N, ∑ j : Fin N,
          ((if i < j ∧ a₁ i j then z4 (x i) * z4 (x j) else 0) +
            (if i < j ∧ a₂ i j then z4 (x i) * z4 (x j) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
    rw [hs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · cases a₁ i j <;> cases a₂ i j <;> cases x i <;> cases x j <;> simp [hij, z4] <;> decide
    · simp [hij]
  have hl : (∑ i : Fin N, b₁ i * z4 (x i)) + (∑ i : Fin N, b₂ i * z4 (x i)) =
      ∑ i : Fin N, (b₁ i + b₂ i) * z4 (x i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  calc (2 : ZMod 4) * (∑ i, ∑ j, if i < j ∧ a₁ i j then z4 (x i) * z4 (x j) else 0) +
        (∑ i, b₁ i * z4 (x i)) + d₁ +
        ((2 : ZMod 4) * (∑ i, ∑ j, if i < j ∧ a₂ i j then z4 (x i) * z4 (x j) else 0) +
          (∑ i, b₂ i * z4 (x i)) + d₂)
      = ((2 : ZMod 4) * (∑ i, ∑ j, if i < j ∧ a₁ i j then z4 (x i) * z4 (x j) else 0) +
          (2 : ZMod 4) * (∑ i, ∑ j, if i < j ∧ a₂ i j then z4 (x i) * z4 (x j) else 0)) +
          ((∑ i, b₁ i * z4 (x i)) + (∑ i, b₂ i * z4 (x i))) + (d₁ + d₂) := by ring
    _ = _ := by rw [hq', hl]

lemma mul_z2ToZ4_affine {N : ℕ} (k : ZMod 4) (c₀ : ZMod 2) (g : Fin N → Bool) (x : Qubits N) :
    k * z2ToZ4 (c₀ + ∑ i : Fin N, if g i then toZMod2 x i else 0) =
      quadPhase (fun i j => decide (par4 k = 1) && g i && g j)
        (fun i => if g i then k * (1 + 2 * z2ToZ4 c₀) else 0) (k * z2ToZ4 c₀) x := by
  have hsum_eq : (∑ i : Fin N, z2ToZ4 (if g i then toZMod2 x i else 0)) =
      ∑ i : Fin N, if g i then z4 (x i) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases g i
    · simp [z2ToZ4]
    · simp [toZMod2, z2ToZ4_boolToZ2]
  rw [z2ToZ4_sum Finset.univ c₀ (fun i => if g i then toZMod2 x i else 0), hsum_eq]
  set S : ZMod 4 := ∑ i : Fin N, if g i then z4 (x i) else 0
  have hsq : (z2ToZ4 c₀ + S) ^ 2 = z2ToZ4 c₀ + (2 : ZMod 4) * z2ToZ4 c₀ * S + S ^ 2 := by
    rw [add_sq, z2ToZ4_sq]
  have hSsq : S ^ 2 = S +
      (2 : ZMod 4) * ∑ i : Fin N, ∑ j : Fin N, if i < j ∧ g i ∧ g j then z4 (x i) * z4 (x j) else 0 := by
    dsimp [S]
    rw [sum_sq_split_lt]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      cases g i <;> simp [z4_sq]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j <;> cases g i <;> cases g j <;> simp [hij]
  rw [hsq, hSsq]
  have hk_quad : (2 : ZMod 4) * k = (2 : ZMod 4) * (if par4 k = 1 then 1 else 0) := by
    simpa [z2ToZ4] using two_mul_eq_two_mul_z2ToZ4_par4 k
  have hq : k * ((2 : ZMod 4) * ∑ i : Fin N, ∑ j : Fin N, if i < j ∧ g i ∧ g j then z4 (x i) * z4 (x j) else 0) =
      (2 : ZMod 4) * ∑ i : Fin N, ∑ j : Fin N,
        if i < j ∧ (decide (par4 k = 1) && g i && g j) then z4 (x i) * z4 (x j) else 0 := by
    rw [← mul_assoc, mul_comm k 2, hk_quad, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hp : par4 k = 1 <;> by_cases hij : i < j <;> cases g i <;> cases g j <;>
      simp [hp, hij]
  have hl : k * (2 * z2ToZ4 c₀ * S + S) =
      ∑ i : Fin N, (if g i then k * (1 + 2 * z2ToZ4 c₀) else 0) * z4 (x i) := by
    have hfactor : k * (2 * z2ToZ4 c₀ * S + S) = (k * (1 + 2 * z2ToZ4 c₀)) * S := by ring
    rw [hfactor]
    dsimp [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases g i <;> simp [mul_comm, mul_left_comm]
  unfold quadPhase
  calc k * (z2ToZ4 c₀ + 2 * z2ToZ4 c₀ * S +
        (S + 2 * ∑ i, ∑ j, if i < j ∧ g i ∧ g j then z4 (x i) * z4 (x j) else 0))
      = k * (2 * ∑ i, ∑ j, if i < j ∧ g i ∧ g j then z4 (x i) * z4 (x j) else 0) +
          k * (2 * z2ToZ4 c₀ * S + S) + k * z2ToZ4 c₀ := by ring
    _ = _ := by rw [hq, hl]

structure QuadTemplate (N : ℕ) where
  V : Submodule (ZMod 2) (Fin N → ZMod 2)
  a : Fin N → Fin N → Bool
  bPar : Fin N → Bool
  c : ℂ
  hc : c ≠ 0

open Classical in
def MatchesTemplate {N : ℕ} (T : QuadTemplate N) (u : Qubits N → ℂ) : Prop :=
  u = 0 ∨ ∃ (x₀ : Fin N → ZMod 2) (b : Fin N → ZMod 4) (d : ZMod 4),
    (∀ i, par4 (b i) = boolToZ2 (T.bPar i)) ∧
    ∀ x : Qubits N,
      u x = if toZMod2 x - x₀ ∈ T.V then T.c * ipow (quadPhase T.a b d x) else 0

lemma matchesTemplate_zero {N : ℕ} (T : QuadTemplate N) : MatchesTemplate T 0 :=
  Or.inl rfl

/-! #### Gate action lemmas (`embedOp` on 1 and 2 qubits) -/

def emb1 {K : ℕ} (i : Fin K) : Fin 1 ↪ Fin K :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

def emb2 {K : ℕ} (i j : Fin K) (h : i ≠ j) : Fin 2 ↪ Fin K :=
  ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h
    · exact absurd hab.symm h
    · rfl⟩

lemma embedOp_mulVec {k K : ℕ} (Mt : Matrix (Qubits k) (Qubits k) ℂ) (ω : Fin k ↪ Fin K)
    (v : Qubits K → ℂ) (x : Qubits K) :
    (embedOp Mt ω *ᵥ v) x = ∑ s : Qubits k, Mt (x ∘ ω) s * v (Function.extend ω s x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, embedOp, Matrix.of_apply]
  have hL : (∑ z : Qubits K, (if ∀ a : Fin K, a ∉ Set.range ω → x a = z a then
      Mt (x ∘ ω) (z ∘ ω) else 0) * v z) =
      ∑ z ∈ Finset.univ.filter (fun z : Qubits K => ∀ a : Fin K, a ∉ Set.range ω → x a = z a),
        Mt (x ∘ ω) (z ∘ ω) * v z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  rw [hL]
  have hext : ∀ s : Qubits k, (Function.extend ω s x) ∘ ω = s := by
    intro s; funext t; simp [ω.injective.extend_apply]
  refine Finset.sum_bij' (fun z _ => z ∘ ω) (fun s _ => Function.extend ω s x)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro s _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    rw [Function.extend_apply']
    rintro ⟨t, rfl⟩; exact ha ⟨t, rfl⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext a
    by_cases ha : ∃ t, ω t = a
    · obtain ⟨t, rfl⟩ := ha
      simp [ω.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ ha]
      exact hz a (by rintro ⟨t, ht⟩; exact ha ⟨t, ht⟩)
  · intro s _; exact hext s
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have : Function.extend ω (z ∘ ω) x = z := by
      funext a
      by_cases ha : ∃ t, ω t = a
      · obtain ⟨t, rfl⟩ := ha
        simp [ω.injective.extend_apply]
      · rw [Function.extend_apply' _ _ _ ha]
        exact hz a (by rintro ⟨t, ht⟩; exact ha ⟨t, ht⟩)
    rw [this]

lemma embedOp_gate1_mulVec {K : ℕ} (M : Matrix Bool Bool ℂ) (w : Fin K)
    (v : Qubits K → ℂ) (x : Qubits K) :
    (embedOp (Gate.ofMatrix1 M).mat (emb1 w) *ᵥ v) x =
      M (x w) false * v (Function.update x w false) +
        M (x w) true * v (Function.update x w true) := by
  have h := embedOp_mulVec (k := 1) (Mt := (Gate.ofMatrix1 M).mat) (ω := emb1 w) v x
  refine h.trans ?_
  let e1 : Qubits 1 ≃ Bool :=
    { toFun := fun s => s 0
      invFun := fun b _ => b
      left_inv := fun s => funext fun i => by rw [Fin.eq_zero i]
      right_inv := fun _ => rfl }
  have hsum : (∑ s : Qubits 1, (Gate.ofMatrix1 M).mat (x ∘ emb1 w) s *
      v (Function.extend (emb1 w) s x)) =
      ∑ b : Bool, M (x w) b * v (Function.update x w b) := by
    refine Fintype.sum_equiv e1 _ _ fun s => ?_
    have hext : Function.extend (emb1 w) s x = Function.update x w (s 0) := by
      funext a
      by_cases haw : a = w
      · rw [haw]
        change Function.extend (emb1 w) s x (emb1 w 0) = Function.update x w (s 0) w
        rw [(emb1 w).injective.extend_apply, Function.update_self]
      · rw [Function.update_of_ne haw, Function.extend_apply']
        rintro ⟨t, ht⟩; exact haw ht.symm
    rw [hext]
    have h0 : x (emb1 w 0) = x w := rfl
    simp [Gate.ofMatrix1, h0, e1]
  refine hsum.trans ?_
  rw [Fintype.sum_bool, add_comm]

lemma embedOp_sGate_mulVec {K : ℕ} (w : Fin K) (v : Qubits K → ℂ) (x : Qubits K) :
    (embedOp sGate.mat (emb1 w) *ᵥ v) x = (if x w then Complex.I else 1) * v x := by
  change (embedOp (Gate.ofMatrix1 (rot (Real.pi / 2))).mat (emb1 w) *ᵥ v) x = _
  rw [embedOp_gate1_mulVec]
  by_cases hx : x w
  · have hu : Function.update x w true = x := by rw [← hx, Function.update_eq_self]
    simp [rot, hx, hu]
  · have hxf : x w = false := Bool.eq_false_iff.mpr hx
    have hu : Function.update x w false = x := by rw [← hxf, Function.update_eq_self]
    simp [rot, hxf, hu]

lemma embedOp_hadamard_mulVec {K : ℕ} (w : Fin K) (v : Qubits K → ℂ) (x : Qubits K) :
    (embedOp (Gate.ofMatrix1 hadamard).mat (emb1 w) *ᵥ v) x =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (v (Function.update x w false) + (if x w then -1 else 1) * v (Function.update x w true)) := by
  rw [embedOp_gate1_mulVec]
  by_cases hx : x w <;> simp [hadamard, hx] <;> ring

lemma embedOp_cnot_mulVec {K : ℕ} (c t : Fin K) (hct : c ≠ t) (v : Qubits K → ℂ) (x : Qubits K) :
    (embedOp (Gate.ofMatrix2 cnot).mat (emb2 c t hct) *ᵥ v) x =
      v (Function.update x t (xor (x t) (x c))) := by
  have h := embedOp_mulVec (k := 2) (Mt := (Gate.ofMatrix2 cnot).mat) (ω := emb2 c t hct) v x
  refine h.trans ?_
  let s0 : Qubits 2 := fun i => if i = 0 then x c else xor (x t) (x c)
  have h0 : x (emb2 c t hct 0) = x c := rfl
  have h1 : x (emb2 c t hct 1) = x t := rfl
  rw [Finset.sum_eq_single s0]
  · have hmat : (Gate.ofMatrix2 cnot).mat (x ∘ emb2 c t hct) s0 = 1 := by
      simp only [Gate.ofMatrix2, cnot, Matrix.submatrix_apply, Matrix.of_apply,
        Function.comp_apply, h0, h1, s0]
      rw [if_pos]
      exact ⟨rfl, by simp [Bool.xor_assoc]⟩
    have hext : Function.extend (emb2 c t hct) s0 x = Function.update x t (xor (x t) (x c)) := by
      funext a
      by_cases hac : a = c
      · rw [hac]
        change Function.extend (emb2 c t hct) s0 x (emb2 c t hct 0) = _
        rw [(emb2 c t hct).injective.extend_apply, Function.update_of_ne hct]
        simp [s0]
      · by_cases hat : a = t
        · rw [hat]
          change Function.extend (emb2 c t hct) s0 x (emb2 c t hct 1) = _
          rw [(emb2 c t hct).injective.extend_apply, Function.update_self]
          simp [s0]
        · rw [Function.update_of_ne hat, Function.extend_apply']
          rintro ⟨i, rfl⟩
          fin_cases i
          · exact hac rfl
          · exact hat rfl
    erw [hmat, one_mul, hext]
  · intro s _ hs
    have hzero : (Gate.ofMatrix2 cnot).mat (x ∘ emb2 c t hct) s = 0 := by
      simp only [Gate.ofMatrix2, Matrix.submatrix_apply, cnot, Matrix.of_apply,
        Function.comp_apply, h0, h1]
      rw [if_neg]
      rintro ⟨h1', h2'⟩
      apply hs
      funext i
      fin_cases i
      · exact h1'.symm
      · simp [s0, h1', h2', Bool.xor_assoc]
    erw [hzero, zero_mul]
  · intro h'; exact absurd (Finset.mem_univ s0) h'

lemma embedOp_tGate_mulVec {K : ℕ} (w : Fin K) (v : Qubits K → ℂ) (x : Qubits K) :
    (embedOp tGate.mat (emb1 w) *ᵥ v) x = (if x w then omega else 1) * v x := by
  change (embedOp (Gate.ofMatrix1 gateT).mat (emb1 w) *ᵥ v) x = _
  rw [embedOp_gate1_mulVec]
  have hom : Complex.exp (Complex.I * (Real.pi : ℂ) / 4) = omega := rfl
  by_cases hx : x w
  · have hu : Function.update x w true = x := by rw [← hx, Function.update_eq_self]
    simp [gateT, hx, hom, hu]
  · have hxf : x w = false := Bool.eq_false_iff.mpr hx
    have hu : Function.update x w false = x := by rw [← hxf, Function.update_eq_self]
    simp [gateT, hxf, hu]

lemma proj_mulVec {K : ℕ} (q : Fin K) (b : Bool) (v : Qubits K → ℂ) :
    AdaptiveCircuit.proj q b *ᵥ v = fun x => if x q = b then v x else 0 := by
  funext x
  simp only [AdaptiveCircuit.proj, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-! #### Closure under `S`, `proj`, `CNOT`, and `H` -/

def stepS {N : ℕ} (T : QuadTemplate N) (w : Fin N) : QuadTemplate N where
  V := T.V
  a := T.a
  bPar := Function.update T.bPar w (!T.bPar w)
  c := T.c
  hc := T.hc

lemma matchesTemplate_S {N : ℕ} (T : QuadTemplate N) (w : Fin N) {u : Qubits N → ℂ}
    (hu : MatchesTemplate T u) :
    MatchesTemplate (stepS T w) (embedOp sGate.mat (emb1 w) *ᵥ u) := by
  classical
  rcases hu with rfl | ⟨x₀, b, d, hb, hu⟩
  · rw [Matrix.mulVec_zero]; exact matchesTemplate_zero _
  · right
    refine ⟨x₀, Function.update b w (b w + 1), d, ?_, ?_⟩
    · intro i
      by_cases hi : i = w
      · subst hi
        simp only [Function.update_self, stepS, map_add, map_one, hb i]
        cases T.bPar i <;> decide
      · simp [Function.update_of_ne hi, stepS, hb i]
    · intro x
      rw [embedOp_sGate_mulVec, hu x]
      dsimp [stepS]
      have hphase : quadPhase T.a (Function.update b w (b w + 1)) d x =
          quadPhase T.a b d x + z4 (x w) := by
        unfold quadPhase
        have hsum : (∑ i : Fin N, Function.update b w (b w + 1) i * z4 (x i)) =
            (∑ i : Fin N, b i * z4 (x i)) + z4 (x w) := by
          have hsub : (∑ i : Fin N, Function.update b w (b w + 1) i * z4 (x i)) -
              (∑ i : Fin N, b i * z4 (x i)) = z4 (x w) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single w]
            · simp; ring
            · intro i _ hi; simp [Function.update_of_ne hi]
            · intro hw; exact absurd (Finset.mem_univ w) hw
          exact eq_add_of_sub_eq' hsub
        rw [hsum]; ring
      change (if x w then Complex.I else 1) *
          (if toZMod2 x - x₀ ∈ T.V then T.c * ipow (quadPhase T.a b d x) else 0) =
        if toZMod2 x - x₀ ∈ T.V then T.c * ipow (quadPhase T.a (Function.update b w (b w + 1)) d x) else 0
      by_cases hmem : toZMod2 x - x₀ ∈ T.V
      · rw [if_pos hmem, if_pos hmem, hphase, ipow_add, ipow_z4]
        by_cases hx : x w <;> simp [hx] <;> ring
      · rw [if_neg hmem, if_neg hmem]; simp

open Classical in
noncomputable def stepProj {N : ℕ} (T : QuadTemplate N) (q : Fin N) : QuadTemplate N :=
  if ∀ y ∈ T.V, y q = 0 then T
  else { T with V := T.V ⊓ LinearMap.ker (LinearMap.proj q) }

lemma matchesTemplate_proj {N : ℕ} (T : QuadTemplate N) (q : Fin N) (bit : Bool)
    {u : Qubits N → ℂ} (hu : MatchesTemplate T u) :
    MatchesTemplate (stepProj T q) (AdaptiveCircuit.proj q bit *ᵥ u) := by
  classical
  rcases hu with rfl | ⟨x₀, b, d, hb, hu⟩
  · rw [Matrix.mulVec_zero]; exact matchesTemplate_zero _
  · unfold stepProj
    by_cases hconst : ∀ y ∈ T.V, y q = 0
    · rw [if_pos hconst]
      by_cases hbit : boolToZ2 bit = x₀ q
      · right
        refine ⟨x₀, b, d, hb, fun x => ?_⟩
        rw [proj_mulVec]
        simp only
        by_cases hx : x q = bit
        · rw [if_pos hx]; exact hu x
        · rw [if_neg hx]
          by_cases hmem : toZMod2 x - x₀ ∈ T.V
          · exfalso
            have hxq : toZMod2 x q = x₀ q := by
              have := hconst (toZMod2 x - x₀) hmem
              simp only [Pi.sub_apply] at this
              exact sub_eq_zero.mp this
            rw [← hbit] at hxq
            apply hx
            revert hxq
            simp only [toZMod2, boolToZ2]
            cases x q <;> cases bit <;> decide
          · rw [if_neg hmem]
      · left
        funext x
        rw [proj_mulVec]
        simp only
        by_cases hx : x q = bit
        · rw [if_pos hx, hu x]
          by_cases hmem : toZMod2 x - x₀ ∈ T.V
          · exfalso
            have hxq : toZMod2 x q = x₀ q := by
              have := hconst (toZMod2 x - x₀) hmem
              simp only [Pi.sub_apply] at this
              exact sub_eq_zero.mp this
            apply hbit
            calc
              boolToZ2 bit = boolToZ2 (x q) := by rw [hx]
              _ = toZMod2 x q := rfl
              _ = x₀ q := hxq
          · rw [if_neg hmem]; rfl
        · rw [if_neg hx]; rfl
    · rw [if_neg hconst]
      push Not at hconst
      obtain ⟨y₀, hy₀, hy₀q⟩ := hconst
      have hy₀q1 : y₀ q = 1 := by
        rcases zmod2_cases (y₀ q) with h | h
        · exact absurd h hy₀q
        · exact h
      let x₀' : Fin N → ZMod 2 := if x₀ q = boolToZ2 bit then x₀ else x₀ + y₀
      have hx₀'_sub : x₀' - x₀ ∈ T.V := by
        dsimp [x₀']
        split_ifs
        · simp
        · simpa using hy₀
      have hx₀'q : x₀' q = boolToZ2 bit := by
        dsimp [x₀']
        split_ifs with h
        · exact h
        · simp only [Pi.add_apply, hy₀q1]
          rcases zmod2_cases (x₀ q) with h0 | h0 <;> cases bit <;> simp [boolToZ2, h0] at h ⊢
      right
      refine ⟨x₀', b, d, hb, fun x => ?_⟩
      rw [proj_mulVec]
      simp only [hu x]
      change (if x q = bit then
          if toZMod2 x - x₀ ∈ T.V then T.c * ipow (quadPhase T.a b d x) else 0 else 0) =
        if toZMod2 x - x₀' ∈ T.V ⊓ LinearMap.ker (LinearMap.proj q) then
          T.c * ipow (quadPhase T.a b d x) else 0
      simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply]
      have hiff : (x q = bit ∧ toZMod2 x - x₀ ∈ T.V) ↔
          (toZMod2 x - x₀' ∈ T.V ∧ (toZMod2 x - x₀') q = 0) := by
        have hV : toZMod2 x - x₀ ∈ T.V ↔ toZMod2 x - x₀' ∈ T.V := by
          have hsub : toZMod2 x - x₀ = (toZMod2 x - x₀') + (x₀' - x₀) := by abel
          have hsub' : toZMod2 x - x₀' = (toZMod2 x - x₀) - (x₀' - x₀) := by abel
          exact ⟨fun h => hsub' ▸ T.V.sub_mem h hx₀'_sub, fun h => hsub ▸ T.V.add_mem h hx₀'_sub⟩
        have hq_iff : x q = bit ↔ (toZMod2 x - x₀') q = 0 := by
          simp only [Pi.sub_apply, sub_eq_zero, hx₀'q, toZMod2, boolToZ2]
          cases x q <;> cases bit <;> decide
        rw [hV, hq_iff, and_comm]
      by_cases h1 : x q = bit <;> by_cases h2 : toZMod2 x - x₀ ∈ T.V <;>
        by_cases h3 : toZMod2 x - x₀' ∈ T.V ∧ (toZMod2 x - x₀') q = 0 <;>
        simp_all

def cnotLin {N : ℕ} (c t : Fin N) : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) where
  toFun z i := if i = t then z t + z c else z i
  map_add' x y := by
    ext i
    split_ifs with h <;> simp [h] <;> ring
  map_smul' r x := by
    ext i
    split_ifs with h <;> simp [h] <;> ring

lemma cnotLin_invol {N : ℕ} (c t : Fin N) (hct : c ≠ t) (z : Fin N → ZMod 2) :
    cnotLin c t (cnotLin c t z) = z := by
  ext i
  by_cases hit : i = t
  · subst hit
    simp only [cnotLin, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, hct]
    rw [add_assoc]
    rcases zmod2_cases (z c) with hzc | hzc <;> simp [hzc]
  · simp [cnotLin, hit]

def stepCNOT {N : ℕ} (T : QuadTemplate N) (c t : Fin N) : QuadTemplate N where
  V := T.V.map (cnotLin c t)
  a i j :=
    xor (T.a i j)
      (decide (i < j) &&
        xor (if i = c ∧ j ≠ t then symA T.a t j else if j = c ∧ i ≠ t then symA T.a t i else false)
            (if (i = c ∧ j = t) ∨ (i = t ∧ j = c) then T.bPar t else false))
  bPar i := if i = c then xor (T.bPar c) (T.bPar t) else T.bPar i
  c := T.c
  hc := T.hc

lemma matchesTemplate_CNOT {N : ℕ} (T : QuadTemplate N) (c t : Fin N) (hct : c ≠ t)
    {u : Qubits N → ℂ} (hu : MatchesTemplate T u) :
    MatchesTemplate (stepCNOT T c t) (embedOp (Gate.ofMatrix2 cnot).mat (emb2 c t hct) *ᵥ u) := by
  rcases hu with rfl | ⟨x₀, b, d, hb, hu⟩
  · rw [Matrix.mulVec_zero]; exact matchesTemplate_zero _
  · let b' : Fin N → ZMod 4 := fun i =>
      if i = c then b c + b t + (if symA T.a t c then 2 else 0) else b i
    right
    refine ⟨cnotLin c t x₀, b', d, ?_, ?_⟩
    · intro i
      dsimp [b', stepCNOT]
      by_cases hic : i = c
      · subst hic
        simp only [↓reduceIte, map_add, hb i, hb t]
        have h2 : par4 (if symA T.a t i then (2 : ZMod 4) else 0) = 0 := by
          cases symA T.a t i <;> simp
        rw [h2, add_zero]
        cases T.bPar i <;> cases T.bPar t <;> simp [boolToZ2]
      · simp [hic, hb i]
    · intro x
      rw [embedOp_cnot_mulVec]
      let y : Qubits N := Function.update x t (xor (x t) (x c))
      rw [hu y]
      have hy_lin : toZMod2 y = cnotLin c t (toZMod2 x) := by
        ext i
        by_cases hit : i = t
        · subst hit
          simp only [y, toZMod2, Function.update_self, cnotLin, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
          cases x i <;> cases x c <;> decide
        · simp [y, toZMod2, cnotLin, hit]
      have hV : toZMod2 y - x₀ ∈ T.V ↔ toZMod2 x - cnotLin c t x₀ ∈ (stepCNOT T c t).V := by
        dsimp [stepCNOT]
        rw [hy_lin, show cnotLin c t (toZMod2 x) - x₀ =
          cnotLin c t (toZMod2 x - cnotLin c t x₀) by rw [map_sub, cnotLin_invol c t hct]]
        constructor
        · intro h
          refine ⟨cnotLin c t (toZMod2 x - cnotLin c t x₀), h, ?_⟩
          rw [cnotLin_invol c t hct]
        · rintro ⟨v, hv, heq⟩
          have heq' := congrArg (cnotLin c t) heq
          rw [cnotLin_invol c t hct] at heq'
          rwa [← heq']
      have hphase : quadPhase T.a b d y = quadPhase (stepCNOT T c t).a b' d x := by
        have hupd1 := quadPhase_update_eq T.a b d x t (xor (x t) (x c))
        have hupd2 := quadPhase_update_eq T.a b d x t (x t)
        have hx_upd : Function.update x t (x t) = x := Function.update_eq_self t x
        rw [hx_upd] at hupd2
        have hdiff_bit : z4 (xor (x t) (x c)) - z4 (x t) =
            z4 (x c) + 2 * z4 (x t) * z4 (x c) := by
          cases x t <;> cases x c <;> decide
        have hcomb : quadPhase T.a b d y =
            quadPhase T.a b d x +
              ((2 : ZMod 4) * (∑ j : Fin N, if symA T.a t j then z4 (x j) else 0) + b t) *
                (z4 (x c) + 2 * z4 (x t) * z4 (x c)) := by
          have hsub : quadPhase T.a b d y - quadPhase T.a b d x =
              ((2 : ZMod 4) * (∑ j : Fin N, if symA T.a t j then z4 (x j) else 0) + b t) *
                (z4 (xor (x t) (x c)) - z4 (x t)) := by
            change quadPhase T.a b d (Function.update x t (xor (x t) (x c))) - quadPhase T.a b d x = _
            rw [hupd1, hupd2]
            ring
          rw [← hdiff_bit]
          exact eq_add_of_sub_eq' hsub
        have h2bt : (2 : ZMod 4) * b t = (2 : ZMod 4) * z4 (T.bPar t) := by
          rw [two_mul_eq_two_mul_z2ToZ4_par4, hb t, z2ToZ4_boolToZ2]
        have hprod_eq : ((2 : ZMod 4) * (∑ j : Fin N, if symA T.a t j then z4 (x j) else 0) + b t) *
              (z4 (x c) + 2 * z4 (x t) * z4 (x c)) =
            quadPhase
              (fun i j => decide (i < j) &&
                xor (if i = c ∧ j ≠ t then symA T.a t j else if j = c ∧ i ≠ t then symA T.a t i else false)
                    (if (i = c ∧ j = t) ∨ (i = t ∧ j = c) then T.bPar t else false))
              (fun i => if i = c then b t + (if symA T.a t c then 2 else 0) else 0)
              0 x := by
          have hterm1 : ((2 : ZMod 4) * (∑ j : Fin N, if symA T.a t j then z4 (x j) else 0)) *
              (z4 (x c) + 2 * z4 (x t) * z4 (x c)) =
              (2 : ZMod 4) * ∑ j : Fin N, if symA T.a t j then z4 (x j) * z4 (x c) else 0 := by
            calc ((2 : ZMod 4) * (∑ j : Fin N, if symA T.a t j then z4 (x j) else 0)) *
                  (z4 (x c) + 2 * z4 (x t) * z4 (x c))
                = (2 : ZMod 4) * ((∑ j : Fin N, if symA T.a t j then z4 (x j) else 0) * z4 (x c)) +
                  (2 * 2 : ZMod 4) * ((∑ j : Fin N, if symA T.a t j then z4 (x j) else 0) *
                    (z4 (x t) * z4 (x c))) := by ring
              _ = (2 : ZMod 4) * ((∑ j : Fin N, if symA T.a t j then z4 (x j) else 0) * z4 (x c)) := by
                  rw [show (2 * 2 : ZMod 4) = 0 by decide, zero_mul, add_zero]
              _ = (2 : ZMod 4) * ∑ j : Fin N, if symA T.a t j then z4 (x j) * z4 (x c) else 0 := by
                  rw [Finset.sum_mul]
                  congr 1
                  refine Finset.sum_congr rfl fun j _ => ?_
                  split_ifs <;> simp
          have hterm2 : b t * (z4 (x c) + 2 * z4 (x t) * z4 (x c)) =
              b t * z4 (x c) + (2 : ZMod 4) * z4 (T.bPar t) * z4 (x t) * z4 (x c) := by
            calc b t * (z4 (x c) + 2 * z4 (x t) * z4 (x c))
                = b t * z4 (x c) + ((2 : ZMod 4) * b t) * z4 (x t) * z4 (x c) := by ring
              _ = b t * z4 (x c) + (2 : ZMod 4) * z4 (T.bPar t) * z4 (x t) * z4 (x c) := by
                  rw [h2bt]
          have hsplit_c : (2 : ZMod 4) * (∑ j : Fin N, if symA T.a t j then z4 (x j) * z4 (x c) else 0) =
              (if symA T.a t c then 2 else 0) * z4 (x c) +
              (2 : ZMod 4) * ∑ j : Fin N,
                if j ≠ c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0 := by
            have hsep : ∀ j : Fin N,
                (if symA T.a t j then z4 (x j) * z4 (x c) else 0) =
                (if j = c then (if symA T.a t c then z4 (x c) * z4 (x c) else 0) else 0) +
                (if j ≠ c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0) := by
              intro j
              by_cases hjc : j = c
              · subst hjc; simp [hct]
              · by_cases hjt : j = t
                · subst hjt; simp [symA, hjc]
                · simp [hjc, hjt]
            have hdecomp : (∑ j : Fin N, if symA T.a t j then z4 (x j) * z4 (x c) else 0) =
                (if symA T.a t c then z4 (x c) * z4 (x c) else 0) +
                ∑ j : Fin N, if j ≠ c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0 := by
              calc (∑ j : Fin N, if symA T.a t j then z4 (x j) * z4 (x c) else 0)
                  = ∑ j : Fin N, ((if j = c then (if symA T.a t c then z4 (x c) * z4 (x c) else 0) else 0) +
                      (if j ≠ c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0)) :=
                    Finset.sum_congr rfl fun j _ => hsep j
                _ = (∑ j : Fin N, if j = c then (if symA T.a t c then z4 (x c) * z4 (x c) else 0) else 0) +
                    ∑ j : Fin N, if j ≠ c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0 :=
                    Finset.sum_add_distrib
                _ = _ := by
                    congr 1; exact sum_ite_eq_single c _
            rw [hdecomp, mul_add]
            congr 1
            cases symA T.a t c
            · simp
            · simp [z4_mul_self]
          have hlin_eq : (if symA T.a t c then (2 : ZMod 4) else 0) * z4 (x c) + b t * z4 (x c) =
              ∑ i : Fin N, (if i = c then b t + (if symA T.a t c then 2 else 0) else 0) * z4 (x i) := by
            rw [Finset.sum_eq_single c]
            · cases symA T.a t c <;> simp <;> ring
            · intro i _ hi; simp [hi]
            · intro hc; exact absurd (Finset.mem_univ c) hc
          have hquad_eq : (2 : ZMod 4) * (∑ j : Fin N,
                if j ≠ c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0) +
              (2 : ZMod 4) * z4 (T.bPar t) * z4 (x t) * z4 (x c) =
              (2 : ZMod 4) * ∑ i : Fin N, ∑ j : Fin N,
                if i < j ∧ (decide (i < j) &&
                  xor (if i = c ∧ j ≠ t then symA T.a t j else if j = c ∧ i ≠ t then symA T.a t i else false)
                      (if (i = c ∧ j = t) ∨ (i = t ∧ j = c) then T.bPar t else false))
                then z4 (x i) * z4 (x j) else 0 := by
            have hA : (∑ j : Fin N, if j ≠ c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0) =
                ∑ i : Fin N, ∑ j : Fin N,
                  if i < j ∧ (if i = c ∧ j ≠ t then symA T.a t j else if j = c ∧ i ≠ t then symA T.a t i else false)
                  then z4 (x i) * z4 (x j) else 0 := by
              have hsplit_j : ∀ j : Fin N,
                  (if j ≠ c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0) =
                  (if c < j ∧ j ≠ t ∧ symA T.a t j then z4 (x c) * z4 (x j) else 0) +
                  (if j < c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0) := by
                intro j
                rcases lt_trichotomy c j with h | rfl | h
                · simp [h, ne_of_gt h, not_lt.mpr (le_of_lt h), mul_comm]
                · simp
                · simp [h, ne_of_lt h, not_lt.mpr (le_of_lt h)]
              have hL1 : (∑ j : Fin N, if j ≠ c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0) =
                  (∑ j : Fin N, if c < j ∧ j ≠ t ∧ symA T.a t j then z4 (x c) * z4 (x j) else 0) +
                  (∑ j : Fin N, if j < c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0) := by
                calc _ = ∑ j : Fin N, ((if c < j ∧ j ≠ t ∧ symA T.a t j then z4 (x c) * z4 (x j) else 0) +
                      (if j < c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0)) :=
                    Finset.sum_congr rfl fun j _ => hsplit_j j
                  _ = _ := Finset.sum_add_distrib
              rw [hL1]
              have hR1 : (∑ i : Fin N, ∑ j : Fin N,
                  if i < j ∧ (if i = c ∧ j ≠ t then symA T.a t j else if j = c ∧ i ≠ t then symA T.a t i else false)
                  then z4 (x i) * z4 (x j) else 0) =
                  (∑ j : Fin N, if c < j ∧ j ≠ t ∧ symA T.a t j then z4 (x c) * z4 (x j) else 0) +
                  (∑ i : Fin N, if i < c ∧ i ≠ t ∧ symA T.a t i then z4 (x i) * z4 (x c) else 0) := by
                have hsplit_ij : ∀ i j : Fin N,
                    (if i < j ∧ (if i = c ∧ j ≠ t then symA T.a t j else if j = c ∧ i ≠ t then symA T.a t i else false)
                    then z4 (x i) * z4 (x j) else 0) =
                    (if i = c then (if c < j ∧ j ≠ t ∧ symA T.a t j then z4 (x c) * z4 (x j) else 0) else 0) +
                    (if j = c then (if i < c ∧ i ≠ t ∧ symA T.a t i then z4 (x i) * z4 (x c) else 0) else 0) := by
                  intro i j
                  by_cases hic : i = c <;> by_cases hjc : j = c
                  · subst hic hjc; simp
                  · subst hic; simp [hjc]
                  · subst hjc; simp [hic]
                  · simp [hic, hjc]
                calc (∑ i : Fin N, ∑ j : Fin N,
                      if i < j ∧ (if i = c ∧ j ≠ t then symA T.a t j else if j = c ∧ i ≠ t then symA T.a t i else false)
                      then z4 (x i) * z4 (x j) else 0)
                    = ∑ i : Fin N, ∑ j : Fin N,
                        ((if i = c then (if c < j ∧ j ≠ t ∧ symA T.a t j then z4 (x c) * z4 (x j) else 0) else 0) +
                         (if j = c then (if i < c ∧ i ≠ t ∧ symA T.a t i then z4 (x i) * z4 (x c) else 0) else 0)) :=
                      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit_ij i j
                  _ = (∑ i : Fin N, ∑ j : Fin N,
                        if i = c then (if c < j ∧ j ≠ t ∧ symA T.a t j then z4 (x c) * z4 (x j) else 0) else 0) +
                      (∑ i : Fin N, ∑ j : Fin N,
                        if j = c then (if i < c ∧ i ≠ t ∧ symA T.a t i then z4 (x i) * z4 (x c) else 0) else 0) := by
                      simp only [Finset.sum_add_distrib]
                  _ = _ := by
                      congr 1
                      · rw [Finset.sum_eq_single c]
                        · simp
                        · intro i _ hi; simp [hi]
                        · intro hc; exact absurd (Finset.mem_univ c) hc
                      · rw [Finset.sum_comm, Finset.sum_eq_single c]
                        · simp
                        · intro j _ hj; simp [hj]
                        · intro hc; exact absurd (Finset.mem_univ c) hc
              exact hR1.symm
            have hB : z4 (T.bPar t) * z4 (x t) * z4 (x c) =
                ∑ i : Fin N, ∑ j : Fin N,
                  if i < j ∧ (if (i = c ∧ j = t) ∨ (i = t ∧ j = c) then T.bPar t else false)
                  then z4 (x i) * z4 (x j) else 0 := by
              rcases lt_trichotomy c t with hlt | heq | hgt
              · rw [Finset.sum_eq_single c]
                · rw [Finset.sum_eq_single t]
                  · cases T.bPar t <;> simp [hlt, hct, z4, mul_comm, mul_left_comm]
                  · intro j _ hjt
                    by_cases hjc : j = c
                    · subst hjc; simp [hlt, hct, hjt]
                    · simp [hjt, hjc, hct]
                  · intro ht; exact absurd (Finset.mem_univ t) ht
                · intro i _ hic
                  refine Finset.sum_eq_zero fun j _ => ?_
                  by_cases hit : i = t
                  · subst hit
                    by_cases hjc : j = c
                    · subst hjc; simp [not_lt.mpr (le_of_lt hlt)]
                    · simp [hic, hjc]
                  · simp [hic, hit]
                · intro hc; exact absurd (Finset.mem_univ c) hc
              · exact absurd heq hct
              · rw [Finset.sum_eq_single t]
                · rw [Finset.sum_eq_single c]
                  · cases T.bPar t <;> simp [hgt, hct, Ne.symm hct, z4, mul_comm, mul_left_comm]
                  · intro j _ hjc
                    by_cases hjt : j = t
                    · subst hjt; simp [hgt, hct, hjc]
                    · simp [hjc, hjt, Ne.symm hct]
                  · intro hc; exact absurd (Finset.mem_univ c) hc
                · intro i _ hit
                  refine Finset.sum_eq_zero fun j _ => ?_
                  by_cases hic : i = c
                  · subst hic
                    by_cases hjt : j = t
                    · subst hjt; simp [not_lt.mpr (le_of_lt hgt)]
                    · simp [hit, hjt]
                  · simp [hit, hic]
                · intro ht; exact absurd (Finset.mem_univ t) ht
            rw [hA, show (2 : ZMod 4) * z4 (T.bPar t) * z4 (x t) * z4 (x c) =
              2 * (z4 (T.bPar t) * z4 (x t) * z4 (x c)) by ring, hB]
            have hdisj : ∀ i j : Fin N, i < j →
                ((if i = c ∧ j ≠ t then symA T.a t j else if j = c ∧ i ≠ t then symA T.a t i else false) = true →
                  (if (i = c ∧ j = t) ∨ (i = t ∧ j = c) then T.bPar t else false) = false) := by
              intro i j hij h1
              by_cases ha1 : i = c ∧ j ≠ t
              · simp [ha1.1, ha1.2, hct]
              · by_cases ha2 : j = c ∧ i ≠ t
                · have hic : i ≠ c := ha2.1 ▸ ne_of_lt hij
                  simp [hic, ha2.2]
                · simp [ha1, ha2] at h1
            rw [← mul_add]
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i < j
            · simp only [hij, true_and, decide_true, Bool.true_and]
              cases hA1 : (if i = c ∧ j ≠ t then symA T.a t j else if j = c ∧ i ≠ t then symA T.a t i else false)
              · simp
              · have hB0 := hdisj i j hij hA1
                simp [hB0]
            · simp [hij]
          unfold quadPhase
          rw [add_mul, hterm1, hterm2, hsplit_c]
          calc (if symA T.a t c then (2 : ZMod 4) else 0) * z4 (x c) +
                (2 : ZMod 4) * ∑ j, (if j ≠ c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0) +
                (b t * z4 (x c) + 2 * z4 (T.bPar t) * z4 (x t) * z4 (x c))
              = ((2 : ZMod 4) * ∑ j, (if j ≠ c ∧ j ≠ t ∧ symA T.a t j then z4 (x j) * z4 (x c) else 0) +
                  2 * z4 (T.bPar t) * z4 (x t) * z4 (x c)) +
                ((if symA T.a t c then 2 else 0) * z4 (x c) + b t * z4 (x c)) := by ring
            _ = _ := by rw [hquad_eq, hlin_eq]; ring
        rw [hcomb, hprod_eq, quadPhase_add_coeffs]
        dsimp [stepCNOT, b']
        congr 1
        · funext i; by_cases hic : i = c <;> simp [hic]; ring
        · ring
      rw [hV, hphase]; rfl

lemma exists_ellVec {N : ℕ} {V : Submodule (ZMod 2) (Fin N → ZMod 2)} {w : Fin N}
    (hw : Pi.single w (1 : ZMod 2) ∉ V) :
    ∃ ℓ : Fin N → Bool, ℓ w = true ∧ ∀ v ∈ V, (∑ i : Fin N, if ℓ i then v i else 0) = 0 := by
  classical
  obtain ⟨C, hVC⟩ := Submodule.exists_isCompl V
  let p : (Fin N → ZMod 2) →ₗ[ZMod 2] C := C.projectionOnto V hVC.symm
  have hpew : (p (Pi.single w 1) : Fin N → ZMod 2) ≠ 0 := by
    intro h0
    have hmem : Pi.single w (1 : ZMod 2) ∈ V := by
      have hp0 : p (Pi.single w 1) = 0 := Subtype.ext h0
      exact (Submodule.projectionOnto_apply_eq_zero_iff hVC.symm).mp hp0
    exact hw hmem
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, (p (Pi.single w 1) : Fin N → ZMod 2) i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hpew (funext hall)
  let φ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i₀).comp (C.subtype.comp p)
  have hφ_ew : φ (Pi.single w 1) = 1 := by
    change (p (Pi.single w 1) : Fin N → ZMod 2) i₀ = 1
    rcases zmod2_cases ((p (Pi.single w 1) : Fin N → ZMod 2) i₀) with h | h
    · exact absurd h hi₀
    · exact h
  have hφ_V : ∀ v ∈ V, φ v = 0 := by
    intro v hv
    have hpv : p v = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hVC.symm).mpr hv
    simp [φ, hpv]
  let ℓ : Fin N → Bool := fun i => decide (φ (Pi.single i 1) = 1)
  refine ⟨ℓ, by simp [ℓ, hφ_ew], fun v hv => ?_⟩
  have hv_sum : v = ∑ i : Fin N, v i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hφ_val : φ v = ∑ i : Fin N, if ℓ i then v i else 0 := by
    conv_lhs => rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    dsimp [ℓ]
    rcases zmod2_cases (φ (Pi.single i 1)) with hφi | hφi <;> simp [hφi]
  rw [← hφ_val]
  exact hφ_V v hv

open Classical in
noncomputable def ellVec {N : ℕ} (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (w : Fin N) :
    Fin N → Bool :=
  if h : Pi.single w (1 : ZMod 2) ∉ V then Classical.choose (exists_ellVec h) else fun _ => false

lemma ellVec_w {N : ℕ} {V : Submodule (ZMod 2) (Fin N → ZMod 2)} {w : Fin N}
    (hw : Pi.single w (1 : ZMod 2) ∉ V) : ellVec V w w = true := by
  classical
  dsimp [ellVec]
  rw [dif_pos hw]
  exact (Classical.choose_spec (exists_ellVec hw)).1

lemma ellVec_mem_V {N : ℕ} {V : Submodule (ZMod 2) (Fin N → ZMod 2)} {w : Fin N}
    (hw : Pi.single w (1 : ZMod 2) ∉ V) {v : Fin N → ZMod 2} (hv : v ∈ V) :
    (∑ i : Fin N, if ellVec V w i then v i else 0) = 0 := by
  classical
  have hspec := (Classical.choose_spec (exists_ellVec hw)).2 v hv
  have hell : ellVec V w = Classical.choose (exists_ellVec hw) := by
    simp only [ellVec, dif_pos hw]
  rw [hell]
  exact hspec

def hadAlpha {N : ℕ} (a : Fin N → Fin N → Bool) (w j : Fin N) : Bool :=
  decide (j ≠ w) && symA a w j

def hadPhi {N : ℕ} (a : Fin N → Fin N → Bool) (w : Fin N) :
    (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun z := z w + ∑ j : Fin N, if hadAlpha a w j then z j else 0
  map_add' x y := by
    simp only [Pi.add_apply]
    have hsum : (∑ j : Fin N, if hadAlpha a w j then x j + y j else 0) =
        (∑ j : Fin N, if hadAlpha a w j then x j else 0) +
        (∑ j : Fin N, if hadAlpha a w j then y j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hsum]; ring
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

lemma hadPhi_ew {N : ℕ} (a : Fin N → Fin N → Bool) (w : Fin N) :
    hadPhi a w (Pi.single w 1) = 1 := by
  simp only [hadPhi, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ↓reduceIte]
  have hzero : (∑ j : Fin N, if hadAlpha a w j then if j = w then (1 : ZMod 2) else 0 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = w
    · subst hj; simp [hadAlpha]
    · simp [hj]
  rw [hzero, add_zero]

lemma quadPhase_congr_a {N : ℕ} {a₁ a₂ : Fin N → Fin N → Bool} (b : Fin N → ZMod 4) (d : ZMod 4)
    (x : Qubits N) (h : ∀ i j, i < j → a₁ i j = a₂ i j) :
    quadPhase a₁ b d x = quadPhase a₂ b d x := by
  unfold quadPhase
  have hsum : (∑ i : Fin N, ∑ j : Fin N, if i < j ∧ a₁ i j then z4 (x i) * z4 (x j) else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j ∧ a₂ i j then z4 (x i) * z4 (x j) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp [hij, h i j hij]
    · simp [hij]
  rw [hsum]

lemma two_mul_if_add_if (p q : Bool) (uv : ZMod 4) :
    (2 : ZMod 4) * ((if p then uv else 0) + (if q then uv else 0)) =
      (2 : ZMod 4) * (if xor p q then uv else 0) := by
  cases p <;> cases q
  · simp
  · simp
  · simp
  · simp; rw [← two_mul, ← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]

open Classical in
noncomputable def stepH_not_mem {N : ℕ} (T : QuadTemplate N) (w : Fin N) : QuadTemplate N :=
  let ℓ := ellVec T.V w
  { V := T.V ⊔ Submodule.span (ZMod 2) {Pi.single w 1}
    a := fun i j =>
      xor (if i = w ∨ j = w then false else T.a i j)
          (decide (i < j) &&
            xor (if i = w then ℓ j else if j = w then ℓ i else false)
                (if i ≠ w ∧ j ≠ w then
                  xor (xor (symA T.a w i && ℓ j) (symA T.a w j && ℓ i))
                      (T.bPar w && ℓ i && ℓ j)
                 else false))
    bPar := fun i => if i = w then false else xor (T.bPar i) (T.bPar w && ℓ i)
    c := T.c * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    hc := mul_ne_zero T.hc (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))) }

open Classical in
noncomputable def stepH {N : ℕ} (T : QuadTemplate N) (w : Fin N) : QuadTemplate N :=
  if hw : Pi.single w (1 : ZMod 2) ∈ T.V then
    if T.bPar w = false then
      { V := T.V ⊓ LinearMap.ker (hadPhi T.a w)
        a := fun i j => if i = w ∨ j = w then false else T.a i j
        bPar := Function.update T.bPar w false
        c := T.c * (Real.sqrt 2 : ℂ)
        hc := mul_ne_zero T.hc (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))) }
    else
      { V := T.V
        a := fun i j =>
          xor (if i = w ∨ j = w then false else T.a i j)
              (decide (i < j) && (decide (i = w) || hadAlpha T.a w i) &&
                (decide (j = w) || hadAlpha T.a w j))
        bPar := fun i => if i = w then true else xor (T.bPar i) (hadAlpha T.a w i)
        c := T.c * omega
        hc := mul_ne_zero T.hc omega_ne_zero }
  else
    stepH_not_mem T w

lemma matchesTemplate_H_not_mem {N : ℕ} (T : QuadTemplate N) (w : Fin N)
    (hw : Pi.single w (1 : ZMod 2) ∉ T.V) {u : Qubits N → ℂ}
    (hu : MatchesTemplate T u) :
    MatchesTemplate (stepH_not_mem T w) (embedOp (Gate.ofMatrix1 hadamard).mat (emb1 w) *ᵥ u) := by
  classical
  rcases hu with rfl | ⟨x₀, b, d, hb, hu⟩
  · rw [Matrix.mulVec_zero]; exact matchesTemplate_zero _
  · let ew : Fin N → ZMod 2 := Pi.single w 1
    let ℓ : Fin N → Bool := ellVec T.V w
    have hℓw : ℓ w = true := ellVec_w hw
    have hℓV : ∀ v ∈ T.V, (∑ i : Fin N, if ℓ i then v i else 0) = 0 := fun v hv => ellVec_mem_V hw hv
    let gℓ : Fin N → Bool := fun j => decide (j ≠ w) && ℓ j
    let a' : Fin N → Fin N → Bool := fun i j =>
      xor (if i = w ∨ j = w then false else T.a i j)
          (decide (i < j) &&
            xor (if i = w then ℓ j else if j = w then ℓ i else false)
                (if i ≠ w ∧ j ≠ w then
                  xor (xor (symA T.a w i && ℓ j) (symA T.a w j && ℓ i))
                      (T.bPar w && ℓ i && ℓ j)
                 else false))
    let c₀ : ZMod 2 := ∑ i : Fin N, if ℓ i then x₀ i else 0
    let b' : Fin N → ZMod 4 := fun i =>
      if i = w then 2 * z2ToZ4 c₀
      else b i + (if symA T.a w i then 2 * z2ToZ4 c₀ else 0) +
        (if symA T.a w i && ℓ i then 2 else 0) +
        (if ℓ i then b w * (1 + 2 * z2ToZ4 c₀) else 0)
    let d' : ZMod 4 := d + b w * z2ToZ4 c₀
    have hstep : stepH_not_mem T w =
        { V := T.V ⊔ Submodule.span (ZMod 2) {ew}
          a := a'
          bPar := fun i => if i = w then false else xor (T.bPar i) (T.bPar w && ℓ i)
          c := T.c * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          hc := mul_ne_zero T.hc (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))) } := rfl
    rw [hstep]
    right
    refine ⟨x₀, b', d', ?_, ?_⟩
    · intro i
      dsimp [b']
      by_cases hiw : i = w
      · subst hiw; simp only [↓reduceIte, map_mul]; have : par4 2 = 0 := by decide
        rw [this, zero_mul]; rfl
      · simp only [hiw, ↓reduceIte, map_add, hb i]
        have h2 : par4 2 = 0 := by decide
        have h1 : par4 (if symA T.a w i then 2 * z2ToZ4 c₀ else 0) = 0 := by
          cases symA T.a w i <;> simp [h2]
        have h3 : par4 (if symA T.a w i && ℓ i then (2 : ZMod 4) else 0) = 0 := by
          cases symA T.a w i && ℓ i <;> simp [h2]
        have h4 : par4 (if ℓ i then b w * (1 + 2 * z2ToZ4 c₀) else 0) =
            if ℓ i then boolToZ2 (T.bPar w) else 0 := by
          cases ℓ i
          · simp
          · simp only [↓reduceIte, map_mul, map_add, map_one, h2, zero_mul, add_zero, mul_one, hb w]
        rw [h1, h3, h4, add_zero, add_zero]
        cases T.bPar i <;> cases T.bPar w <;> cases ℓ i <;> decide
    · intro x
      rw [embedOp_hadamard_mulVec]
      let x0 := Function.update x w false
      let x1 := Function.update x w true
      have hx01_disj : ¬ (toZMod2 x0 - x₀ ∈ T.V ∧ toZMod2 x1 - x₀ ∈ T.V) := by
        rintro ⟨h0, h1⟩
        have hdiff : toZMod2 x1 - toZMod2 x0 = ew := by
          ext i
          by_cases hi : i = w
          · subst hi; simp [x0, x1, toZMod2, boolToZ2, ew]
          · simp [x0, x1, toZMod2, ew, hi]
        have hew : ew ∈ T.V := by
          rw [← hdiff, show toZMod2 x1 - toZMod2 x0 = (toZMod2 x1 - x₀) - (toZMod2 x0 - x₀) by abel]
          exact T.V.sub_mem h1 h0
        exact hw hew
      have hV_iff : toZMod2 x - x₀ ∈ T.V ⊔ Submodule.span (ZMod 2) {ew} ↔
          toZMod2 x0 - x₀ ∈ T.V ∨ toZMod2 x1 - x₀ ∈ T.V := by
        have h0_span : toZMod2 x - toZMod2 x0 ∈ Submodule.span (ZMod 2) {ew} := by
          have heq : toZMod2 x - toZMod2 x0 = (if x w then (1 : ZMod 2) else 0) • ew := by
            ext i
            by_cases hi : i = w
            · subst hi; by_cases hx : x i <;> simp [x0, toZMod2, boolToZ2, ew, hx]
            · simp [x0, toZMod2, ew, hi]
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ew))
        have h1_span : toZMod2 x1 - toZMod2 x0 = ew := by
          ext i
          by_cases hi : i = w
          · subst hi; simp [x0, x1, toZMod2, boolToZ2, ew]
          · simp [x0, x1, toZMod2, ew, hi]
        constructor
        · intro hmem
          rw [Submodule.mem_sup] at hmem
          rcases hmem with ⟨v, hv, s, hs, hvs⟩
          rw [Submodule.mem_span_singleton] at hs
          rcases hs with ⟨r, rfl⟩
          have hx_eq : toZMod2 x0 - x₀ = v + ((r - (if x w then 1 else 0)) • ew) := by
            have hdiff : toZMod2 x - toZMod2 x0 = (if x w then (1 : ZMod 2) else 0) • ew := by
              ext i
              by_cases hi : i = w
              · subst hi; by_cases hx : x i <;> simp [x0, toZMod2, boolToZ2, ew, hx]
              · simp [x0, toZMod2, ew, hi]
            calc toZMod2 x0 - x₀ = (toZMod2 x - x₀) - (toZMod2 x - toZMod2 x0) := by abel
              _ = (v + r • ew) - (if x w then (1 : ZMod 2) else 0) • ew := by rw [← hvs, hdiff]
              _ = v + (r - (if x w then (1 : ZMod 2) else 0)) • ew := by rw [sub_smul]; abel
          rcases zmod2_cases (r - (if x w then 1 else 0)) with hr | hr
          · left; rw [hx_eq, hr, zero_smul, add_zero]; exact hv
          · right; rw [show toZMod2 x1 - x₀ = (toZMod2 x0 - x₀) + ew by rw [← h1_span]; abel,
              hx_eq, hr, one_smul]
            have hew2 : ew + ew = 0 := by
              ext i; simp only [ew, Pi.add_apply, Pi.single_apply]
              split_ifs <;> simp
            rw [add_assoc, hew2, add_zero]; exact hv
        · rintro (h0 | h1)
          · rw [show toZMod2 x - x₀ = (toZMod2 x0 - x₀) + (toZMod2 x - toZMod2 x0) by abel]
            exact Submodule.add_mem _ (Submodule.mem_sup_left h0) (Submodule.mem_sup_right h0_span)
          · rw [show toZMod2 x - x₀ = (toZMod2 x1 - x₀) + ((toZMod2 x - toZMod2 x0) - ew) by rw [← h1_span]; abel]
            exact Submodule.add_mem _ (Submodule.mem_sup_left h1)
              (Submodule.mem_sup_right (Submodule.sub_mem _ h0_span (Submodule.subset_span (Set.mem_singleton ew))))
      rw [hu x0, hu x1]
      by_cases hmem : toZMod2 x - x₀ ∈ T.V ⊔ Submodule.span (ZMod 2) {ew}
      · rw [if_pos hmem]
        have hor := hV_iff.mp hmem
        let y_z2 : ZMod 2 := c₀ + ∑ i : Fin N, if gℓ i then toZMod2 x i else 0
        let y_bit : Bool := decide (y_z2 = 1)
        let y := Function.update x w y_bit
        have hy_V : toZMod2 y - x₀ ∈ T.V := by
          have hℓ_sum : (∑ i : Fin N, if ℓ i then (toZMod2 y - x₀) i else 0) = 0 := by
            have hsplit_w : (∑ i : Fin N, if ℓ i then (toZMod2 y - x₀) i else 0) =
                (toZMod2 y w - x₀ w) + ∑ i : Fin N, if gℓ i then (toZMod2 x i - x₀ i) else 0 := by
              have hsep : ∀ i : Fin N,
                  (if ℓ i then (toZMod2 y - x₀) i else 0) =
                  (if i = w then toZMod2 y w - x₀ w else 0) +
                  (if gℓ i then toZMod2 x i - x₀ i else 0) := by
                intro i
                by_cases hiw : i = w
                · subst hiw; simp [hℓw, gℓ]
                · simp [gℓ, hiw, y, toZMod2]
              simp_rw [hsep, Finset.sum_add_distrib]
              congr 1
              exact sum_ite_eq_single w _
            rw [hsplit_w]
            have hx₀_sum : (∑ i : Fin N, if gℓ i then x₀ i else 0) = c₀ - x₀ w := by
              have hsep : ∀ i : Fin N,
                  (if ℓ i then x₀ i else 0) = (if i = w then x₀ w else 0) + (if gℓ i then x₀ i else 0) := by
                intro i; by_cases hiw : i = w
                · subst hiw; simp [hℓw, gℓ]
                · simp [gℓ, hiw]
              have hsum : (∑ i : Fin N, if ℓ i then x₀ i else 0) =
                  ∑ i : Fin N, ((if i = w then x₀ w else 0) + (if gℓ i then x₀ i else 0)) :=
                Finset.sum_congr rfl (fun i _ => hsep i)
              rw [Finset.sum_add_distrib] at hsum
              have hw_term : (∑ i : Fin N, if i = w then x₀ w else 0) = x₀ w :=
                sum_ite_eq_single w (fun _ => x₀ w)
              rw [hw_term] at hsum
              change c₀ = x₀ w + ∑ i : Fin N, if gℓ i then x₀ i else 0 at hsum
              exact eq_sub_of_add_eq' hsum.symm
            have hsub_sum : (∑ i : Fin N, if gℓ i then toZMod2 x i - x₀ i else 0) =
                (∑ i : Fin N, if gℓ i then toZMod2 x i else 0) - (∑ i : Fin N, if gℓ i then x₀ i else 0) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> simp
            rw [hsub_sum, hx₀_sum]
            have hyw : toZMod2 y w = y_z2 := by
              simp only [y, toZMod2, Function.update_self, y_bit, boolToZ2]
              rcases zmod2_cases y_z2 with hy | hy <;> simp [hy]
            rw [hyw]
            dsimp [y_z2]
            have h2 : (2 : ZMod 2) = 0 := by decide
            ring_nf
            simp [h2]
          have hchoose : ∀ b' : Bool, toZMod2 (Function.update x w b') - x₀ ∈ T.V →
              (∑ i : Fin N, if ℓ i then (toZMod2 (Function.update x w b') - x₀) i else 0) = 0 :=
            fun _ hb' => hℓV _ hb'
          rcases hor with h0 | h1
          · have heq_b : false = y_bit := by
              by_contra hne
              have hy1 : y_bit = true := Bool.eq_true_of_not_eq_false (Ne.symm hne)
              have h0_sum := hchoose false h0
              have hdiff_sum : (∑ i : Fin N, if ℓ i then (toZMod2 y - x₀) i else 0) -
                  (∑ i : Fin N, if ℓ i then (toZMod2 x0 - x₀) i else 0) =
                  boolToZ2 y_bit - boolToZ2 false := by
                rw [← Finset.sum_sub_distrib, Finset.sum_eq_single w]
                · simp [hℓw, x0, y, toZMod2]
                · intro i _ hi; simp [x0, y, toZMod2, Function.update_of_ne hi]
                · intro hw'; exact absurd (Finset.mem_univ w) hw'
              rw [hℓ_sum, h0_sum, sub_zero, hy1] at hdiff_sum
              exact absurd hdiff_sum (by decide)
            dsimp [y]; rw [← heq_b]; exact h0
          · have heq_b : true = y_bit := by
              by_contra hne
              have hy0 : y_bit = false := Bool.eq_false_of_not_eq_true (Ne.symm hne)
              have h1_sum := hchoose true h1
              have hdiff_sum : (∑ i : Fin N, if ℓ i then (toZMod2 x1 - x₀) i else 0) -
                  (∑ i : Fin N, if ℓ i then (toZMod2 y - x₀) i else 0) =
                  boolToZ2 true - boolToZ2 y_bit := by
                rw [← Finset.sum_sub_distrib, Finset.sum_eq_single w]
                · simp [hℓw, x1, y, toZMod2]
                · intro i _ hi; simp [x1, y, toZMod2, Function.update_of_ne hi]
                · intro hw'; exact absurd (Finset.mem_univ w) hw'
              rw [hℓ_sum, h1_sum, sub_zero, hy0] at hdiff_sum
              exact absurd hdiff_sum (by decide)
            dsimp [y]; rw [← heq_b]; exact h1
        have hval_sum : (if toZMod2 x0 - x₀ ∈ T.V then T.c * ipow (quadPhase T.a b d x0) else 0) +
            (if x w then -1 else 1) * (if toZMod2 x1 - x₀ ∈ T.V then T.c * ipow (quadPhase T.a b d x1) else 0) =
            T.c * (ipow (2 * z4 (x w) * z4 y_bit) * ipow (quadPhase T.a b d y)) := by
          cases hyb : y_bit
          · have hy_x0 : y = x0 := by simp [y, x0, hyb]
            have h0 : toZMod2 x0 - x₀ ∈ T.V := by rwa [← hy_x0]
            have h1 : toZMod2 x1 - x₀ ∉ T.V := fun h1 => hx01_disj ⟨h0, h1⟩
            rw [if_pos h0, if_neg h1, ← hy_x0]
            simp [z4, ipow_zero]
          · have hy_x1 : y = x1 := by simp [y, x1, hyb]
            have h1 : toZMod2 x1 - x₀ ∈ T.V := by rwa [← hy_x1]
            have h0 : toZMod2 x0 - x₀ ∉ T.V := fun h0 => hx01_disj ⟨h0, h1⟩
            rw [if_neg h0, if_pos h1, ← hy_x1, zero_add]
            have hsign : (if x w then (-1 : ℂ) else 1) = ipow (2 * z4 (x w) * z4 true) := by
              cases x w <;> simp [z4, ipow_zero, ipow_two]
            rw [hsign]; ring
        have hphase_eq : 2 * z4 (x w) * z4 y_bit + quadPhase T.a b d y = quadPhase a' b' d' x := by
          have hy_upd := quadPhase_update_eq T.a b d x w y_bit
          have hx0_false := quadPhase_update_false T.a b d x w
          have hzy : z4 y_bit = z2ToZ4 y_z2 := by
            dsimp [y_bit]
            rcases zmod2_cases y_z2 with hy | hy <;> simp [hy, z4, z2ToZ4]
          have hcomb : 2 * z4 (x w) * z4 y_bit + quadPhase T.a b d y =
              quadPhase T.a b d x0 +
                (2 * z4 (x w) + 2 * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + b w) *
                  z2ToZ4 y_z2 := by
            dsimp only [y, x0]
            rw [hy_upd, ← hzy]
            ring
          rw [hcomb, hx0_false]
          have hterm1 : (2 : ZMod 4) * z4 (x w) * z2ToZ4 y_z2 =
              quadPhase (fun i j => decide (i < j) && (if i = w then ℓ j else if j = w then ℓ i else false))
                (fun i => if i = w then 2 * z2ToZ4 c₀ else 0) 0 x := by
            have h2y : (2 : ZMod 4) * z2ToZ4 y_z2 =
                2 * z2ToZ4 c₀ + 2 * ∑ j : Fin N, if gℓ j then z4 (x j) else 0 := by
              dsimp [y_z2]
              rw [z2ToZ4_sum Finset.univ c₀ (fun i => if gℓ i then toZMod2 x i else 0), two_mul_sq_z4]
              have hsum_eq : (∑ i : Fin N, z2ToZ4 (if gℓ i then toZMod2 x i else 0)) =
                  ∑ i : Fin N, if gℓ i then z4 (x i) else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                cases gℓ i
                · simp [z2ToZ4]
                · simp [toZMod2, z2ToZ4_boolToZ2]
              rw [hsum_eq, mul_add]
            have hstep1 : z4 (x w) * (2 * z2ToZ4 c₀ + 2 * ∑ j : Fin N, if gℓ j then z4 (x j) else 0) =
                2 * z2ToZ4 c₀ * z4 (x w) +
                2 * ∑ j : Fin N, if gℓ j then z4 (x w) * z4 (x j) else 0 := by
              rw [mul_add]
              congr 1
              · ring
              · rw [mul_left_comm, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs <;> ring
            calc (2 : ZMod 4) * z4 (x w) * z2ToZ4 y_z2
                = z4 (x w) * ((2 : ZMod 4) * z2ToZ4 y_z2) := by ring
              _ = z4 (x w) * (2 * z2ToZ4 c₀ + 2 * ∑ j : Fin N, if gℓ j then z4 (x j) else 0) := by
                  rw [h2y]
              _ = 2 * z2ToZ4 c₀ * z4 (x w) +
                  2 * ∑ j : Fin N, if gℓ j then z4 (x w) * z4 (x j) else 0 := hstep1
              _ = quadPhase (fun i j => decide (i < j) && (if i = w then ℓ j else if j = w then ℓ i else false))
                    (fun i => if i = w then 2 * z2ToZ4 c₀ else 0) 0 x := by
                  unfold quadPhase
                  have hl : (∑ i : Fin N, (if i = w then 2 * z2ToZ4 c₀ else 0) * z4 (x i)) =
                      2 * z2ToZ4 c₀ * z4 (x w) := by
                    rw [Finset.sum_eq_single w]
                    · simp
                    · intro i _ hi; simp [hi]
                    · intro hw'; exact absurd (Finset.mem_univ w) hw'
                  have hq : (∑ i : Fin N, ∑ j : Fin N,
                        if i < j ∧ (decide (i < j) && (if i = w then ℓ j else if j = w then ℓ i else false)) = true
                        then z4 (x i) * z4 (x j) else 0) =
                      ∑ j : Fin N, if gℓ j then z4 (x w) * z4 (x j) else 0 := by
                    have hsplit_j : ∀ j : Fin N,
                        (if gℓ j then z4 (x w) * z4 (x j) else 0) =
                        (if w < j ∧ ℓ j then z4 (x w) * z4 (x j) else 0) +
                        (if j < w ∧ ℓ j then z4 (x j) * z4 (x w) else 0) := by
                      intro j
                      rcases lt_trichotomy w j with h | rfl | h
                      · simp [gℓ, h, ne_of_gt h, not_lt.mpr (le_of_lt h)]
                      · simp [gℓ]
                      · simp [gℓ, h, ne_of_lt h, not_lt.mpr (le_of_lt h), mul_comm]
                    simp_rw [hsplit_j, Finset.sum_add_distrib]
                    have hsep : ∀ i j : Fin N,
                        (if i < j ∧ (decide (i < j) && (if i = w then ℓ j else if j = w then ℓ i else false)) = true
                          then z4 (x i) * z4 (x j) else 0) =
                        (if i = w then (if w < j ∧ ℓ j then z4 (x w) * z4 (x j) else 0) else 0) +
                        (if j = w then (if i < w ∧ ℓ i then z4 (x i) * z4 (x w) else 0) else 0) := by
                      intro i j
                      by_cases hiw : i = w <;> by_cases hjw : j = w
                      · subst hiw hjw; simp
                      · subst hiw; simp [hjw]
                      · subst hjw; simp [hiw]
                      · simp [hiw, hjw]
                    simp_rw [hsep, Finset.sum_add_distrib]
                    congr 1
                    · rw [Finset.sum_eq_single w]
                      · simp
                      · intro i _ hi; simp [hi]
                      · intro hw'; exact absurd (Finset.mem_univ w) hw'
                    · rw [Finset.sum_comm, Finset.sum_eq_single w]
                      · simp
                      · intro j _ hj; simp [hj]
                      · intro hw'; exact absurd (Finset.mem_univ w) hw'
                  rw [hl, hq]; ring
          have hterm2 : (2 : ZMod 4) * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) * z2ToZ4 y_z2 =
              quadPhase (fun i j => decide (i < j) &&
                  (if i ≠ w ∧ j ≠ w then xor (symA T.a w i && ℓ j) (symA T.a w j && ℓ i) else false))
                (fun i => (if symA T.a w i then 2 * z2ToZ4 c₀ else 0) +
                  (if symA T.a w i && ℓ i then 2 else 0)) 0 x := by
            have h2y : (2 : ZMod 4) * z2ToZ4 y_z2 =
                2 * z2ToZ4 c₀ + 2 * ∑ m : Fin N, if gℓ m then z4 (x m) else 0 := by
              dsimp [y_z2]
              rw [z2ToZ4_sum Finset.univ c₀ (fun i => if gℓ i then toZMod2 x i else 0), two_mul_sq_z4]
              have hsum_eq : (∑ i : Fin N, z2ToZ4 (if gℓ i then toZMod2 x i else 0)) =
                  ∑ i : Fin N, if gℓ i then z4 (x i) else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                cases gℓ i
                · simp [z2ToZ4]
                · simp [toZMod2, z2ToZ4_boolToZ2]
              rw [hsum_eq, mul_add]
            calc (2 : ZMod 4) * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) * z2ToZ4 y_z2
                = (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) * ((2 : ZMod 4) * z2ToZ4 y_z2) := by ring
              _ = (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) *
                    (2 * z2ToZ4 c₀ + 2 * ∑ m : Fin N, if gℓ m then z4 (x m) else 0) := by rw [h2y]
              _ = (∑ i : Fin N, (if symA T.a w i then 2 * z2ToZ4 c₀ else 0) * z4 (x i)) +
                  (2 : ZMod 4) * ∑ i : Fin N, ∑ m : Fin N,
                    if symA T.a w i ∧ gℓ m then z4 (x i) * z4 (x m) else 0 := by
                  rw [mul_add, Finset.sum_mul, Finset.mul_sum]
                  congr 1
                  · refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> ring
                  · rw [Finset.sum_mul]
                    simp_rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
                    by_cases h1 : symA T.a w i = true <;> by_cases h2 : gℓ m = true <;>
                      simp [h1, h2] <;> ring
              _ = quadPhase (fun i j => decide (i < j) &&
                      (if i ≠ w ∧ j ≠ w then xor (symA T.a w i && ℓ j) (symA T.a w j && ℓ i) else false))
                    (fun i => (if symA T.a w i then 2 * z2ToZ4 c₀ else 0) +
                      (if symA T.a w i && ℓ i then 2 else 0)) 0 x := by
                  have hsplit_im : ∀ i m : Fin N,
                      (if symA T.a w i ∧ gℓ m then z4 (x i) * z4 (x m) else 0) =
                      (if i = m ∧ symA T.a w i ∧ ℓ i then z4 (x i) else 0) +
                      (if i < m ∧ symA T.a w i ∧ gℓ m then z4 (x i) * z4 (x m) else 0) +
                      (if m < i ∧ symA T.a w i ∧ gℓ m then z4 (x i) * z4 (x m) else 0) := by
                    intro i m
                    rcases lt_trichotomy i m with h | rfl | h
                    · simp [h, ne_of_lt h, not_lt.mpr (le_of_lt h)]
                    · by_cases hiw : i = w
                      · subst hiw; simp [symA, gℓ]
                      · simp only [hiw, ne_eq, not_false_eq_true, decide_true, Bool.true_and, gℓ,
                          z4_mul_self, lt_self_iff_false, false_and, ↓reduceIte, add_zero, zero_add,
                          true_and]
                    · simp [h, ne_of_gt h, not_lt.mpr (le_of_lt h)]
                  simp_rw [hsplit_im, Finset.sum_add_distrib]
                  have hdiag : (2 : ZMod 4) * ∑ i : Fin N, ∑ m : Fin N,
                      (if i = m ∧ symA T.a w i ∧ ℓ i then z4 (x i) else 0) =
                      ∑ i : Fin N, (if symA T.a w i && ℓ i then (2 : ZMod 4) else 0) * z4 (x i) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.sum_eq_single i]
                    · cases symA T.a w i <;> cases ℓ i <;> simp <;> ring
                    · intro m _ hm; simp [hm.symm]
                    · intro hi; exact absurd (Finset.mem_univ i) hi
                  have hoff : (2 : ZMod 4) * ((∑ i : Fin N, ∑ m : Fin N,
                        if i < m ∧ symA T.a w i ∧ gℓ m then z4 (x i) * z4 (x m) else 0) +
                      (∑ i : Fin N, ∑ m : Fin N,
                        if m < i ∧ symA T.a w i ∧ gℓ m then z4 (x i) * z4 (x m) else 0)) =
                      (2 : ZMod 4) * ∑ i : Fin N, ∑ j : Fin N,
                        if i < j ∧ (decide (i < j) &&
                          (if i ≠ w ∧ j ≠ w then xor (symA T.a w i && ℓ j) (symA T.a w j && ℓ i) else false)) = true
                        then z4 (x i) * z4 (x j) else 0 := by
                    conv_lhs =>
                      arg 2; arg 2; rw [Finset.sum_comm]
                    rw [mul_add]
                    have hsum_add : (2 : ZMod 4) * (∑ i : Fin N, ∑ m : Fin N,
                          if i < m ∧ symA T.a w i ∧ gℓ m then z4 (x i) * z4 (x m) else 0) +
                        (2 : ZMod 4) * (∑ m : Fin N, ∑ i : Fin N,
                          if m < i ∧ symA T.a w i ∧ gℓ m then z4 (x i) * z4 (x m) else 0) =
                        (2 : ZMod 4) * ∑ i : Fin N, ∑ j : Fin N,
                          ((if i < j ∧ symA T.a w i ∧ gℓ j then z4 (x i) * z4 (x j) else 0) +
                            (if i < j ∧ symA T.a w j ∧ gℓ i then z4 (x j) * z4 (x i) else 0)) := by
                      rw [← mul_add, ← Finset.sum_add_distrib]
                      congr 1
                      refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
                    rw [hsum_add, Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    by_cases hij : i < j
                    · by_cases hiw : i = w
                      · subst hiw; simp [symA, gℓ, hij]
                      · by_cases hjw : j = w
                        · subst hjw; simp [symA, gℓ, hij]
                        · simp only [hij, true_and, decide_true, Bool.true_and, hiw, hjw, ne_eq,
                            not_false_eq_true, and_self, ↓reduceIte, gℓ]
                          rw [mul_comm (z4 (x j)) (z4 (x i))]
                          simp only [← Bool.and_eq_true]
                          exact two_mul_if_add_if (symA T.a w i && ℓ j) (symA T.a w j && ℓ i) (z4 (x i) * z4 (x j))
                    · simp [hij]
                  unfold quadPhase
                  have hsum_lin : (∑ i : Fin N, ((if symA T.a w i then 2 * z2ToZ4 c₀ else 0) +
                      (if symA T.a w i && ℓ i then 2 else 0)) * z4 (x i)) =
                      (∑ i : Fin N, (if symA T.a w i then 2 * z2ToZ4 c₀ else 0) * z4 (x i)) +
                      (∑ i : Fin N, (if symA T.a w i && ℓ i then 2 else 0) * z4 (x i)) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun i _ => by ring
                  rw [hsum_lin, add_zero]
                  have hassoc : ∀ a b c : ZMod 4, (2 : ZMod 4) * ((a + b) + c) = 2 * a + 2 * (b + c) :=
                    fun a b c => by ring
                  rw [hassoc, hdiag, hoff]
                  ring
          have hterm3 : b w * z2ToZ4 y_z2 =
              quadPhase (fun i j => decide (par4 (b w) = 1) && gℓ i && gℓ j)
                (fun i => if gℓ i then b w * (1 + 2 * z2ToZ4 c₀) else 0) (b w * z2ToZ4 c₀) x :=
            mul_z2ToZ4_affine (b w) c₀ gℓ x
          have hsum_parts : quadPhase (fun i j => if i = w ∨ j = w then false else T.a i j)
                (Function.update b w 0) d x +
              ((2 : ZMod 4) * z4 (x w) * z2ToZ4 y_z2 +
                (2 : ZMod 4) * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) * z2ToZ4 y_z2 +
                b w * z2ToZ4 y_z2) =
              quadPhase a' b' d' x := by
            rw [hterm1, hterm2, hterm3, quadPhase_add_coeffs, quadPhase_add_coeffs, quadPhase_add_coeffs]
            rw [quadPhase_congr_a (a₂ := a') _ _ _ fun i j hij => by
              have hparbw : decide (par4 (b w) = 1) = T.bPar w := by
                rw [hb w]; cases T.bPar w <;> simp [boolToZ2] <;> decide
              by_cases hiw : i = w
              · have hjw : j ≠ w := ne_of_gt (hiw ▸ hij)
                simp [a', gℓ, hij, hiw, hjw]
              · by_cases hjw : j = w
                · simp [a', gℓ, hij, hiw, hjw]
                · simp [a', gℓ, hij, hiw, hjw, hparbw, Bool.and_assoc, Bool.xor_assoc]]
            congr 1
            · funext i
              by_cases hiw : i = w
              · subst hiw; simp [b', gℓ, symA]
              · simp [b', gℓ, hiw, Function.update_of_ne hiw]; ring
            · dsimp [d']; ring
          rw [← hsum_parts]; ring
        rw [hval_sum, ← ipow_add, hphase_eq]
        ring
      · rw [if_neg hmem]
        have hnot0 : toZMod2 x0 - x₀ ∉ T.V := fun h => hmem (hV_iff.mpr (Or.inl h))
        have hnot1 : toZMod2 x1 - x₀ ∉ T.V := fun h => hmem (hV_iff.mpr (Or.inr h))
        rw [if_neg hnot0, if_neg hnot1]
        simp

lemma matchesTemplate_H {N : ℕ} (T : QuadTemplate N) (w : Fin N) {u : Qubits N → ℂ}
    (hu : MatchesTemplate T u) :
    MatchesTemplate (stepH T w) (embedOp (Gate.ofMatrix1 hadamard).mat (emb1 w) *ᵥ u) := by
  classical
  rcases hu with rfl | ⟨x₀, b, d, hb, hu⟩
  · rw [Matrix.mulVec_zero]; exact matchesTemplate_zero _
  · let ew : Fin N → ZMod 2 := Pi.single w 1
    by_cases hw : ew ∈ T.V
    · -- Case 2: ew ∈ T.V
      by_cases hbw : T.bPar w = false
      · -- Case 2a: bPar w = false
        have hbweven : par4 (b w) = 0 := by rw [hb w, hbw]; rfl
        let β : Bool := decide (b w = 2)
        have hbw_eq : b w = 2 * z4 β := by
          rcases zmod4_cases (b w) with h | h | h | h <;>
            simp_all [z4, β] <;> decide
        let target : ZMod 2 := boolToZ2 β
        let x₀' : Fin N → ZMod 2 := if hadPhi T.a w x₀ = target then x₀ else x₀ + ew
        have hx₀'_sub : x₀' - x₀ ∈ T.V := by
          dsimp [x₀']
          split_ifs
          · simp
          · simpa using hw
        have hx₀'_phi : hadPhi T.a w x₀' = target := by
          dsimp [x₀']
          split_ifs with h
          · exact h
          · rw [map_add, hadPhi_ew]
            rcases zmod2_cases (hadPhi T.a w x₀) with h1 | h1 <;>
              rcases zmod2_cases target with h2 | h2 <;> simp_all
        let a' : Fin N → Fin N → Bool := fun i j => if i = w ∨ j = w then false else T.a i j
        let b' : Fin N → ZMod 4 := Function.update b w 0
        have hstep : stepH T w =
            { V := T.V ⊓ LinearMap.ker (hadPhi T.a w)
              a := a'
              bPar := Function.update T.bPar w false
              c := T.c * (Real.sqrt 2 : ℂ)
              hc := mul_ne_zero T.hc (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))) } := by
          dsimp [stepH]
          split_ifs <;> first | rfl | contradiction
        rw [hstep]
        right
        refine ⟨x₀', b', d, ?_, ?_⟩
        · intro i
          by_cases hi : i = w
          · subst hi; simp [b', boolToZ2]
          · simp [b', Function.update_of_ne hi, hb i]
        · intro x
          rw [embedOp_hadamard_mulVec]
          let x0 := Function.update x w false
          let x1 := Function.update x w true
          have hx0_V : toZMod2 x0 - x₀ ∈ T.V ↔ toZMod2 x - x₀' ∈ T.V := by
            have h1 : toZMod2 x0 - toZMod2 x ∈ Submodule.span (ZMod 2) {ew} := by
              have heq : toZMod2 x0 - toZMod2 x = (if x w then (1 : ZMod 2) else 0) • ew := by
                ext i
                by_cases hi : i = w
                · subst hi; by_cases hx : x i <;> simp [x0, toZMod2, boolToZ2, ew, hx]
                · simp [x0, toZMod2, ew, hi]
              rw [heq]
              exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ew))
            have hspan_le : Submodule.span (ZMod 2) {ew} ≤ T.V :=
              Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)
            have h2 : toZMod2 x0 - toZMod2 x ∈ T.V := hspan_le h1
            have h4 : toZMod2 x0 - x₀ = (toZMod2 x - x₀') + ((toZMod2 x0 - toZMod2 x) + (x₀' - x₀)) := by abel
            have h5 : toZMod2 x - x₀' = (toZMod2 x0 - x₀) - ((toZMod2 x0 - toZMod2 x) + (x₀' - x₀)) := by abel
            exact ⟨fun h => h5 ▸ T.V.sub_mem h (T.V.add_mem h2 hx₀'_sub),
                   fun h => h4 ▸ T.V.add_mem h (T.V.add_mem h2 hx₀'_sub)⟩
          have hx1_V : toZMod2 x1 - x₀ ∈ T.V ↔ toZMod2 x - x₀' ∈ T.V := by
            have h1 : toZMod2 x1 - toZMod2 x0 = ew := by
              ext i
              by_cases hi : i = w
              · subst hi; simp [x0, x1, toZMod2, boolToZ2, ew]
              · simp [x0, x1, toZMod2, ew, hi]
            have h2 : toZMod2 x1 - x₀ = (toZMod2 x0 - x₀) + ew := by rw [← h1]; abel
            have h3 : toZMod2 x0 - x₀ = (toZMod2 x1 - x₀) - ew := by rw [← h1]; abel
            rw [← hx0_V]
            exact ⟨fun h => h3 ▸ T.V.sub_mem h hw, fun h => h2 ▸ T.V.add_mem h hw⟩
          rw [hu x0, hu x1, hx0_V, hx1_V]
          dsimp only
          simp only [Submodule.mem_inf, LinearMap.mem_ker]
          by_cases hmem : toZMod2 x - x₀' ∈ T.V
          · rw [if_pos hmem, if_pos hmem]
            have hq1 : quadPhase T.a b d x1 =
                quadPhase T.a b d x0 + (2 : ZMod 4) * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + b w := by
              have := quadPhase_update_eq T.a b d x w true
              rw [show z4 true = 1 from rfl, mul_one] at this
              exact this.trans (by ring)
            have hx0_false : quadPhase T.a b d x0 = quadPhase a' b' d x :=
              quadPhase_update_false T.a b d x w
            have hrel : (if x w then (-1 : ℂ) else 1) * ipow (quadPhase T.a b d x1) =
                ipow (quadPhase a' b' d x) *
                  (if hadPhi T.a w (toZMod2 x - x₀') = 0 then (1 : ℂ) else -1) := by
              have hsign : (if x w then (-1 : ℂ) else 1) = ipow (2 * z4 (x w)) :=
                (ipow_two_mul_z4 (x w)).symm
              rw [hsign, hq1, hx0_false, hbw_eq]
              have hexp_eq : 2 * z4 (x w) + (quadPhase a' b' d x +
                  2 * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + 2 * z4 β) =
                  quadPhase a' b' d x + 2 * z4 (decide (hadPhi T.a w (toZMod2 x - x₀') ≠ 0)) := by
                have hparity : (2 : ZMod 4) * (z4 (x w) + (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + z4 β) =
                    2 * z4 (decide (hadPhi T.a w (toZMod2 x - x₀') ≠ 0)) := by
                  have hpar_eq : par4 (z4 (x w) + (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + z4 β) =
                      hadPhi T.a w (toZMod2 x - x₀') := by
                    rw [map_sub, hx₀'_phi, map_add, map_add, map_sum, par4_z4, par4_z4]
                    simp only [hadPhi, LinearMap.coe_mk, AddHom.coe_mk, toZMod2, target]
                    have hsum_par : (∑ j : Fin N, par4 (if symA T.a w j = true then z4 (x j) else 0)) =
                        ∑ j : Fin N, if hadAlpha T.a w j = true then boolToZ2 (x j) else 0 := by
                      refine Finset.sum_congr rfl fun j _ => ?_
                      by_cases hjw : j = w
                      · subst hjw; simp [symA, hadAlpha]
                      · simp only [hadAlpha, hjw, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
                        cases symA T.a w j <;> simp [par4_z4]
                    rw [hsum_par]
                    have hz2_sub : ∀ a b : ZMod 2, a - b = a + b := fun a b => by
                      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
                    rw [hz2_sub]
                  rw [two_mul_eq_two_mul_z2ToZ4_par4, hpar_eq]
                  rcases zmod2_cases (hadPhi T.a w (toZMod2 x - x₀')) with hval | hval <;>
                    simp [hval, z2ToZ4, z4]
                calc 2 * z4 (x w) + (quadPhase a' b' d x +
                      2 * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + 2 * z4 β)
                    = quadPhase a' b' d x + 2 * (z4 (x w) + (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + z4 β) := by ring
                  _ = _ := by rw [hparity]
              rw [← ipow_add, hexp_eq, ipow_add, ipow_two_mul_z4]
              by_cases hker : hadPhi T.a w (toZMod2 x - x₀') = 0 <;> simp [hker]
            have hcalc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                (T.c * ipow (quadPhase T.a b d x0) + (if x w then -1 else 1) * (T.c * ipow (quadPhase T.a b d x1))) =
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * T.c * (ipow (quadPhase a' b' d x) +
                  (if x w then -1 else 1) * ipow (quadPhase T.a b d x1)) := by
              rw [hx0_false]; ring
            rw [hcalc, hrel]
            by_cases hker : hadPhi T.a w (toZMod2 x - x₀') = 0
            · rw [if_pos hker, if_pos ⟨hmem, hker⟩]
              calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * T.c * (ipow (quadPhase a' b' d x) + ipow (quadPhase a' b' d x) * 1)
                  = T.c * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2) * ipow (quadPhase a' b' d x) := by ring
                _ = T.c * (Real.sqrt 2 : ℂ) * ipow (quadPhase a' b' d x) := by rw [inv_sqrt2_mul_two]
            · rw [if_neg hker, if_neg (fun h => hker h.2)]
              ring
          · simp [hmem]
      · -- Case 2b: bPar w = true
        have hbwodd : par4 (b w) = 1 := by
          rw [hb w]
          have : T.bPar w = true := Bool.eq_true_of_not_eq_false hbw
          rw [this]; rfl
        let β : Bool := decide (b w = 3)
        have hbw_eq : b w = 1 + 2 * z4 β := by
          rcases zmod4_cases (b w) with h | h | h | h <;>
            simp_all [z4, β] <;> decide
        let a' : Fin N → Fin N → Bool := fun i j =>
          xor (if i = w ∨ j = w then false else T.a i j)
              (decide (i < j) && (decide (i = w) || hadAlpha T.a w i) &&
                (decide (j = w) || hadAlpha T.a w j))
        let g : Fin N → Bool := fun i => decide (i = w) || hadAlpha T.a w i
        let b' : Fin N → ZMod 4 := fun i =>
          Function.update b w 0 i + (if g i then 3 * (1 + 2 * z2ToZ4 (boolToZ2 β)) else 0)
        let d' : ZMod 4 := d + 3 * z2ToZ4 (boolToZ2 β)
        have hstep : stepH T w =
            { V := T.V
              a := a'
              bPar := fun i => if i = w then true else xor (T.bPar i) (hadAlpha T.a w i)
              c := T.c * omega
              hc := mul_ne_zero T.hc omega_ne_zero } := by
          dsimp [stepH]
          split_ifs <;> first | rfl | contradiction
        rw [hstep]
        right
        refine ⟨x₀, b', d', ?_, ?_⟩
        · intro i
          dsimp [b', g]
          have h3 : par4 (3 * (1 + 2 * z2ToZ4 (boolToZ2 β))) = 1 := by
            cases β <;> simp [z2ToZ4, boolToZ2] <;> decide
          by_cases hi : i = w
          · subst hi
            simp only [Function.update_self, zero_add, decide_true, Bool.true_or, if_true, h3]
            rfl
          · simp only [Function.update_of_ne hi, hi, decide_false, Bool.false_or, map_add, hb i]
            cases hadAlpha T.a w i <;> cases T.bPar i <;> simp [h3, boolToZ2]
        · intro x
          rw [embedOp_hadamard_mulVec]
          let x0 := Function.update x w false
          let x1 := Function.update x w true
          have hx0_V : toZMod2 x0 - x₀ ∈ T.V ↔ toZMod2 x - x₀ ∈ T.V := by
            have h1 : toZMod2 x0 - toZMod2 x ∈ Submodule.span (ZMod 2) {ew} := by
              have heq : toZMod2 x0 - toZMod2 x = (if x w then (1 : ZMod 2) else 0) • ew := by
                ext i
                by_cases hi : i = w
                · subst hi; by_cases hx : x i <;> simp [x0, toZMod2, boolToZ2, ew, hx]
                · simp [x0, toZMod2, ew, hi]
              rw [heq]
              exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ew))
            have h2 : toZMod2 x0 - toZMod2 x ∈ T.V :=
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)) h1
            have h4 : toZMod2 x0 - x₀ = (toZMod2 x - x₀) + (toZMod2 x0 - toZMod2 x) := by abel
            have h5 : toZMod2 x - x₀ = (toZMod2 x0 - x₀) - (toZMod2 x0 - toZMod2 x) := by abel
            exact ⟨fun h => h5 ▸ T.V.sub_mem h h2, fun h => h4 ▸ T.V.add_mem h h2⟩
          have hx1_V : toZMod2 x1 - x₀ ∈ T.V ↔ toZMod2 x - x₀ ∈ T.V := by
            have h1 : toZMod2 x1 - toZMod2 x0 = ew := by
              ext i
              by_cases hi : i = w
              · subst hi; simp [x0, x1, toZMod2, boolToZ2, ew]
              · simp [x0, x1, toZMod2, Function.update_of_ne hi, ew, hi]
            have h2 : toZMod2 x1 - x₀ = (toZMod2 x0 - x₀) + ew := by rw [← h1]; abel
            have h3 : toZMod2 x0 - x₀ = (toZMod2 x1 - x₀) - ew := by rw [← h1]; abel
            rw [← hx0_V]
            exact ⟨fun h => h3 ▸ T.V.sub_mem h hw, fun h => h2 ▸ T.V.add_mem h hw⟩
          rw [hu x0, hu x1, hx0_V, hx1_V]
          by_cases hmem : toZMod2 x - x₀ ∈ T.V
          · rw [if_pos hmem, if_pos hmem]
            have hq1 : quadPhase T.a b d x1 =
                quadPhase T.a b d x0 + (2 : ZMod 4) * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + b w := by
              have := quadPhase_update_eq T.a b d x w true
              rw [show z4 true = 1 from rfl, mul_one] at this
              exact this.trans (by ring)
            have hx0_false : quadPhase T.a b d x0 =
                quadPhase (fun i j => if i = w ∨ j = w then false else T.a i j) (Function.update b w 0) d x :=
              quadPhase_update_false T.a b d x w
            let t_z2 : ZMod 2 := boolToZ2 β + ∑ i : Fin N, if g i then toZMod2 x i else 0
            have hdiff_exp : 2 * z4 (x w) + (2 * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + b w) =
                1 + 2 * z2ToZ4 t_z2 := by
              rw [hbw_eq]
              have ht_eq : (2 : ZMod 4) * z2ToZ4 t_z2 =
                  2 * z4 (x w) + 2 * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + 2 * z4 β := by
                have hpar_t : t_z2 = par4 (z4 (x w) + (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + z4 β) := by
                  rw [map_add, map_add, map_sum, par4_z4, par4_z4]
                  dsimp [t_z2, g]
                  have hsum_g : (∑ i : Fin N, if (decide (i = w) || hadAlpha T.a w i) = true then toZMod2 x i else 0) =
                      boolToZ2 (x w) + ∑ j : Fin N, par4 (if symA T.a w j then z4 (x j) else 0) := by
                    have hsep : ∀ i : Fin N,
                        (if (decide (i = w) || hadAlpha T.a w i) = true then toZMod2 x i else 0) =
                        (if i = w then boolToZ2 (x w) else 0) +
                        (if symA T.a w i = true ∧ i ≠ w then boolToZ2 (x i) else 0) := by
                      intro i
                      by_cases hiw : i = w
                      · subst hiw; simp [toZMod2, hadAlpha]
                      · simp [hiw, hadAlpha, toZMod2]
                    simp_rw [hsep, Finset.sum_add_distrib]
                    congr 1
                    · exact sum_ite_eq_single w _
                    · refine Finset.sum_congr rfl fun j _ => ?_
                      by_cases hjw : j = w
                      · subst hjw; simp [symA]
                      · simp only [hjw, ne_eq, not_false_eq_true, and_true]
                        cases symA T.a w j <;> simp [par4_z4]
                  rw [hsum_g]; ring
                rw [hpar_t, ← two_mul_eq_two_mul_z2ToZ4_par4]
                ring
              rw [ht_eq]; ring
            have hphase_x1 : (if x w then (-1 : ℂ) else 1) * ipow (quadPhase T.a b d x1) =
                ipow (quadPhase T.a b d x0) * Complex.I * ipow (2 * z2ToZ4 t_z2) := by
              rw [← ipow_two_mul_z4, hq1, ← ipow_add]
              have heq1 : 2 * z4 (x w) + (quadPhase T.a b d x0 +
                  2 * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + b w) =
                  quadPhase T.a b d x0 + 1 + 2 * z2ToZ4 t_z2 := by
                have hre : 2 * z4 (x w) + (quadPhase T.a b d x0 +
                    2 * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + b w) =
                    quadPhase T.a b d x0 + (2 * z4 (x w) + (2 * (∑ j : Fin N, if symA T.a w j then z4 (x j) else 0) + b w)) := by
                  ring
                rw [hre, hdiff_exp]; ring
              rw [heq1]
              rcases zmod2_cases t_z2 with ht | ht
              · simp [z2ToZ4, ht, ipow_add, ipow_one, ipow_zero]
              · simp only [z2ToZ4, ht, ↓reduceIte, mul_one]
                have h1 : quadPhase T.a b d x0 + 1 + 2 = quadPhase T.a b d x0 + 3 := by ring
                rw [h1, ipow_add, ipow_three, ipow_two]
                ring
            have hfactor_one_add_I : ipow (quadPhase T.a b d x0) +
                ipow (quadPhase T.a b d x0) * Complex.I * ipow (2 * z2ToZ4 t_z2) =
                (1 + Complex.I) * ipow (quadPhase T.a b d x0 + 3 * z2ToZ4 t_z2) := by
              rw [ipow_add]
              rcases zmod2_cases t_z2 with ht | ht
              · simp [z2ToZ4, ht, ipow_zero]; ring
              · simp only [z2ToZ4, ht, ↓reduceIte, mul_one, ipow_two, ipow_three]
                have h1i : (1 + Complex.I) * (-Complex.I) = 1 - Complex.I := by
                  calc (1 + Complex.I) * (-Complex.I) = -Complex.I - Complex.I ^ 2 := by ring
                    _ = 1 - Complex.I := by rw [Complex.I_sq]; ring
                calc ipow (quadPhase T.a b d x0) + ipow (quadPhase T.a b d x0) * Complex.I * (-1)
                    = ipow (quadPhase T.a b d x0) * (1 - Complex.I) := by ring
                  _ = ipow (quadPhase T.a b d x0) * ((1 + Complex.I) * (-Complex.I)) := by rw [h1i]
                  _ = (1 + Complex.I) * (ipow (quadPhase T.a b d x0) * -Complex.I) := by ring
            have hquad_final : quadPhase T.a b d x0 + 3 * z2ToZ4 t_z2 = quadPhase a' b' d' x := by
              rw [hx0_false]
              dsimp [t_z2]
              rw [mul_z2ToZ4_affine 3 (boolToZ2 β) g x, quadPhase_add_coeffs]
              exact quadPhase_congr_a _ _ _ fun i j hij => by
                have hpar3 : par4 (3 : ZMod 4) = 1 := by decide
                simp [a', g, hij, hpar3, Bool.and_assoc]
            dsimp only
            rw [if_pos hmem]
            calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                  (T.c * ipow (quadPhase T.a b d x0) +
                    (if x w then -1 else 1) * (T.c * ipow (quadPhase T.a b d x1)))
                = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * T.c *
                    (ipow (quadPhase T.a b d x0) + (if x w then -1 else 1) * ipow (quadPhase T.a b d x1)) := by ring
              _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * T.c *
                    ((1 + Complex.I) * ipow (quadPhase T.a b d x0 + 3 * z2ToZ4 t_z2)) := by
                    rw [hphase_x1, hfactor_one_add_I]
              _ = T.c * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)) *
                    ipow (quadPhase a' b' d' x) := by rw [hquad_final]; ring
              _ = T.c * omega * ipow (quadPhase a' b' d' x) := by rw [inv_sqrt2_mul_one_add_I]
          · dsimp only
            rw [if_neg hmem, if_neg hmem, if_neg hmem]
            simp
    · have hstep : stepH T w = stepH_not_mem T w := by
        dsimp [stepH]; exact dif_neg (by simpa [ew] using hw)
      rw [hstep]
      exact matchesTemplate_H_not_mem T w hw (Or.inr ⟨x₀, b, d, hb, hu⟩)

/-! ## Part 2b: Branch T-count tracking, `liftOp`, and `ℤ[ω]` representation of Choi vectors -/

section Part2b

open Classical in
noncomputable def krausWithTCount {S : Set Gate} {n : ℕ} :
    AdaptiveCircuit S n → List (Matrix (Qubits n) (Qubits n) ℂ × ℕ)
  | .done => [(1, 0)]
  | .gate g k =>
      let dt := if g.gate = tGate then 1 else 0
      (krausWithTCount k).map fun (K, c) => (K * embedOp g.gate.mat g.wires, c + dt)
  | .measure q k =>
      (krausWithTCount (k false)).map (fun (K, c) => (K * AdaptiveCircuit.proj q false, c)) ++
      (krausWithTCount (k true)).map (fun (K, c) => (K * AdaptiveCircuit.proj q true, c))

lemma krausWithTCount_map_fst {S : Set Gate} {n : ℕ} (A : AdaptiveCircuit S n) :
    (krausWithTCount A).map Prod.fst = A.krausList := by
  induction A with
  | done =>
      simp [krausWithTCount, AdaptiveCircuit.krausList.eq_1]
  | gate g k ih =>
      rw [krausWithTCount, AdaptiveCircuit.krausList.eq_2, List.map_map, ← ih, List.map_map]
      rfl
  | measure q k ih =>
      rw [krausWithTCount, AdaptiveCircuit.krausList.eq_3, List.map_append, List.map_map, List.map_map,
        ← ih false, ← ih true, List.map_map, List.map_map]
      rfl

lemma omega_sq_eq_I : omega ^ 2 = Complex.I := by
  rw [← inv_sqrt2_mul_one_add_I]
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I)) ^ 2
      = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ * (1 + 2 * Complex.I + Complex.I ^ 2) := by ring
    _ = (2 : ℂ)⁻¹ * (2 * Complex.I + (1 + (-1 : ℂ))) := by rw [hsq2, Complex.I_sq]; ring
    _ = Complex.I := by ring

lemma omega_pow_add_one_zmod8 (p : ZMod 8) :
    omega ^ (p + 1 : ZMod 8).val = omega * omega ^ p.val := by
  have hp : p.val < 8 := ZMod.val_lt p
  have h1 : (1 : ZMod 8).val = 1 := by decide
  rw [ZMod.val_add, h1]
  by_cases h7 : p.val = 7
  · rw [h7]
    norm_num
    rw [show omega * omega ^ 7 = omega ^ 8 by ring, omega_pow_eight]
  · have hlt : p.val + 1 < 8 := by omega
    rw [Nat.mod_eq_of_lt hlt, pow_succ']

lemma ipow_eq_omega_pow (q : ZMod 4) : ipow q = omega ^ (2 * q.val) := by
  rcases zmod4_cases q with rfl | rfl | rfl | rfl
  · have hv : (0 : ZMod 4).val = 0 := by decide
    dsimp [ipow]; rw [hv]; simp
  · have hv : (1 : ZMod 4).val = 1 := by decide
    dsimp [ipow]; rw [hv]; simp [omega_sq_eq_I]
  · have hv : (2 : ZMod 4).val = 2 := by decide
    dsimp [ipow]; rw [hv]
    rw [show 2 * 2 = 4 by rfl, show omega ^ 4 = (omega ^ 2) ^ 2 by ring, omega_sq_eq_I, Complex.I_sq]
  · have hv : (3 : ZMod 4).val = 3 := by decide
    dsimp [ipow]; rw [hv]
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    rw [show 2 * 3 = 6 by rfl, show omega ^ 6 = (omega ^ 2) ^ 3 by ring, omega_sq_eq_I, hI3]

lemma hadamard_ne_tGate : Gate.ofMatrix1 hadamard ≠ tGate := by
  intro h
  have hm := congrArg (fun g : Gate => g.mat (fun _ => false) (fun _ => true)) h
  dsimp [Gate.ofMatrix1, tGate, hadamard, gateT] at hm
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Matrix.diagonal_apply_ne _ (by decide : false ≠ true)] at hm
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    norm_cast
    exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  exact inv_ne_zero hsq hm

lemma sGate_ne_tGate : sGate ≠ tGate := by
  intro h
  have hm := congrArg (fun g : Gate => g.mat (fun _ => true) (fun _ => true)) h
  dsimp [sGate, tGate, Gate.ofMatrix1, rot, gateT] at hm
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq, ↓reduceIte] at hm
  have h1 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]
    simp
  have h2 : Complex.exp (Complex.I * (Real.pi : ℂ) / 4) = omega := rfl
  rw [h1, h2] at hm
  have hsq := congrArg (fun z : ℂ => z ^ 2) hm
  rw [Complex.I_sq, omega_sq_eq_I] at hsq
  have him := congrArg Complex.im hsq
  simp at him

lemma cnot_ne_tGate : Gate.ofMatrix2 cnot ≠ tGate := by
  intro h
  have har := congrArg Gate.arity h
  simp [Gate.ofMatrix2, tGate, Gate.ofMatrix1] at har

noncomputable def liftOp {m : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ) :
    Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ :=
  Matrix.of fun y z => if y 0 = z 0 then M (Fin.tail y) (Fin.tail z) else 0

lemma liftOp_one (m : ℕ) : liftOp (1 : Matrix (Qubits m) (Qubits m) ℂ) = 1 := by
  ext y z
  dsimp [liftOp]
  by_cases hyz : y = z
  · subst hyz
    simp
  · rw [Matrix.one_apply_ne hyz]
    by_cases h0 : y 0 = z 0
    · rw [if_pos h0]
      have htail : Fin.tail y ≠ Fin.tail z := by
        intro ht
        apply hyz
        ext i
        refine Fin.cases ?_ ?_ i
        · exact h0
        · intro j; exact congrFun ht j
      exact Matrix.one_apply_ne htail
    · exact if_neg h0

lemma liftOp_mul {m : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ) :
    liftOp (A * B) = liftOp A * liftOp B := by
  ext y z
  rw [Matrix.mul_apply]
  dsimp [liftOp]
  let e : Bool × Qubits m ≃ Qubits (m + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, Fin.tail x)
      left_inv := fun ⟨b, t⟩ => Prod.ext rfl (funext fun i => by simp [Fin.tail])
      right_inv := fun x => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]
  rw [Fintype.sum_prod_type]
  by_cases h0 : y 0 = z 0
  · rw [if_pos h0, Matrix.mul_apply]
    have hsumB : ∀ b : Bool,
        (∑ t : Qubits m, (if y 0 = b then A (Fin.tail y) t else 0) * (if b = z 0 then B t (Fin.tail z) else 0)) =
          if b = y 0 then ∑ t : Qubits m, A (Fin.tail y) t * B t (Fin.tail z) else 0 := by
      intro b
      by_cases hb : b = y 0
      · subst hb; simp [h0]
      · simp [hb, Ne.symm hb]
    simp_rw [hsumB]
    simp
  · rw [if_neg h0]
    symm
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases hb : y 0 = b
    · have hbz : b ≠ z 0 := fun h => h0 (hb.trans h)
      simp [hbz]
    · simp [hb]

lemma liftOp_proj {m : ℕ} (q : Fin m) (b : Bool) :
    liftOp (AdaptiveCircuit.proj q b) = AdaptiveCircuit.proj q.succ b := by
  ext y z
  dsimp [liftOp, AdaptiveCircuit.proj]
  by_cases hyz : y = z
  · subst hyz
    simp only [↓reduceIte, Matrix.diagonal_apply_eq, Fin.tail]
    by_cases hq : y q.succ = b
    · simp [hq]
    · simp [hq]
  · rw [Matrix.diagonal_apply_ne _ hyz]
    by_cases h0 : y 0 = z 0
    · rw [if_pos h0]
      have htail : Fin.tail y ≠ Fin.tail z := by
        intro ht; apply hyz; ext i
        exact Fin.cases h0 (fun j => congrFun ht j) i
      exact Matrix.diagonal_apply_ne _ htail
    · exact if_neg h0

lemma liftOp_embedOp {k m : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin m) :
    liftOp (embedOp M w) = embedOp M (w.trans (Fin.succEmb m)) := by
  ext y z
  dsimp [liftOp, embedOp]
  have hiff : (y 0 = z 0 ∧ ∀ a ∉ Set.range w, Fin.tail y a = Fin.tail z a) ↔
      ∀ a ∉ Set.range (w.trans (Fin.succEmb m)), y a = z a := by
    constructor
    · rintro ⟨h0, htail⟩ a ha
      induction a using Fin.cases with
      | zero => exact h0
      | succ j =>
          apply htail j
          rintro ⟨i, hi⟩
          apply ha
          exact ⟨i, by simp [hi]⟩
    · intro ha
      refine ⟨ha 0 ?_, fun j hj => ?_⟩
      · rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero (w i) hi
      · exact ha j.succ fun ⟨i, hi⟩ => hj ⟨i, Fin.succ_injective _ hi⟩
  by_cases hcond : y 0 = z 0 ∧ ∀ a ∉ Set.range w, Fin.tail y a = Fin.tail z a
  · rw [if_pos hcond.1, if_pos hcond.2, if_pos (hiff.mp hcond)]
    rfl
  · rw [if_neg (fun h => hcond (hiff.mpr h))]
    by_cases h0 : y 0 = z 0
    · rw [if_pos h0, if_neg (fun h => hcond ⟨h0, h⟩)]
    · exact if_neg h0

lemma liftOp_embedOp_ofMatrix1 {m : ℕ} (M : Matrix Bool Bool ℂ)
    (wires : Fin (Gate.ofMatrix1 M).arity ↪ Fin m) (q : Fin m)
    (hq : wires ⟨0, by simp [Gate.ofMatrix1]⟩ = q) :
    liftOp (embedOp (Gate.ofMatrix1 M).mat wires) =
      embedOp (Gate.ofMatrix1 M).mat (emb1 q.succ) := by
  rw [liftOp_embedOp (k := (Gate.ofMatrix1 M).arity) (Gate.ofMatrix1 M).mat wires]
  congr 1
  refine DFunLike.ext _ _ fun i => ?_
  have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  have hi0 : i = ⟨0, by simp [Gate.ofMatrix1]⟩ := Fin.ext hi
  rw [hi0]
  change (wires ⟨0, by simp [Gate.ofMatrix1]⟩).succ = q.succ
  rw [hq]

lemma liftOp_embedOp_ofMatrix2 {m : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (wires : Fin (Gate.ofMatrix2 M).arity ↪ Fin m) (q₀ q₁ : Fin m)
    (h01 : q₀ ≠ q₁)
    (hq0 : wires ⟨0, by simp [Gate.ofMatrix2]⟩ = q₀)
    (hq1 : wires ⟨1, by simp [Gate.ofMatrix2]⟩ = q₁) :
    liftOp (embedOp (Gate.ofMatrix2 M).mat wires) =
      embedOp (Gate.ofMatrix2 M).mat (emb2 q₀.succ q₁.succ (fun h => h01 (Fin.succ_injective _ h))) := by
  rw [liftOp_embedOp (k := (Gate.ofMatrix2 M).arity) (Gate.ofMatrix2 M).mat wires]
  congr 1
  refine DFunLike.ext _ _ fun i => ?_
  have hlt : i.val < 2 := i.isLt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h | h
  · have hi0 : i = ⟨0, by simp [Gate.ofMatrix2]⟩ := Fin.ext h
    rw [hi0]
    change (wires ⟨0, by simp [Gate.ofMatrix2]⟩).succ = q₀.succ
    rw [hq0]
  · have hi1 : i = ⟨1, by simp [Gate.ofMatrix2]⟩ := Fin.ext h
    rw [hi1]
    change (wires ⟨1, by simp [Gate.ofMatrix2]⟩).succ = q₁.succ
    rw [hq1]

lemma liftOp_tGate_mulVec {m : ℕ} (M_wires : Fin (Gate.ofMatrix1 gateT).arity ↪ Fin m)
    (w : Fin m) (hw : M_wires ⟨0, by simp [Gate.ofMatrix1]⟩ = w) (v : Qubits (m + 1) → ℂ) :
    liftOp (embedOp (Gate.ofMatrix1 gateT).mat M_wires) *ᵥ v =
      (AdaptiveCircuit.proj w.succ false *ᵥ v) +
      omega • (AdaptiveCircuit.proj w.succ true *ᵥ v) := by
  rw [liftOp_embedOp_ofMatrix1 gateT M_wires w hw]
  ext z
  have ht := embedOp_gate1_mulVec (K := m + 1) gateT w.succ v z
  rw [ht]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, proj_mulVec]
  dsimp [gateT]
  by_cases hzw : z w.succ = false
  · have hupd0 : Function.update z w.succ false = z := by
      ext i; by_cases hi : i = w.succ
      · subst hi; simp [hzw]
      · simp [Function.update_of_ne hi]
    rw [hzw, Matrix.diagonal_apply_eq, if_neg (by decide : false ≠ true), one_mul, hupd0,
      Matrix.diagonal_apply_ne _ (by decide : false ≠ true), zero_mul, add_zero,
      if_pos rfl, if_neg (by decide : false ≠ true), mul_zero, add_zero]
  · have hzw' : z w.succ = true := by cases h : z w.succ <;> simp_all
    have hupd1 : Function.update z w.succ true = z := by
      ext i; by_cases hi : i = w.succ
      · subst hi; simp [hzw']
      · simp [Function.update_of_ne hi]
    have homega : Complex.exp (Complex.I * (Real.pi : ℂ) / 4) = omega := rfl
    rw [hzw', Matrix.diagonal_apply_ne _ (by decide : true ≠ false), zero_mul, zero_add,
      Matrix.diagonal_apply_eq, if_pos rfl, hupd1, homega,
      if_neg (by decide : true ≠ false), zero_add, if_pos rfl]

lemma kraus_liftOp_spec {m : ℕ} (A : AdaptiveCircuit CliffordTS m) :
    ∀ (T : QuadTemplate (m + 1)),
      ∃ specs : List (Matrix (Qubits m) (Qubits m) ℂ × ℕ × QuadTemplate (m + 1)),
        specs.map (fun s => (s.1, s.2.1)) = krausWithTCount A ∧
        ∀ s ∈ specs, ∀ (v : Qubits (m + 1) → ℂ), MatchesTemplate T v →
          ∃ L : List (ZMod 8 × (Qubits (m + 1) → ℂ)),
            L.length ≤ 2 ^ s.2.1 ∧
            (∀ pu ∈ L, MatchesTemplate s.2.2 pu.2) ∧
            ∀ z, (liftOp s.1 *ᵥ v) z = (L.map (fun pu => omega ^ pu.1.val * pu.2 z)).sum := by
  induction A with
  | done =>
      intro T
      refine ⟨[(1, 0, T)], by simp [krausWithTCount], ?_⟩
      intro s hs v hv
      simp only [List.mem_singleton] at hs
      subst hs
      refine ⟨[(0, v)], by simp, ?_, ?_⟩
      · intro pu hpu; simp only [List.mem_singleton] at hpu; subst hpu; exact hv
      · intro z; rw [liftOp_one, Matrix.one_mulVec]; simp
  | gate g k ih =>
      intro T
      rcases g with ⟨gate', hmem, wires⟩
      rcases hmem with ((rfl | rfl | rfl) | rfl)
      · -- hadamard
        let q := wires ⟨0, by simp [Gate.ofMatrix1]⟩
        obtain ⟨specs', hmap, hspec⟩ := ih (stepH T q.succ)
        have hne : Gate.ofMatrix1 hadamard ≠ tGate := hadamard_ne_tGate
        refine ⟨specs'.map (fun s => (s.1 * embedOp (Gate.ofMatrix1 hadamard).mat wires, s.2.1, s.2.2)),
          ?_, ?_⟩
        · rw [krausWithTCount, List.map_map, ← hmap, List.map_map]
          simp [hne]
        · intro s hs v hv
          rcases List.mem_map.mp hs with ⟨s', hs', rfl⟩
          rw [liftOp_mul, ← Matrix.mulVec_mulVec,
            liftOp_embedOp_ofMatrix1 hadamard wires q rfl]
          exact hspec s' hs' _ (matchesTemplate_H T q.succ hv)
      · -- gateT (= tGate)
        let q := wires ⟨0, by simp [Gate.ofMatrix1]⟩
        obtain ⟨specs', hmap, hspec⟩ := ih (stepProj T q.succ)
        refine ⟨specs'.map (fun s => (s.1 * embedOp (Gate.ofMatrix1 gateT).mat wires, s.2.1 + 1, s.2.2)),
          ?_, ?_⟩
        · rw [krausWithTCount, List.map_map, ← hmap, List.map_map]
          have hteq : Gate.ofMatrix1 gateT = tGate := rfl
          simp [hteq]
        · intro s hs v hv
          rcases List.mem_map.mp hs with ⟨s', hs', rfl⟩
          rw [liftOp_mul, ← Matrix.mulVec_mulVec]
          have htvec : liftOp (embedOp (Gate.ofMatrix1 gateT).mat wires) *ᵥ v =
              (AdaptiveCircuit.proj q.succ false *ᵥ v) +
              omega • (AdaptiveCircuit.proj q.succ true *ᵥ v) :=
            liftOp_tGate_mulVec wires q rfl v
          obtain ⟨L₀, hlen₀, hmatch₀, hsum₀⟩ :=
            hspec s' hs' (AdaptiveCircuit.proj q.succ false *ᵥ v)
              (matchesTemplate_proj T q.succ false hv)
          obtain ⟨L₁, hlen₁, hmatch₁, hsum₁⟩ :=
            hspec s' hs' (AdaptiveCircuit.proj q.succ true *ᵥ v)
              (matchesTemplate_proj T q.succ true hv)
          refine ⟨L₀ ++ L₁.map (fun pu => (pu.1 + 1, pu.2)), ?_, ?_, ?_⟩
          · simp only [List.length_append, List.length_map, pow_succ]
            omega
          · intro pu hpu
            rcases List.mem_append.mp hpu with h | h
            · exact hmatch₀ pu h
            · rcases List.mem_map.mp h with ⟨pu', hpu', rfl⟩
              exact hmatch₁ pu' hpu'
          · intro z
            rw [htvec, Matrix.mulVec_add, Matrix.mulVec_smul]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, List.map_append, List.sum_append,
              List.map_map]
            rw [hsum₀ z, hsum₁ z]
            congr 1
            have hmul_sum : omega * (L₁.map (fun pu => omega ^ pu.1.val * pu.2 z)).sum =
                (L₁.map (fun pu => omega ^ (pu.1 + 1 : ZMod 8).val * pu.2 z)).sum := by
              clear hlen₀ hlen₁ hmatch₀ hmatch₁ hsum₀ hsum₁ htvec hv
              induction L₁ with
              | nil => simp
              | cons hd tl ihL =>
                  simp only [List.map_cons, List.sum_cons, mul_add]
                  rw [ihL, omega_pow_add_one_zmod8]
                  ring
            exact hmul_sum
      · -- cnot
        let q₀ := wires ⟨0, by simp [Gate.ofMatrix2]⟩
        let q₁ := wires ⟨1, by simp [Gate.ofMatrix2]⟩
        have h01 : q₀ ≠ q₁ := wires.injective.ne (by decide)
        obtain ⟨specs', hmap, hspec⟩ := ih (stepCNOT T q₀.succ q₁.succ)
        have hne : Gate.ofMatrix2 cnot ≠ tGate := cnot_ne_tGate
        refine ⟨specs'.map (fun s => (s.1 * embedOp (Gate.ofMatrix2 cnot).mat wires, s.2.1, s.2.2)),
          ?_, ?_⟩
        · rw [krausWithTCount, List.map_map, ← hmap, List.map_map]
          simp [hne]
        · intro s hs v hv
          rcases List.mem_map.mp hs with ⟨s', hs', rfl⟩
          rw [liftOp_mul, ← Matrix.mulVec_mulVec,
            liftOp_embedOp_ofMatrix2 cnot wires q₀ q₁ h01 rfl rfl]
          have h01s : q₀.succ ≠ q₁.succ := fun h => h01 (Fin.succ_injective _ h)
          exact hspec s' hs' _ (matchesTemplate_CNOT T q₀.succ q₁.succ h01s hv)
      · -- sGate
        dsimp [sGate] at wires ⊢
        let q := wires ⟨0, by simp [Gate.ofMatrix1]⟩
        obtain ⟨specs', hmap, hspec⟩ := ih (stepS T q.succ)
        have hne : Gate.ofMatrix1 (rot (Real.pi / 2)) ≠ tGate := sGate_ne_tGate
        refine ⟨specs'.map (fun s =>
            (s.1 * embedOp (Gate.ofMatrix1 (rot (Real.pi / 2))).mat wires, s.2.1, s.2.2)),
          ?_, ?_⟩
        · rw [krausWithTCount, List.map_map, ← hmap, List.map_map]
          simp [hne]
        · intro s hs v hv
          rcases List.mem_map.mp hs with ⟨s', hs', rfl⟩
          rw [liftOp_mul, ← Matrix.mulVec_mulVec,
            liftOp_embedOp_ofMatrix1 (rot (Real.pi / 2)) wires q rfl]
          exact hspec s' hs' _ (matchesTemplate_S T q.succ hv)
  | measure q k ih =>
      intro T
      obtain ⟨specsf, hmapf, hspecf⟩ := ih false (stepProj T q.succ)
      obtain ⟨specst, hmapt, hspect⟩ := ih true (stepProj T q.succ)
      refine ⟨specsf.map (fun s => (s.1 * AdaptiveCircuit.proj q false, s.2.1, s.2.2)) ++
        specst.map (fun s => (s.1 * AdaptiveCircuit.proj q true, s.2.1, s.2.2)), ?_, ?_⟩
      · rw [krausWithTCount, List.map_append, List.map_map, List.map_map, ← hmapf, ← hmapt,
          List.map_map, List.map_map]
        rfl
      · intro s hs v hv
        rcases List.mem_append.mp hs with h | h
        · rcases List.mem_map.mp h with ⟨s', hs', rfl⟩
          rw [liftOp_mul, ← Matrix.mulVec_mulVec, liftOp_proj]
          exact hspecf s' hs' _ (matchesTemplate_proj T q.succ false hv)
        · rcases List.mem_map.mp h with ⟨s', hs', rfl⟩
          rw [liftOp_mul, ← Matrix.mulVec_mulVec, liftOp_proj]
          exact hspect s' hs' _ (matchesTemplate_proj T q.succ true hv)

noncomputable def initPhi (a : ℕ) : Qubits ((1 + a) + 1) → ℂ := fun z =>
  if z 0 = z (Fin.succ 0) ∧ ∀ l : Fin a, z (Fin.succ (Fin.natAdd 1 l)) = false
  then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  else 0

def pairE0 (a : ℕ) : Fin ((1 + a) + 1) → ZMod 2 := fun i =>
  if i = 0 ∨ i = Fin.succ 0 then 1 else 0

noncomputable def initTemplate (a : ℕ) : QuadTemplate ((1 + a) + 1) :=
  { V := Submodule.span (ZMod 2) {pairE0 a}
    a := fun _ _ => false
    bPar := fun _ => false
    c := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    hc := by
      apply inv_ne_zero
      norm_cast
      exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num)) }

lemma mem_initTemplate_V (a : ℕ) (x : Qubits ((1 + a) + 1)) :
    toZMod2 x ∈ (initTemplate a).V ↔
      x 0 = x (Fin.succ 0) ∧ ∀ l : Fin a, x (Fin.succ (Fin.natAdd 1 l)) = false := by
  change toZMod2 x ∈ Submodule.span (ZMod 2) {pairE0 a} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨α, hα⟩
    have h0 := congrFun hα 0
    have h1 := congrFun hα (Fin.succ 0)
    simp only [Pi.smul_apply, smul_eq_mul, pairE0, true_or, or_true, ↓reduceIte, mul_one] at h0 h1
    have h01 : toZMod2 x 0 = toZMod2 x (Fin.succ 0) := by rw [← h0, ← h1]
    have hx01 : x 0 = x (Fin.succ 0) := by
      cases hx0 : x 0 <;> cases hx1 : x (Fin.succ 0) <;> simp_all [toZMod2, boolToZ2]
    refine ⟨hx01, fun l => ?_⟩
    have hl := congrFun hα (Fin.succ (Fin.natAdd 1 l))
    have hne0 : (Fin.natAdd 1 l).succ ≠ (0 : Fin ((1 + a) + 1)) := Fin.succ_ne_zero _
    have hne1 : (Fin.natAdd 1 l).succ ≠ Fin.succ (0 : Fin (1 + a)) := by
      intro h
      have hv := congrArg Fin.val (Fin.succ_injective _ h)
      simp only [Fin.val_natAdd, Fin.val_zero] at hv
      omega
    simp only [Pi.smul_apply, smul_eq_mul, pairE0, hne0, hne1, or_self, ↓reduceIte, mul_zero] at hl
    cases hxl : x (Fin.succ (Fin.natAdd 1 l))
    · rfl
    · simp [toZMod2, boolToZ2, hxl] at hl
  · rintro ⟨hx01, hanc⟩
    refine ⟨toZMod2 x 0, ?_⟩
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pairE0]
    · by_cases hj0 : j = 0
      · subst hj0; simp [pairE0, hx01, toZMod2]
      · have hjpos : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr fun hv => hj0 (Fin.ext hv)
        let l : Fin a := ⟨j.val - 1, by omega⟩
        have hjeq : j = Fin.natAdd 1 l := Fin.ext (by simp [l]; omega)
        rw [hjeq]
        have hne0 : Fin.succ (Fin.natAdd 1 l) ≠ (0 : Fin ((1 + a) + 1)) := Fin.succ_ne_zero _
        have hne1 : Fin.succ (Fin.natAdd 1 l) ≠ Fin.succ (0 : Fin (1 + a)) := by
          intro h
          have hv := congrArg Fin.val (Fin.succ_injective _ h)
          simp only [Fin.val_natAdd, Fin.val_zero] at hv
          omega
        simp only [Pi.smul_apply, smul_eq_mul, pairE0, hne0, hne1, or_self, ↓reduceIte, mul_zero]
        have hx_f : x (Fin.succ (Fin.natAdd 1 l)) = false := hanc l
        simp [toZMod2, boolToZ2, hx_f]

lemma matchesTemplate_initPhi (a : ℕ) :
    MatchesTemplate (initTemplate a) (initPhi a) := by
  refine Or.inr ⟨0, fun _ => 0, 0, ?_, ?_⟩
  · intro i; simp [initTemplate, boolToZ2, par4]
  · intro x
    have hphase0 : quadPhase (initTemplate a).a (fun _ => 0) 0 x = 0 := by
      simp [initTemplate, quadPhase]
    have hipow0 : ipow 0 = 1 := by
      rw [ipow_eq_omega_pow]; simp
    rw [hphase0, hipow0, mul_one, sub_zero]
    have hcval : (initTemplate a).c = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := rfl
    rw [hcval]
    have hmem := mem_initTemplate_V a x
    dsimp only [initPhi]
    by_cases hc : x 0 = x (Fin.succ 0) ∧ ∀ l : Fin a, x (Fin.succ (Fin.natAdd 1 l)) = false
    · rw [if_pos hc, if_pos (hmem.mpr hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hmem.mp h))]

noncomputable def phiPlusVec : (Fin 2 × Qubits 1) → ℂ := fun p =>
  if decide (p.1 = 1) = p.2 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

lemma liftOp_initPhi_eq_ancillaCompress_phiPlusVec {a : ℕ}
    (K : Matrix (Qubits (1 + a)) (Qubits (1 + a)) ℂ) (j_anc : Qubits a)
    (r : Fin 2) (x : Qubits 1) :
    (liftOp K *ᵥ initPhi a) (Fin.cons (decide (r = 1)) (Fin.append x j_anc)) =
      ((Matrix.kroneckerMap (fun x1 x2 => x1 * x2) 1 (AdaptiveCircuit.ancillaCompress K j_anc)) *ᵥ
        phiPlusVec) (r, x) := by
  rw [Matrix.mulVec, Matrix.mulVec]
  let z₀ : Qubits ((1 + a) + 1) :=
    Fin.cons (decide (r = 1)) (Fin.append (fun _ => decide (r = 1)) (fun _ => false))
  have hlhs : (∑ z : Qubits ((1 + a) + 1),
      liftOp K (Fin.cons (decide (r = 1)) (Fin.append x j_anc)) z * initPhi a z) =
      K (Fin.append x j_anc) (Fin.append (fun _ => decide (r = 1)) (fun _ => false)) *
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [Finset.sum_eq_single z₀]
    · have hz0 : z₀ 0 = decide (r = 1) := Fin.cons_zero _ _
      have hztail : Fin.tail z₀ = Fin.append (fun _ => decide (r = 1)) (fun _ => false) :=
        Fin.tail_cons _ _
      have hz1 : z₀ (Fin.succ 0) = decide (r = 1) := by
        dsimp only [z₀]
        rw [Fin.cons_succ]
        have h0c : (0 : Fin (1 + a)) = Fin.castAdd a 0 := Fin.ext rfl
        rw [h0c, Fin.append_left]
      have hzanc : ∀ l : Fin a, z₀ (Fin.succ (Fin.natAdd 1 l)) = false := by
        intro l
        dsimp only [z₀]
        rw [Fin.cons_succ, Fin.append_right]
      dsimp only [liftOp, initPhi, Matrix.of_apply]
      rw [Fin.cons_zero, Fin.tail_cons, hz0, hz1, if_pos rfl, if_pos ⟨rfl, hzanc⟩, hztail]
    · intro z _ hz
      by_cases hcond : decide (r = 1) = z 0 ∧ z 0 = z (Fin.succ 0) ∧
          ∀ l : Fin a, z (Fin.succ (Fin.natAdd 1 l)) = false
      · exfalso
        apply hz
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hcond.1.symm
        · by_cases hj0 : j = 0
          · subst hj0
            simp only [z₀, Fin.cons_succ]
            have h0c : (Fin.castAdd a (0 : Fin 1) : Fin (1 + a)) = 0 := Fin.ext rfl
            rw [← h0c, Fin.append_left]
            exact hcond.2.1.symm.trans hcond.1.symm
          · have hjpos : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr fun hv => hj0 (Fin.ext hv)
            let l : Fin a := ⟨j.val - 1, by omega⟩
            have hjeq : j = Fin.natAdd 1 l := Fin.ext (by simp [l]; omega)
            rw [hjeq]
            simp only [z₀, Fin.cons_succ, Fin.append_right]
            exact hcond.2.2 l
      · dsimp only [liftOp, initPhi, Matrix.of_apply]
        rw [Fin.cons_zero]
        by_cases h1 : decide (r = 1) = z 0
        · have h2 : ¬ (z 0 = z (Fin.succ 0) ∧ ∀ l : Fin a, z (Fin.succ (Fin.natAdd 1 l)) = false) :=
            fun h => hcond ⟨h1, h⟩
          rw [if_pos h1, if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ z₀) hmem
  have hrhs : (∑ p : Fin 2 × Qubits 1,
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) 1 (AdaptiveCircuit.ancillaCompress K j_anc) (r, x) p *
        phiPlusVec p) =
      K (Fin.append x j_anc) (Fin.append (fun _ => decide (r = 1)) (fun _ => false)) *
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    let y₀ : Qubits 1 := fun _ => decide (r = 1)
    rw [Finset.sum_eq_single (r, y₀)]
    · simp [y₀, phiPlusVec, AdaptiveCircuit.ancillaCompress]
    · intro ⟨r', y⟩ _ hne
      simp only [Matrix.kronecker_apply, phiPlusVec]
      by_cases hrr : r = r'
      · subst hrr
        have hy : y ≠ y₀ := fun h => hne (by rw [h])
        have hy0 : decide (r = 1) ≠ y 0 := by
          intro h
          apply hy
          ext i
          fin_cases i
          exact h.symm
        simp [hy0]
      · simp [Matrix.one_apply_ne hrr]
    · intro hmem; exact absurd (Finset.mem_univ (r, y₀)) hmem
  exact hlhs.trans hrhs.symm

def z4TupleAdd (u v : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)

lemma evalOmega_z4TupleAdd (u v : ℤ × ℤ × ℤ × ℤ) :
    evalOmega (z4TupleAdd u v) = evalOmega u + evalOmega v := by
  exact evalOmega_add u v

def z4TupleSum (xs : List (ℤ × ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ × ℤ :=
  xs.foldr z4TupleAdd (0, 0, 0, 0)

lemma evalOmega_z4TupleSum (xs : List (ℤ × ℤ × ℤ × ℤ)) :
    evalOmega (z4TupleSum xs) = (xs.map evalOmega).sum := by
  induction xs with
  | nil => simp [z4TupleSum, evalOmega_zero]
  | cons hd tl ih =>
      simp only [z4TupleSum, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
      rw [evalOmega_z4TupleAdd, ih]

lemma z4TupleSum_abs_le (xs : List (ℤ × ℤ × ℤ × ℤ))
    (hxs : ∀ u ∈ xs, |(u.1 : ℝ)| ≤ 1 ∧ |(u.2.1 : ℝ)| ≤ 1 ∧ |(u.2.2.1 : ℝ)| ≤ 1 ∧ |(u.2.2.2 : ℝ)| ≤ 1) :
    |((z4TupleSum xs).1 : ℝ)| ≤ xs.length ∧
      |((z4TupleSum xs).2.1 : ℝ)| ≤ xs.length ∧
      |((z4TupleSum xs).2.2.1 : ℝ)| ≤ xs.length ∧
      |((z4TupleSum xs).2.2.2 : ℝ)| ≤ xs.length := by
  induction xs with
  | nil => simp [z4TupleSum]
  | cons hd tl ih =>
      have hhd := hxs hd (by simp)
      have htl := ih (fun u hu => hxs u (by simp [hu]))
      simp only [z4TupleSum, List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at htl ⊢
      dsimp [z4TupleAdd]
      push_cast
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (abs_add_le _ _).trans (by linarith [hhd.1, htl.1])
      · exact (abs_add_le _ _).trans (by linarith [hhd.2.1, htl.2.1])
      · exact (abs_add_le _ _).trans (by linarith [hhd.2.2.1, htl.2.2.1])
      · exact (abs_add_le _ _).trans (by linarith [hhd.2.2.2, htl.2.2.2])

lemma omegaPowRep_abs_le_one_real (k : ℕ) :
    |((omegaPowRep k).1 : ℝ)| ≤ 1 ∧ |((omegaPowRep k).2.1 : ℝ)| ≤ 1 ∧
    |((omegaPowRep k).2.2.1 : ℝ)| ≤ 1 ∧ |((omegaPowRep k).2.2.2 : ℝ)| ≤ 1 := by
  have h := omegaPowRep_abs_le_one k
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1,
    by exact_mod_cast h.2.2.1, by exact_mod_cast h.2.2.2⟩

open Classical in
lemma extract_z4_term_rep {N : ℕ} (T' : QuadTemplate N)
    (pu : ZMod 8 × (Qubits N → ℂ)) (hpu : MatchesTemplate T' pu.2) :
    ∃ f : Qubits N → ℤ × ℤ × ℤ × ℤ,
      (∀ z, |((f z).1 : ℝ)| ≤ 1 ∧ |((f z).2.1 : ℝ)| ≤ 1 ∧
            |((f z).2.2.1 : ℝ)| ≤ 1 ∧ |((f z).2.2.2 : ℝ)| ≤ 1) ∧
      ∀ z, omega ^ pu.1.val * pu.2 z = T'.c * evalOmega (f z) := by
  rcases hpu with h0 | ⟨x₀, b, d, _, hu⟩
  · refine ⟨fun _ => (0, 0, 0, 0), ?_, ?_⟩
    · intro z; norm_num
    · intro z; rw [h0, Pi.zero_apply, mul_zero, evalOmega_zero, mul_zero]
  · refine ⟨fun z => if toZMod2 z - x₀ ∈ T'.V then omegaPowRep (pu.1.val + 2 * (quadPhase T'.a b d z).val) else (0, 0, 0, 0),
      ?_, ?_⟩
    · intro z
      dsimp only
      by_cases hv : toZMod2 z - x₀ ∈ T'.V
      · rw [if_pos hv]; exact omegaPowRep_abs_le_one_real _
      · rw [if_neg hv]; norm_num
    · intro z
      rw [hu z]
      dsimp only
      by_cases hv : toZMod2 z - x₀ ∈ T'.V
      · rw [if_pos hv, if_pos hv, evalOmega_omegaPowRep, ipow_eq_omega_pow, pow_add]
        ring
      · rw [if_neg hv, if_neg hv, mul_zero, evalOmega_zero, mul_zero]

open Classical in
lemma kraus_choi_vec_z_omega_rep {a : ℕ} (A : AdaptiveCircuit CliffordTS (1 + a)) :
    ∃ specs : List (Matrix (Qubits (1 + a)) (Qubits (1 + a)) ℂ × ℕ × QuadTemplate ((1 + a) + 1)),
      specs.map (fun s => (s.1, s.2.1)) = krausWithTCount A ∧
      ∀ s ∈ specs, ∀ (j_anc : Qubits a),
        ∃ (c : ℂ), c ≠ 0 ∧
          ∃ (w : (Fin 2 × Qubits 1) → ℤ × ℤ × ℤ × ℤ),
            (∀ rx, |((w rx).1 : ℝ)| ≤ (2 : ℝ) ^ s.2.1 ∧
                   |((w rx).2.1 : ℝ)| ≤ (2 : ℝ) ^ s.2.1 ∧
                   |((w rx).2.2.1 : ℝ)| ≤ (2 : ℝ) ^ s.2.1 ∧
                   |((w rx).2.2.2 : ℝ)| ≤ (2 : ℝ) ^ s.2.1) ∧
            ∀ rx, ((Matrix.kroneckerMap (fun x1 x2 => x1 * x2) 1
                (AdaptiveCircuit.ancillaCompress s.1 j_anc)) *ᵥ phiPlusVec) rx = c * evalOmega (w rx) := by
  obtain ⟨specs, hmap, hspec⟩ := kraus_liftOp_spec A (initTemplate a)
  refine ⟨specs, hmap, ?_⟩
  intro s hs j_anc
  obtain ⟨L, hlen, hmatch, hsum⟩ := hspec s hs (initPhi a) (matchesTemplate_initPhi a)
  refine ⟨s.2.2.c, s.2.2.hc, ?_⟩
  have hexists : ∀ pu ∈ L, ∃ f : Qubits ((1 + a) + 1) → ℤ × ℤ × ℤ × ℤ,
      (∀ z, |((f z).1 : ℝ)| ≤ 1 ∧ |((f z).2.1 : ℝ)| ≤ 1 ∧
            |((f z).2.2.1 : ℝ)| ≤ 1 ∧ |((f z).2.2.2 : ℝ)| ≤ 1) ∧
      ∀ z, omega ^ pu.1.val * pu.2 z = s.2.2.c * evalOmega (f z) :=
    fun pu hpu => extract_z4_term_rep s.2.2 pu (hmatch pu hpu)
  choose! f hf_bound hf_val using hexists
  let zOf : (Fin 2 × Qubits 1) → Qubits ((1 + a) + 1) :=
    fun rx => Fin.cons (decide (rx.1 = 1)) (Fin.append rx.2 j_anc)
  let w : (Fin 2 × Qubits 1) → ℤ × ℤ × ℤ × ℤ :=
    fun rx => z4TupleSum (L.map fun pu => f pu (zOf rx))
  refine ⟨w, ?_, ?_⟩
  · intro rx
    have hlen_real : (L.length : ℝ) ≤ (2 : ℝ) ^ s.2.1 := by
      exact_mod_cast hlen
    have hb := z4TupleSum_abs_le (L.map fun pu => f pu (zOf rx)) (by
      intro u hu
      rcases List.mem_map.mp hu with ⟨pu, hpu, rfl⟩
      exact hf_bound pu hpu (zOf rx))
    rw [List.length_map] at hb
    exact ⟨hb.1.trans hlen_real, hb.2.1.trans hlen_real, hb.2.2.1.trans hlen_real, hb.2.2.2.trans hlen_real⟩
  · intro rx
    rw [← liftOp_initPhi_eq_ancillaCompress_phiPlusVec s.1 j_anc rx.1 rx.2, hsum (zOf rx)]
    dsimp only [w]
    rw [evalOmega_z4TupleSum, List.map_map]
    clear hsum hlen hf_bound
    induction L with
    | nil => simp
    | cons hd tl ihL =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        have hhd := hf_val hd (by simp) (zOf rx)
        have htl := ihL (fun pu hpu => hmatch pu (by simp [hpu]))
          (fun pu hpu => hf_val pu (by simp [hpu]))
        rw [hhd, htl]
        ring

end Part2b

/-! ## Part 3: Unitarity, Kraus completeness, and trace preservation -/

lemma hadamard_conjTranspose_mul_self : hadamardᴴ * hadamard = 1 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ := by rw [mul_inv]
      _ = (2 : ℂ)⁻¹ := by rw [h2]
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases b <;>
    simp [hadamard, Matrix.conjTranspose_apply, Matrix.one_apply, hsq] <;> norm_num

lemma hadamard_mul_conjTranspose_self : hadamard * hadamardᴴ = 1 := by
  have hh : hadamardᴴ = hadamard := by
    ext a b
    cases a <;> cases b <;> simp [hadamard, Matrix.conjTranspose_apply]
  rw [hh]
  simpa [hh] using hadamard_conjTranspose_mul_self

lemma rot_conjTranspose_mul_self (θ : ℝ) : (rot θ)ᴴ * rot θ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases b <;> simp [rot, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  calc star (Complex.exp (↑θ * Complex.I)) * Complex.exp (↑θ * Complex.I)
      = Complex.exp (star (↑θ * Complex.I)) * Complex.exp (↑θ * Complex.I) := by
          rw [Complex.star_def, Complex.exp_conj]
    _ = Complex.exp (-(↑θ * Complex.I) + ↑θ * Complex.I) := by
          rw [← Complex.exp_add]
          simp [Complex.star_def]
    _ = 1 := by simp

lemma rot_mul_conjTranspose_self (θ : ℝ) : rot θ * (rot θ)ᴴ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases b <;> simp [rot, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  calc Complex.exp (↑θ * Complex.I) * star (Complex.exp (↑θ * Complex.I))
      = Complex.exp (↑θ * Complex.I) * Complex.exp (star (↑θ * Complex.I)) := by
          rw [Complex.star_def, Complex.exp_conj]
    _ = Complex.exp (↑θ * Complex.I + -(↑θ * Complex.I)) := by
          rw [← Complex.exp_add]
          simp [Complex.star_def]
    _ = 1 := by simp

lemma gateT_conjTranspose_mul_self : gateTᴴ * gateT = 1 := by
  have hgt : gateT = rot (Real.pi / 4) := by
    ext a b
    dsimp [gateT, rot]
    congr 1
    ext x
    split_ifs
    · congr 1; push_cast; ring
    · rfl
  rw [hgt]
  exact rot_conjTranspose_mul_self _

lemma gateT_mul_conjTranspose_self : gateT * gateTᴴ = 1 := by
  have hgt : gateT = rot (Real.pi / 4) := by
    ext a b
    dsimp [gateT, rot]
    congr 1
    ext x
    split_ifs
    · congr 1; push_cast; ring
    · rfl
  rw [hgt]
  exact rot_mul_conjTranspose_self _

lemma cnot_conjTranspose_mul_self : cnotᴴ * cnot = 1 := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp [cnot, Matrix.conjTranspose_apply, Matrix.one_apply]

lemma cnot_mul_conjTranspose_self : cnot * cnotᴴ = 1 := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp [cnot, Matrix.conjTranspose_apply, Matrix.one_apply]

def equivQubits1Bool : Qubits 1 ≃ Bool where
  toFun f := f 0
  invFun b _ := b
  left_inv f := by ext i; fin_cases i; rfl
  right_inv _ := rfl

def equivQubits2BoolProd : Qubits 2 ≃ Bool × Bool where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

lemma gate_ofMatrix1_unitary {M : Matrix Bool Bool ℂ}
    (h1 : Mᴴ * M = 1) (h2 : M * Mᴴ = 1) :
    (Gate.ofMatrix1 M).matᴴ * (Gate.ofMatrix1 M).mat = 1 ∧
    (Gate.ofMatrix1 M).mat * (Gate.ofMatrix1 M).matᴴ = 1 := by
  dsimp [Gate.ofMatrix1]
  change (M.submatrix equivQubits1Bool equivQubits1Bool)ᴴ *
      (M.submatrix equivQubits1Bool equivQubits1Bool) = 1 ∧
    (M.submatrix equivQubits1Bool equivQubits1Bool) *
      (M.submatrix equivQubits1Bool equivQubits1Bool)ᴴ = 1
  have hconj : (M.submatrix equivQubits1Bool equivQubits1Bool)ᴴ =
      Mᴴ.submatrix equivQubits1Bool equivQubits1Bool := by
    ext a b; rfl
  constructor
  · rw [hconj, Matrix.submatrix_mul_equiv Mᴴ M equivQubits1Bool equivQubits1Bool equivQubits1Bool, h1]
    ext a b; simp [Matrix.one_apply]
  · rw [hconj, Matrix.submatrix_mul_equiv M Mᴴ equivQubits1Bool equivQubits1Bool equivQubits1Bool, h2]
    ext a b; simp [Matrix.one_apply]

lemma gate_ofMatrix2_unitary {M : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (h1 : Mᴴ * M = 1) (h2 : M * Mᴴ = 1) :
    (Gate.ofMatrix2 M).matᴴ * (Gate.ofMatrix2 M).mat = 1 ∧
    (Gate.ofMatrix2 M).mat * (Gate.ofMatrix2 M).matᴴ = 1 := by
  dsimp [Gate.ofMatrix2]
  change (M.submatrix equivQubits2BoolProd equivQubits2BoolProd)ᴴ *
      (M.submatrix equivQubits2BoolProd equivQubits2BoolProd) = 1 ∧
    (M.submatrix equivQubits2BoolProd equivQubits2BoolProd) *
      (M.submatrix equivQubits2BoolProd equivQubits2BoolProd)ᴴ = 1
  have hconj : (M.submatrix equivQubits2BoolProd equivQubits2BoolProd)ᴴ =
      Mᴴ.submatrix equivQubits2BoolProd equivQubits2BoolProd := by
    ext a b; rfl
  constructor
  · rw [hconj, Matrix.submatrix_mul_equiv Mᴴ M equivQubits2BoolProd equivQubits2BoolProd equivQubits2BoolProd, h1]
    ext a b; simp [Matrix.one_apply]
  · rw [hconj, Matrix.submatrix_mul_equiv M Mᴴ equivQubits2BoolProd equivQubits2BoolProd equivQubits2BoolProd, h2]
    ext a b; simp [Matrix.one_apply]

lemma cliffordTS_unitary (g : Gate) (hg : g ∈ CliffordTS) :
    g.matᴴ * g.mat = 1 ∧ g.mat * g.matᴴ = 1 := by
  rcases hg with ((rfl | rfl | rfl) | rfl)
  · exact gate_ofMatrix1_unitary hadamard_conjTranspose_mul_self hadamard_mul_conjTranspose_self
  · exact gate_ofMatrix1_unitary gateT_conjTranspose_mul_self gateT_mul_conjTranspose_self
  · exact gate_ofMatrix2_unitary cnot_conjTranspose_mul_self cnot_mul_conjTranspose_self
  · exact gate_ofMatrix1_unitary (rot_conjTranspose_mul_self _) (rot_mul_conjTranspose_self _)

lemma rotGate_unitary (θ : ℝ) (g : Gate) (hg : g ∈ ({Gate.ofMatrix1 (rot θ)} : Set Gate)) :
    g.matᴴ * g.mat = 1 ∧ g.mat * g.matᴴ = 1 := by
  rw [Set.mem_singleton_iff] at hg
  subst hg
  exact gate_ofMatrix1_unitary (rot_conjTranspose_mul_self θ) (rot_mul_conjTranspose_self θ)

lemma embedOp_conjTranspose {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    (embedOp M w)ᴴ = embedOp Mᴴ w := by
  ext y z
  dsimp [embedOp, Matrix.conjTranspose_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (fun a ha => (h1 a ha).symm)
  · exfalso; exact h1 (fun a ha => (h2 a ha).symm)
  · simp

open Classical in
lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp A w * embedOp B w = embedOp (A * B) w := by
  ext y z
  rw [Matrix.mul_apply]
  dsimp [embedOp]
  by_cases hyz : ∀ a ∉ Set.range w, y a = z a
  · rw [if_pos hyz, Matrix.mul_apply]
    let f : Qubits k → Qubits n :=
      fun u a => if h : ∃ i, w i = a then u (Classical.choose h) else y a
    have hf_comp : ∀ u : Qubits k, f u ∘ w = u := by
      intro u
      ext i
      dsimp [f]
      have h : ∃ j, w j = w i := ⟨i, rfl⟩
      rw [dif_pos h]
      congr 1
      exact w.injective (Classical.choose_spec h)
    have hf_out : ∀ u : Qubits k, ∀ a ∉ Set.range w, f u a = y a := by
      intro u a ha
      dsimp [f]
      exact dif_neg ha
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ h
      have hc := congrArg (fun g => g ∘ w) h
      rwa [hf_comp u₁, hf_comp u₂] at hc
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun u₁ _ u₂ _ h => hf_inj h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ a ∉ Set.range w, y a = f u a := fun a ha => (hf_out u a ha).symm
      have h2 : ∀ a ∉ Set.range w, f u a = z a := fun a ha => (hf_out u a ha).trans (hyz a ha)
      rw [if_pos h1, if_pos h2, hf_comp u]
    · intro x _ hx
      have hnot : ¬ ∀ a ∉ Set.range w, y a = x a := by
        intro hax
        apply hx
        rw [Finset.mem_image]
        refine ⟨x ∘ w, Finset.mem_univ _, ?_⟩
        ext a
        dsimp [f]
        by_cases ha : ∃ i, w i = a
        · rw [dif_pos ha]
          exact congrArg x (Classical.choose_spec ha)
        · rw [dif_neg ha]
          exact hax a ha
      rw [if_neg hnot, zero_mul]
  · rw [if_neg hyz]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : ∀ a ∉ Set.range w, y a = x a
    · have h2 : ¬ ∀ a ∉ Set.range w, x a = z a := by
        intro hax
        exact hyz fun a ha => (h1 a ha).trans (hax a ha)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma embedOp_one {k n : ℕ} (w : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) w = 1 := by
  ext y z
  dsimp [embedOp]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [Matrix.one_apply_ne hyz]
    by_cases hout : ∀ a ∉ Set.range w, y a = z a
    · rw [if_pos hout]
      have hcomp : y ∘ w ≠ z ∘ w := by
        intro h
        apply hyz
        ext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩
          exact congrFun h i
        · exact hout a ha
      exact Matrix.one_apply_ne hcomp
    · exact if_neg hout

lemma embedOp_conjTranspose_mul_self {k n : ℕ} {M : Matrix (Qubits k) (Qubits k) ℂ}
    (w : Fin k ↪ Fin n) (hM : Mᴴ * M = 1) :
    (embedOp M w)ᴴ * embedOp M w = 1 := by
  rw [embedOp_conjTranspose, embedOp_mul, hM, embedOp_one]

lemma embedOp_mul_conjTranspose_self {k n : ℕ} {M : Matrix (Qubits k) (Qubits k) ℂ}
    (w : Fin k ↪ Fin n) (hM : M * Mᴴ = 1) :
    embedOp M w * (embedOp M w)ᴴ = 1 := by
  rw [embedOp_conjTranspose, embedOp_mul, hM, embedOp_one]

lemma proj_conjTranspose {n : ℕ} (q : Fin n) (b : Bool) :
    (AdaptiveCircuit.proj q b)ᴴ = AdaptiveCircuit.proj q b := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  dsimp [AdaptiveCircuit.proj]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ (Ne.symm hxy)]
    simp

lemma proj_sq_sum_eq_one {n : ℕ} (q : Fin n) :
    (AdaptiveCircuit.proj q false)ᴴ * AdaptiveCircuit.proj q false +
      (AdaptiveCircuit.proj q true)ᴴ * AdaptiveCircuit.proj q true = 1 := by
  rw [proj_conjTranspose, proj_conjTranspose]
  ext x y
  dsimp [AdaptiveCircuit.proj]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    cases x q <;> simp
  · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]

lemma krausList_sum_conj_mul {S : Set Gate} {n : ℕ}
    (hS : ∀ g ∈ S, g.matᴴ * g.mat = 1) (A : AdaptiveCircuit S n) :
    (A.krausList.map fun K => Kᴴ * K).sum = 1 := by
  induction A with
  | done =>
      simp [AdaptiveCircuit.krausList.eq_1]
  | gate g k ih =>
      rw [AdaptiveCircuit.krausList.eq_2, List.map_map]
      have hmap : (List.map ((fun K => Kᴴ * K) ∘ fun K => K * embedOp g.gate.mat g.wires) k.krausList) =
          k.krausList.map (fun K => (embedOp g.gate.mat g.wires)ᴴ * (Kᴴ * K) * embedOp g.gate.mat g.wires) := by
        congr 1
        ext K
        simp only [Function.comp_apply, Matrix.conjTranspose_mul, mul_assoc]
      rw [hmap]
      have hfactor : ∀ L : List (Matrix (Qubits n) (Qubits n) ℂ),
          (L.map fun K => (embedOp g.gate.mat g.wires)ᴴ * (Kᴴ * K) * embedOp g.gate.mat g.wires).sum =
            (embedOp g.gate.mat g.wires)ᴴ * (L.map fun K => Kᴴ * K).sum * embedOp g.gate.mat g.wires := by
        intro L
        induction L with
        | nil => simp
        | cons hd tl ihL =>
            simp only [List.map_cons, List.sum_cons, ihL, Matrix.mul_add, Matrix.add_mul]
      rw [hfactor, ih, mul_one, embedOp_conjTranspose_mul_self _ (hS g.gate g.mem)]
  | measure q k ih =>
      rw [AdaptiveCircuit.krausList.eq_3, List.map_append, List.sum_append, List.map_map, List.map_map]
      have hfactor : ∀ b (L : List (Matrix (Qubits n) (Qubits n) ℂ)),
          (L.map ((fun K => Kᴴ * K) ∘ fun K => K * AdaptiveCircuit.proj q b)).sum =
            (AdaptiveCircuit.proj q b)ᴴ * (L.map fun K => Kᴴ * K).sum * AdaptiveCircuit.proj q b := by
        intro b L
        induction L with
        | nil => simp
        | cons hd tl ihL =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply,
              Matrix.conjTranspose_mul, mul_assoc, ihL, Matrix.mul_add, Matrix.add_mul]
      rw [hfactor false, hfactor true, ih false, ih true, mul_one, mul_one, proj_sq_sum_eq_one]

lemma list_kraus_trace_sum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (L : List (Matrix m n ℂ)) (σ : Matrix n n ℂ) :
    (L.map fun K => (K * σ * Kᴴ).trace).sum = ((L.map fun K => Kᴴ * K).sum * σ).trace := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.add_mul, Matrix.trace_add, ih]
      congr 1
      rw [Matrix.mul_assoc hd σ hdᴴ, Matrix.trace_mul_comm hd (σ * hdᴴ),
        Matrix.mul_assoc σ hdᴴ hd, Matrix.trace_mul_comm σ (hdᴴ * hd)]

/-! ## Part 4: Spectral decomposition, `traceNorm` bounds, and Choi identities -/

section SpectralAndChoi

lemma complex_nonneg_ofReal {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := by
  rw [Complex.nonneg_iff]
  simp [hr]

lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

lemma posSemidef_vecMulVec_self {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro x
    have hid : star x ⬝ᵥ (Matrix.vecMulVec ψ (star ψ)).mulVec x =
        (star x ⬝ᵥ ψ) * star (star x ⬝ᵥ ψ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [star_mul, star_star]; ring
    rw [hid, complex_mul_star_self]
    exact complex_nonneg_ofReal (sq_nonneg _)

lemma posSemidef_of_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (f i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ).PosSemidef := by
  have hd : (Matrix.diagonal (fun i => (f i : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact complex_nonneg_ofReal (hf i)
  exact hd.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)

lemma unitary_conj_mul_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) * ((U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * (A * B) * (U : Matrix ι ι ℂ)ᴴ := by
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.prop
  calc ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) * ((U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ)
      = (U : Matrix ι ι ℂ) * A * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * B * (U : Matrix ι ι ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = (U : Matrix ι ι ℂ) * (A * B) * (U : Matrix ι ι ℂ)ᴴ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

lemma trace_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).trace = A.trace := by
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.prop
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma isHermitian_spectral_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  exact hs

lemma traceNorm_hermitian_eq_sum_abs {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    WildeQIT.traceNorm H = ∑ i, |hH.eigenvalues i| := by
  let U := hH.eigenvectorUnitary
  let A : Matrix ι ι ℂ :=
    (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => Complex.ofReal |hH.eigenvalues i|) * (U : Matrix ι ι ℂ)ᴴ
  have hApsd : A.PosSemidef := posSemidef_of_unitary_diag U _ (fun i => abs_nonneg _)
  have hAnonneg : 0 ≤ A := hApsd.nonneg
  have hHform : H = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      (U : Matrix ι ι ℂ)ᴴ := isHermitian_spectral_form hH
  have hsq : Hᴴ * H = A ^ 2 := by
    rw [hH.eq, pow_two]
    conv_lhs => rw [hHform]
    dsimp [A]
    rw [unitary_conj_mul_conj, unitary_conj_mul_conj,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg (fun D => (U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ) ?_
    congr 1
    ext i
    norm_cast
    rw [← pow_two, ← pow_two, sq_abs]
  dsimp [WildeQIT.traceNorm]
  rw [hsq, CFC.sqrt_sq A hAnonneg, trace_unitary_conj]
  simp only [Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]

lemma hermitian_split_psd {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ Hpos Hneg : Matrix ι ι ℂ,
      Hpos.PosSemidef ∧ Hneg.PosSemidef ∧ H = Hpos - Hneg ∧
      Hpos.trace.re + Hneg.trace.re = WildeQIT.traceNorm H := by
  let U := hH.eigenvectorUnitary
  let fpos : ι → ℝ := fun i => max (hH.eigenvalues i) 0
  let fneg : ι → ℝ := fun i => max (-hH.eigenvalues i) 0
  let Hpos := (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (fpos i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ
  let Hneg := (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (fneg i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ
  refine ⟨Hpos, Hneg, posSemidef_of_unitary_diag U fpos (fun _ => le_max_right _ _),
    posSemidef_of_unitary_diag U fneg (fun _ => le_max_right _ _), ?_, ?_⟩
  · have hHform := isHermitian_spectral_form hH
    rw [hHform]
    dsimp [Hpos, Hneg]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 1
    congr 1
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, fpos, fneg]
      norm_cast
      rcases le_total (hH.eigenvalues i) 0 with hi | hi
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]; ring
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]; ring
    · simp [Matrix.diagonal_apply_ne _ h]
  · dsimp [Hpos, Hneg]
    rw [trace_unitary_conj, trace_unitary_conj, Matrix.trace_diagonal, Matrix.trace_diagonal]
    simp only [Complex.re_sum, Complex.ofReal_re]
    rw [← Finset.sum_add_distrib, traceNorm_hermitian_eq_sum_abs hH]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [fpos, fneg]
    rcases le_total (hH.eigenvalues i) 0 with hi | hi
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), abs_of_nonpos hi, zero_add]
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), abs_of_nonneg hi, add_zero]

lemma psd_trace_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U := hA.isHermitian.eigenvectorUnitary
  have hAform := isHermitian_spectral_form hA.isHermitian
  have htr : (A * B).trace =
      (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
        ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ))).trace := by
    calc (A * B).trace
        = (((U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
            (U : Matrix ι ι ℂ)ᴴ) * B).trace := congrArg (fun X => (X * B).trace) hAform
      _ = ((U : Matrix ι ι ℂ) * (Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
            ((U : Matrix ι ι ℂ)ᴴ * B))).trace := by simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
            ((U : Matrix ι ι ℂ)ᴴ * B)) * (U : Matrix ι ι ℂ)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hentry : ∀ i : ι,
      (Matrix.diagonal (fun k => (hA.isHermitian.eigenvalues k : ℂ)) *
        ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ))) i i =
        (hA.isHermitian.eigenvalues i : ℂ) * ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) i i :=
    fun i => by simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htr, Matrix.trace]
  simp_rw [Matrix.diag_apply, hentry]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg (hA.eigenvalues_nonneg i) ?_
  have hUBU : ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)).PosSemidef :=
    hB.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)
  have hd : 0 ≤ ((U : Matrix ι ι ℂ)ᴴ * B * (U : Matrix ι ι ℂ)) i i := hUBU.diag_nonneg
  rw [Complex.nonneg_iff] at hd
  exact hd.1

lemma psd_le_trace_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    ((P.trace.re : ℂ) • (1 : Matrix ι ι ℂ) - P).PosSemidef := by
  let U := hP.isHermitian.eigenvectorUnitary
  have hPform := isHermitian_spectral_form hP.isHermitian
  have htr : P.trace.re = ∑ i, hP.isHermitian.eigenvalues i := by
    rw [hP.isHermitian.trace_eq_sum_eigenvalues]
    simp [Complex.re_sum]
  have hU1 : (U : Matrix ι ι ℂ) * (1 : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
    rw [Matrix.mul_one]
    exact Matrix.mem_unitaryGroup_iff.mp U.prop
  have h1 : (P.trace.re : ℂ) • (1 : Matrix ι ι ℂ) =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (fun _ => (P.trace.re : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
    calc (P.trace.re : ℂ) • (1 : Matrix ι ι ℂ)
        = (P.trace.re : ℂ) • ((U : Matrix ι ι ℂ) * (1 : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by rw [hU1]
      _ = (U : Matrix ι ι ℂ) * ((P.trace.re : ℂ) • (1 : Matrix ι ι ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = _ := by rw [Matrix.smul_one_eq_diagonal]
  have hdiag : (Matrix.diagonal (fun _ : ι => (P.trace.re : ℂ)) -
      Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ))) =
      Matrix.diagonal (fun i => ((P.trace.re - hP.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]
  have heq : (P.trace.re : ℂ) • (1 : Matrix ι ι ℂ) - P =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((P.trace.re - hP.isHermitian.eigenvalues i : ℝ) : ℂ)) *
        (U : Matrix ι ι ℂ)ᴴ := by
    calc (P.trace.re : ℂ) • (1 : Matrix ι ι ℂ) - P
        = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun _ => (P.trace.re : ℂ)) * (U : Matrix ι ι ℂ)ᴴ -
            (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ)) *
              (U : Matrix ι ι ℂ)ᴴ := congr_arg₂ (· - ·) h1 hPform
      _ = (U : Matrix ι ι ℂ) * (Matrix.diagonal (fun _ : ι => (P.trace.re : ℂ)) -
            Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ))) *
              (U : Matrix ι ι ℂ)ᴴ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = _ := by rw [hdiag]
  rw [heq]
  refine posSemidef_of_unitary_diag U _ fun i => ?_
  rw [sub_nonneg, htr]
  exact Finset.single_le_sum (fun j _ => hP.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma psd_trace_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace.re ≤ A.trace.re * B.trace.re := by
  have hnonneg := psd_trace_mul_nonneg (psd_le_trace_smul_one hA) hB
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, sub_nonneg] at hnonneg
  exact hnonneg

lemma psd_trace_sq_le_sq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (M * M).trace.re ≤ M.trace.re ^ 2 := by
  simpa [pow_two] using psd_trace_mul_le hM hM

lemma trace_re_abs_le_of_le_smul_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {T H : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c) (hT : T.PosSemidef)
    (hTc : ((c : ℂ) • (1 : Matrix ι ι ℂ) - T).PosSemidef) (hH : H.IsHermitian) :
    |(T * H).trace.re| ≤ c * WildeQIT.traceNorm H := by
  obtain ⟨Hp, Hn, hHp, hHn, hsplit, hsum⟩ := hermitian_split_psd hH
  have h1 : 0 ≤ (T * Hp).trace.re := psd_trace_mul_nonneg hT hHp
  have h2 : (T * Hp).trace.re ≤ c * Hp.trace.re := by
    have hsub := psd_trace_mul_nonneg hTc hHp
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, sub_nonneg] at hsub
    exact hsub
  have h3 : 0 ≤ (T * Hn).trace.re := psd_trace_mul_nonneg hT hHn
  have h4 : (T * Hn).trace.re ≤ c * Hn.trace.re := by
    have hsub := psd_trace_mul_nonneg hTc hHn
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, sub_nonneg] at hsub
    exact hsub
  have hHp_nn : 0 ≤ Hp.trace.re := by
    have htr := hHp.trace_nonneg
    rw [Complex.nonneg_iff] at htr
    exact htr.1
  have hHn_nn : 0 ≤ Hn.trace.re := by
    have htr := hHn.trace_nonneg
    rw [Complex.nonneg_iff] at htr
    exact htr.1
  have hsub_tr : (T * H).trace.re = (T * Hp).trace.re - (T * Hn).trace.re := by
    conv_lhs => rw [hsplit]
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [hsub_tr, abs_le]
  constructor
  · nlinarith
  · nlinarith

lemma hermitian_trace_sq_eq_sum_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (H * H).trace.re = ∑ x, ∑ y, ‖H x y‖ ^ 2 := by
  have hconj : Hᴴ = H := hH.eq
  calc (H * H).trace.re
      = (Hᴴ * H).trace.re := by rw [hconj]
    _ = (∑ y, ∑ x, star (H x y) * H x y).re := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = ∑ y, ∑ x, (star (H x y) * H x y).re := by simp [Complex.re_sum]
    _ = ∑ x, ∑ y, ‖H x y‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [mul_comm, complex_mul_star_self, Complex.ofReal_re]

lemma traceNorm_hermitian_le_sqrt_card_mul_frob {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {B : ℝ} (hB : 0 ≤ B) (hH : H.IsHermitian)
    (hsq : (H * H).trace.re ≤ B ^ 2) :
    WildeQIT.traceNorm H ≤ Real.sqrt (Fintype.card ι) * B := by
  let U := hH.eigenvectorUnitary
  have hHform := isHermitian_spectral_form hH
  have htr2 : (H * H).trace.re = ∑ i, hH.eigenvalues i ^ 2 := by
    have hHH : H * H = (U : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
      conv_lhs => rw [hHform]
      rw [unitary_conj_mul_conj, Matrix.diagonal_mul_diagonal]
      congr 2; ext i; push_cast; ring
    rw [hHH, trace_unitary_conj, Matrix.trace_diagonal]
    simp only [Complex.re_sum, Complex.ofReal_re]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |hH.eigenvalues i|)
  simp only [Finset.card_univ, sq_abs] at hcs
  have hle : (WildeQIT.traceNorm H) ^ 2 ≤ (Real.sqrt (Fintype.card ι) * B) ^ 2 := by
    rw [traceNorm_hermitian_eq_sum_abs hH, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc (∑ i, |hH.eigenvalues i|) ^ 2
        ≤ (Fintype.card ι : ℝ) * ∑ i, hH.eigenvalues i ^ 2 := hcs
      _ = (Fintype.card ι : ℝ) * (H * H).trace.re := by rw [htr2]
      _ ≤ (Fintype.card ι : ℝ) * B ^ 2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
  have htn_nn : 0 ≤ WildeQIT.traceNorm H := by
    rw [traceNorm_hermitian_eq_sum_abs hH]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith [mul_nonneg (Real.sqrt_nonneg (Fintype.card ι)) hB]

lemma frob_sub_proj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) {ψ : ι → ℂ}
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hleak : ((1 - Matrix.vecMulVec ψ (star ψ)) * H).trace.re ≤ δ) :
    ((H - ((Matrix.vecMulVec ψ (star ψ) * H).trace.re : ℂ) • Matrix.vecMulVec ψ (star ψ)) *
      (H - ((Matrix.vecMulVec ψ (star ψ) * H).trace.re : ℂ) • Matrix.vecMulVec ψ (star ψ))).trace.re ≤
      2 * (Matrix.vecMulVec ψ (star ψ) * H).trace.re * δ + δ ^ 2 := by
  let Pproj := Matrix.vecMulVec ψ (star ψ)
  let q := (Pproj * H).trace.re
  let Q : Matrix ι ι ℂ := 1 - Pproj
  have hPpsd : Pproj.PosSemidef := posSemidef_vecMulVec_self ψ
  have hPsq : Pproj * Pproj = Pproj := by
    ext x y
    simp only [Pproj, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hsum1 : (∑ i, ψ i * star (ψ i)) = 1 := by
      have hre : (∑ i, ψ i * star (ψ i)) = ∑ i, ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => complex_mul_star_self (ψ i)
      rw [hre, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
    calc ∑ z, (ψ x * star (ψ z)) * (ψ z * star (ψ y))
        = ψ x * (∑ z, ψ z * star (ψ z)) * star (ψ y) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => by ring
      _ = ψ x * star (ψ y) := by rw [hsum1, mul_one]
  have hPtr : Pproj.trace = 1 := by
    simp only [Pproj, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hre : (∑ i, ψ i * star (ψ i)) = ∑ i, ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => complex_mul_star_self (ψ i)
    rw [hre, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  have hq_eq : (Pproj * H).trace = (q : ℂ) := by
    have hst : star (Pproj * H).trace = (Pproj * H).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hPpsd.isHermitian.eq,
        hH.isHermitian.eq, Matrix.trace_mul_comm]
    exact (Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hst)).symm
  have hP_one_sub : Q.PosSemidef := by
    have htr_re : Pproj.trace.re = 1 := by rw [hPtr]; simp
    simpa [Q, htr_re] using psd_le_trace_smul_one hPpsd
  have hQ_herm : Q.IsHermitian := hP_one_sub.isHermitian
  have hQ_sq : Q * Q = Q := by
    dsimp [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPsq]
    abel
  have hPQ : Pproj * Q = 0 := by
    dsimp [Q]
    rw [Matrix.mul_sub, Matrix.mul_one, hPsq, sub_self]
  have hQP : Q * Pproj = 0 := by
    dsimp [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, hPsq, sub_self]
  have hPHP : Pproj * H * Pproj = (q : ℂ) • Pproj := by
    ext x y
    simp only [Pproj, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hsum_eq : (∑ a, ∑ b, (ψ x * star (ψ a)) * H a b * (ψ b * star (ψ y))) =
        ψ x * (Pproj * H).trace * star (ψ y) := by
      have htrPH : (Pproj * H).trace = ∑ a, ∑ b, star (ψ a) * H a b * ψ b := by
        simp only [Pproj, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Pi.star_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [htrPH, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, hsum_eq, hq_eq]
    ring
  have hsplit_H : H - (q : ℂ) • Pproj = Pproj * H * Q + Q * H * Pproj + Q * H * Q := by
    have h1 : (Pproj + Q) * H * (Pproj + Q) = H := by
      have hPQ1 : Pproj + Q = 1 := by simp [Q]
      rw [hPQ1, Matrix.one_mul, Matrix.mul_one]
    calc H - (q : ℂ) • Pproj
        = (Pproj + Q) * H * (Pproj + Q) - Pproj * H * Pproj := by rw [h1, hPHP]
      _ = Pproj * H * Q + Q * H * Pproj + Q * H * Q := by
          simp only [Matrix.add_mul, Matrix.mul_add]
          abel
  let A := Pproj * H * Q
  let B := Q * H * Pproj
  let C := Q * H * Q
  have hAA : A * A = 0 := by
    dsimp [A]
    calc Pproj * H * Q * (Pproj * H * Q) = Pproj * H * (Q * Pproj) * H * Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQP, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hAC : (A * C).trace = 0 := by
    dsimp [A, C]
    rw [Matrix.trace_mul_comm]
    have hzero : Q * H * Q * (Pproj * H * Q) = 0 := by
      calc Q * H * Q * (Pproj * H * Q) = Q * H * (Q * Pproj) * H * Q := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQP, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    rw [hzero, Matrix.trace_zero]
  have hBB : B * B = 0 := by
    dsimp [B]
    calc Q * H * Pproj * (Q * H * Pproj) = Q * H * (Pproj * Q) * H * Pproj := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPQ, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hBC : B * C = 0 := by
    dsimp [B, C]
    calc Q * H * Pproj * (Q * H * Q) = Q * H * (Pproj * Q) * H * Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPQ, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hCA : C * A = 0 := by
    dsimp [A, C]
    calc Q * H * Q * (Pproj * H * Q) = Q * H * (Q * Pproj) * H * Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQP, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hCB : (C * B).trace = 0 := by
    dsimp [B, C]
    rw [Matrix.trace_mul_comm]
    have hzero : Q * H * Pproj * (Q * H * Q) = 0 := by
      calc Q * H * Pproj * (Q * H * Q) = Q * H * (Pproj * Q) * H * Q := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPQ, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    rw [hzero, Matrix.trace_zero]
  have hAB : (A * B).trace = (Pproj * H * Q * H).trace := by
    dsimp [A, B]
    calc (Pproj * H * Q * (Q * H * Pproj)).trace
        = (Pproj * (H * (Q * Q) * H * Pproj)).trace := by simp only [Matrix.mul_assoc]
      _ = ((H * (Q * Q) * H * Pproj) * Pproj).trace := Matrix.trace_mul_comm _ _
      _ = (H * Q * H * Pproj).trace := by
            rw [hQ_sq, Matrix.mul_assoc _ Pproj Pproj, hPsq]
      _ = (Pproj * (H * Q * H)).trace := Matrix.trace_mul_comm _ _
      _ = (Pproj * H * Q * H).trace := by simp only [Matrix.mul_assoc]
  have hBA : (B * A).trace = (Pproj * H * Q * H).trace := by
    rw [Matrix.trace_mul_comm, hAB]
  have hsq_decomp : ((H - (q : ℂ) • Pproj) * (H - (q : ℂ) • Pproj)).trace =
      2 * (Pproj * H * Q * H).trace + (C * C).trace := by
    rw [hsplit_H]
    change ((A + B + C) * (A + B + C)).trace = _
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, hAA, hBB, hBC, hCA,
      Matrix.trace_zero, hAC, hCB, hAB, hBA]
    ring
  let U := hH.isHermitian.eigenvectorUnitary
  let S : Matrix ι ι ℂ := (U : Matrix ι ι ℂ) *
    Matrix.diagonal (fun i => Complex.ofReal (Real.sqrt (hH.isHermitian.eigenvalues i))) *
    (U : Matrix ι ι ℂ)ᴴ
  have hSpsd : S.PosSemidef := posSemidef_of_unitary_diag U _ (fun _ => Real.sqrt_nonneg _)
  have hSS : S * S = H := by
    have hdiag : (Matrix.diagonal (fun i => Complex.ofReal (Real.sqrt (hH.isHermitian.eigenvalues i))) *
        Matrix.diagonal (fun i => Complex.ofReal (Real.sqrt (hH.isHermitian.eigenvalues i)))) =
        Matrix.diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      norm_cast
      exact Real.mul_self_sqrt (hH.eigenvalues_nonneg i)
    dsimp [S]
    rw [unitary_conj_mul_conj, hdiag, ← isHermitian_spectral_form hH.isHermitian]
  have hSPS : (S * Pproj * S).PosSemidef := by
    have h := hPpsd.conjTranspose_mul_mul_same S
    rwa [hSpsd.isHermitian.eq] at h
  have hSQS : (S * Q * S).PosSemidef := by
    have h := hP_one_sub.conjTranspose_mul_mul_same S
    rwa [hSpsd.isHermitian.eq] at h
  have htr_SPS : (S * Pproj * S).trace.re = q := by
    have htr : (S * Pproj * S).trace = (Pproj * H).trace := by
      rw [Matrix.trace_mul_comm (S * Pproj) S, ← Matrix.mul_assoc S S Pproj, hSS,
        Matrix.trace_mul_comm]
    rw [htr]
  have htr_SQS : (S * Q * S).trace.re = (Q * H).trace.re := by
    have htr : (S * Q * S).trace = (Q * H).trace := by
      rw [Matrix.trace_mul_comm (S * Q) S, ← Matrix.mul_assoc S S Q, hSS,
        Matrix.trace_mul_comm]
    rw [htr]
  have htr_cross : (Pproj * H * Q * H).trace = ((S * Pproj * S) * (S * Q * S)).trace := by
    calc (Pproj * H * Q * H).trace
        = (Pproj * (S * S) * Q * (S * S)).trace := by rw [hSS]
      _ = ((Pproj * S) * (S * Q * S * S)).trace := by simp only [Matrix.mul_assoc]
      _ = ((S * Q * S * S) * (Pproj * S)).trace := Matrix.trace_mul_comm _ _
      _ = ((S * Q * S) * (S * Pproj * S)).trace := by simp only [Matrix.mul_assoc]
      _ = ((S * Pproj * S) * (S * Q * S)).trace := Matrix.trace_mul_comm _ _
  have hcross_le : (Pproj * H * Q * H).trace.re ≤ q * δ := by
    rw [htr_cross]
    have hle := psd_trace_mul_le hSPS hSQS
    rw [htr_SPS, htr_SQS] at hle
    have hq_nn : 0 ≤ q := psd_trace_mul_nonneg hPpsd hH
    exact hle.trans (mul_le_mul_of_nonneg_left hleak hq_nn)
  have hC_psd : C.PosSemidef := by
    dsimp [C]
    have h := hH.conjTranspose_mul_mul_same Q
    rwa [hQ_herm.eq] at h
  have hC_tr : C.trace.re = (Q * H).trace.re := by
    dsimp [C]
    rw [Matrix.trace_mul_comm (Q * H) Q, ← Matrix.mul_assoc Q Q H, hQ_sq]
  have hC_tr_nn : 0 ≤ C.trace.re := by
    have h := hC_psd.trace_nonneg
    rw [Complex.nonneg_iff] at h
    exact h.1
  have hCC_le : (C * C).trace.re ≤ δ ^ 2 := by
    have hle := psd_trace_sq_le_sq_trace hC_psd
    rw [hC_tr] at hle
    have hle' : (Q * H).trace.re ^ 2 ≤ δ ^ 2 := by
      nlinarith [hleak, hC_tr_nn, hC_tr]
    exact hle.trans hle'
  rw [hsq_decomp, Complex.add_re, Complex.mul_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  linarith


noncomputable def phiPlusMat : Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ :=
  Matrix.vecMulVec phiPlusVec (star phiPlusVec)

lemma phiPlusVec_norm_sq : ∑ p : Fin 2 × Qubits 1, ‖phiPlusVec p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  have hq : ∀ r : Fin 2, ∑ q : Qubits 1, ‖phiPlusVec (r, q)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    intro r
    let q₀ : Qubits 1 := fun _ => decide (r = 1)
    rw [Finset.sum_eq_single q₀]
    · simp only [phiPlusVec, q₀, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · intro q _ hq
      have hne : decide (r = 1) ≠ q 0 := by
        intro h
        apply hq
        ext i; fin_cases i; exact h.symm
      simp [phiPlusVec, hne]
    · intro hm; exact absurd (Finset.mem_univ q₀) hm
  simp [hq]

lemma isDensityOperator_phiPlusMat : WildeQIT.IsDensityOperator phiPlusMat := by
  refine ⟨posSemidef_vecMulVec_self phiPlusVec, ?_⟩
  simp only [phiPlusMat, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hre : (∑ i : Fin 2 × Qubits 1, phiPlusVec i * star (phiPlusVec i)) =
      ∑ i, ((‖phiPlusVec i‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => complex_mul_star_self (phiPlusVec i)
  rw [hre, ← Complex.ofReal_sum, phiPlusVec_norm_sq, Complex.ofReal_one]

noncomputable def rot1 (θ : ℝ) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  (rot θ).submatrix equivQubits1Bool equivQubits1Bool

lemma rotCircuit_channelRef_phiPlusMat (θ : ℝ) :
    (rotCircuit θ).channelRef 2 phiPlusMat =
      Matrix.vecMulVec ((Matrix.kroneckerMap (fun x1 x2 => x1 * x2) 1 (rot1 θ)).mulVec phiPlusVec)
        (star ((Matrix.kroneckerMap (fun x1 x2 => x1 * x2) 1 (rot1 θ)).mulVec phiPlusVec)) := by
  dsimp [AdaptiveCircuit.channelRef, rotCircuit]
  rw [AdaptiveCircuit.krausList.eq_2, AdaptiveCircuit.krausList.eq_1]
  simp only [List.map_singleton, List.sum_singleton, Matrix.one_mul]
  have hemb : embedOp (Gate.ofMatrix1 (rot θ)).mat
      ⟨fun _ => 0, fun x y _ => Fin.ext ((Nat.lt_one_iff.mp x.isLt).trans (Nat.lt_one_iff.mp y.isLt).symm)⟩ = rot1 θ := by
    ext y z
    dsimp [embedOp, Gate.ofMatrix1, rot1, equivQubits1Bool]
    split_ifs with hvac
    · rfl
    · exfalso
      apply hvac
      intro a ha
      exfalso
      apply ha
      refine ⟨⟨0, by simp [Gate.ofMatrix1]⟩, ?_⟩
      ext
      exact (Nat.lt_one_iff.mp a.isLt).symm
  rw [hemb]
  dsimp [phiPlusMat]
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  ext p
  simp [Matrix.vecMul, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, mul_comm]

lemma ancillaChannel_trace_identity {a : ℕ}
    (K : Matrix (Qubits (1 + a)) (Qubits (1 + a)) ℂ) (ρ : Matrix (Qubits 1) (Qubits 1) ℂ) :
    (K * appendZeroDM a ρ * Kᴴ).trace =
      ∑ j_anc : Qubits a,
        (AdaptiveCircuit.ancillaCompress K j_anc * ρ * (AdaptiveCircuit.ancillaCompress K j_anc)ᴴ).trace := by
  let e : Qubits 1 × Qubits a ≃ Qubits (1 + a) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun x => (fun i => x (Fin.castAdd a i), fun l => x (Fin.natAdd 1 l))
      left_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun x => by
        ext i
        dsimp only
        by_cases hi : i.val < 1
        · have hi0 : i = Fin.castAdd a ⟨i.val, hi⟩ := Fin.ext rfl
          rw [hi0, Fin.append_left]
        · let l : Fin a := ⟨i.val - 1, by omega⟩
          have hil : i = Fin.natAdd 1 l := Fin.ext (by simp [l]; omega)
          rw [hil, Fin.append_right] }
  rw [Matrix.mul_assoc K (appendZeroDM a ρ) Kᴴ, Matrix.trace_mul_comm K _, Matrix.mul_assoc (appendZeroDM a ρ) Kᴴ K]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hy_decomp : ∀ (x1 : Qubits 1) (x2 : Qubits a),
      (∑ y : Qubits (1 + a), (appendZeroDM a ρ) (e (x1, x2)) y * (∑ z : Qubits (1 + a), Kᴴ y z * K z (e (x1, x2)))) =
      ∑ y1 : Qubits 1, ∑ y2 : Qubits a,
        (appendZeroDM a ρ) (e (x1, x2)) (e (y1, y2)) *
          (∑ z : Qubits (1 + a), Kᴴ (e (y1, y2)) z * K z (e (x1, x2))) := by
    intro x1 x2
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hx_step : ∀ (x1 : Qubits 1) (x2 : Qubits a),
      (∑ y : Qubits (1 + a), (appendZeroDM a ρ) (e (x1, x2)) y * (∑ z : Qubits (1 + a), Kᴴ y z * K z (e (x1, x2)))) =
        ∑ y1 : Qubits 1, ∑ y2 : Qubits a,
          (appendZeroDM a ρ) (e (x1, x2)) (e (y1, y2)) *
            (∑ z : Qubits (1 + a), Kᴴ (e (y1, y2)) z * K z (e (x1, x2))) := hy_decomp
  calc (∑ x1 : Qubits 1, ∑ x2 : Qubits a,
          ∑ y : Qubits (1 + a), (appendZeroDM a ρ) (e (x1, x2)) y * (∑ z : Qubits (1 + a), Kᴴ y z * K z (e (x1, x2))))
      = ∑ x2 : Qubits a, ∑ x1 : Qubits 1,
          ∑ y1 : Qubits 1, ∑ y2 : Qubits a,
            (appendZeroDM a ρ) (e (x1, x2)) (e (y1, y2)) *
              (∑ z : Qubits (1 + a), Kᴴ (e (y1, y2)) z * K z (e (x1, x2))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x1 _ => hx_step x1 x2
    _ = ∑ x1 : Qubits 1, ∑ y1 : Qubits 1, ρ x1 y1 *
          ∑ z : Qubits (1 + a), star (K z (Fin.append y1 (fun _ => false))) *
            K z (Fin.append x1 (fun _ => false)) := by
        rw [Finset.sum_eq_single (fun _ : Fin a => false)]
        · refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ => ?_
          rw [Finset.sum_eq_single (fun _ : Fin a => false)]
          · have hfx : ∀ l : Fin a, (e (x1, fun _ => false)) (Fin.natAdd 1 l) = false := by
              intro l; simp [e, Fin.append_right]
            have hfy : ∀ l : Fin a, (e (y1, fun _ => false)) (Fin.natAdd 1 l) = false := by
              intro l; simp [e, Fin.append_right]
            dsimp [appendZeroDM]
            rw [if_pos ⟨hfx, hfy⟩]
            have hx1eq : (fun i => (e (x1, fun _ => false)) (Fin.castAdd a i)) = x1 :=
              funext fun i => by simp [e, Fin.append_left]
            have hy1eq : (fun i => (e (y1, fun _ => false)) (Fin.castAdd a i)) = y1 :=
              funext fun i => by simp [e, Fin.append_left]
            rw [hx1eq, hy1eq]
            rfl
          · intro y2 _ hy2
            have hnot : ¬ ∀ l : Fin a, (e (y1, y2)) (Fin.natAdd 1 l) = false := by
              intro hall; apply hy2; ext l; simpa [e, Fin.append_right] using hall l
            dsimp [appendZeroDM]
            rw [if_neg (fun h => hnot h.2), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x2 _ hx2
          refine Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun y2 _ => ?_
          have hnot : ¬ ∀ l : Fin a, (e (x1, x2)) (Fin.natAdd 1 l) = false := by
            intro hall; apply hx2; ext l; simpa [e, Fin.append_right] using hall l
          dsimp [appendZeroDM]
          rw [if_neg (fun h => hnot h.1), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    _ = ∑ j_anc : Qubits a,
          (AdaptiveCircuit.ancillaCompress K j_anc * ρ * (AdaptiveCircuit.ancillaCompress K j_anc)ᴴ).trace := by
        have hswap : (∑ x1 : Qubits 1, ∑ y1 : Qubits 1, ρ x1 y1 *
            ∑ z : Qubits (1 + a), star (K z (Fin.append y1 (fun _ => false))) *
              K z (Fin.append x1 (fun _ => false))) =
            ∑ z : Qubits (1 + a), ∑ x1 : Qubits 1, ∑ y1 : Qubits 1,
              K z (Fin.append x1 (fun _ => false)) * ρ x1 y1 *
                star (K z (Fin.append y1 (fun _ => false))) := by
          simp_rw [Finset.mul_sum]
          trans ∑ x1 : Qubits 1, ∑ z : Qubits (1 + a), ∑ y1 : Qubits 1,
              K z (Fin.append x1 (fun _ => false)) * ρ x1 y1 *
                star (K z (Fin.append y1 (fun _ => false)))
          · refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y1 _ => by ring
          · rw [Finset.sum_comm]
        rw [hswap, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j_anc _ => ?_
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          AdaptiveCircuit.ancillaCompress, e, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z1 _ => ?_
        rw [Finset.sum_comm]

def fin2ToQubit1 (r : Fin 2) : Qubits 1 := fun _ => decide (r = 1)

def qubit1ToFin2 (y : Qubits 1) : Fin 2 := if y 0 then 1 else 0

def equivFin2Qubit1 : Fin 2 ≃ Qubits 1 where
  toFun := fin2ToQubit1
  invFun := qubit1ToFin2
  left_inv r := by fin_cases r <;> rfl
  right_inv y := by
    ext i; fin_cases i
    cases hy : y 0 <;> simp [fin2ToQubit1, qubit1ToFin2, hy]

noncomputable def choiTestOp (ρ : Matrix (Qubits 1) (Qubits 1) ℂ) :
    Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ :=
  Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
    ((2 : ℂ) • (ρ.submatrix equivFin2Qubit1 equivFin2Qubit1).transpose)
    (1 : Matrix (Qubits 1) (Qubits 1) ℂ)

lemma kronecker_psd_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : Matrix ι ι ℂ} (hS : S.PosSemidef) :
    (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) S (1 : Matrix κ κ ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · dsimp [Matrix.IsHermitian]
    rw [Matrix.conjTranspose_kronecker, hS.isHermitian.eq, Matrix.conjTranspose_one]
  · intro v
    have hsum : star v ⬝ᵥ
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) S (1 : Matrix κ κ ℂ)).mulVec v =
        ∑ k : κ, star (fun i => v (i, k)) ⬝ᵥ S.mulVec (fun i => v (i, k)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.kronecker_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [Matrix.one_apply_ne hk'.symm]
      · intro hm; exact absurd (Finset.mem_univ k) hm
    rw [hsum]
    exact Finset.sum_nonneg fun k _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 _

lemma choiTestOp_psd_and_le_two {ρ : Matrix (Qubits 1) (Qubits 1) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    (choiTestOp ρ).PosSemidef ∧
    ((2 : ℂ) • (1 : Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ) - choiTestOp ρ).PosSemidef := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := (ρ.submatrix equivFin2Qubit1 equivFin2Qubit1).transpose
  have hPpsd : P.PosSemidef := by
    apply Matrix.PosSemidef.transpose
    exact (Matrix.posSemidef_submatrix_equiv equivFin2Qubit1).mpr hρ.1
  have hPtr : P.trace.re = 1 := by
    have h1 : P.trace = ρ.trace := by
      dsimp only [P]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp equivFin2Qubit1 (fun y => ρ y y)
    rw [h1, hρ.2]; simp
  have h1subP : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P).PosSemidef := by
    have h := psd_le_trace_smul_one hPpsd
    rw [hPtr] at h
    simpa using h
  constructor
  · exact kronecker_psd_one (hPpsd.smul (by norm_num : (0 : ℂ) ≤ 2))
  · have hdiff : (2 : ℂ) • (1 : Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ) - choiTestOp ρ =
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
          ((2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - P))
          (1 : Matrix (Qubits 1) (Qubits 1) ℂ) := by
      ext ⟨r₁, x₁⟩ ⟨r₂, x₂⟩
      dsimp [choiTestOp, P]
      simp only [Matrix.one_apply, Prod.mk.injEq]
      by_cases hx : x₁ = x₂ <;> by_cases hr : r₁ = r₂ <;> simp [hx, hr] <;> ring
    rw [hdiff]
    exact kronecker_psd_one (h1subP.smul (by norm_num : (0 : ℂ) ≤ 2))

lemma choiTestOp_trace_kraus {ρ M : Matrix (Qubits 1) (Qubits 1) ℂ} :
    (choiTestOp ρ *
      ((Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ) M) * phiPlusMat *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ) M)ᴴ)).trace =
      (M * ρ * Mᴴ).trace := by
  let v := (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ) M).mulVec phiPlusVec
  have hmat : (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ) M) * phiPlusMat *
      (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ) M)ᴴ =
      Matrix.vecMulVec v (star v) := by
    dsimp [phiPlusMat, v]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    congr 1
    ext p
    simp [Matrix.vecMul, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, mul_comm]
  have hv_val : ∀ r : Fin 2, ∀ x : Qubits 1,
      v (r, x) = M x (equivFin2Qubit1 r) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    intro r x
    dsimp [v, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single (equivFin2Qubit1 r)]
      · simp [Matrix.kronecker_apply, phiPlusVec, equivFin2Qubit1, fin2ToQubit1]
      · intro y _ hy
        have hne : decide (r = 1) ≠ y 0 := by
          intro h; apply hy; ext i; fin_cases i; exact h.symm
        simp [Matrix.kronecker_apply, phiPlusVec, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun y _ => by
        dsimp only
        rw [Matrix.one_apply_ne hr'.symm, zero_mul, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ r) hm
  rw [hmat]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.vecMulVec_apply, Pi.star_apply, choiTestOp, Matrix.kronecker_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.submatrix_apply]
  have hzero_x : ∀ (x₁ : Qubits 1) (r₁ r₂ : Fin 2),
      ∑ x₂ : Qubits 1,
        (2 * ρ (equivFin2Qubit1 r₂) (equivFin2Qubit1 r₁) * (1 : Matrix (Qubits 1) (Qubits 1) ℂ) x₁ x₂) *
          (v (r₂, x₂) * star (v (r₁, x₁))) =
        2 * ρ (equivFin2Qubit1 r₂) (equivFin2Qubit1 r₁) * v (r₂, x₁) * star (v (r₁, x₁)) := by
    intro x₁ r₁ r₂
    rw [Finset.sum_eq_single x₁]
    · simp; ring
    · intro x₂ _ hx₂; simp [Matrix.one_apply_ne hx₂.symm]
    · intro hm; exact absurd (Finset.mem_univ x₁) hm
  have hreord : (∑ r₁ : Fin 2, ∑ x₁ : Qubits 1, ∑ r₂ : Fin 2, ∑ x₂ : Qubits 1,
      (2 * ρ (equivFin2Qubit1 r₂) (equivFin2Qubit1 r₁) * (1 : Matrix (Qubits 1) (Qubits 1) ℂ) x₁ x₂) *
        (v (r₂, x₂) * star (v (r₁, x₁)))) =
      ∑ r₁ : Fin 2, ∑ r₂ : Fin 2, ∑ x₁ : Qubits 1,
        2 * ρ (equivFin2Qubit1 r₂) (equivFin2Qubit1 r₁) * v (r₂, x₁) * star (v (r₁, x₁)) := by
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun x₁ _ => hzero_x x₁ r₁ r₂
  rw [hreord]
  simp_rw [hv_val]
  have h2sq : (2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 := by
    have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    rw [hst, mul_assoc, ← mul_inv, h2]
    norm_num
  have hterm : ∀ r₁ r₂ : Fin 2, ∀ x₁ : Qubits 1,
      2 * ρ (equivFin2Qubit1 r₂) (equivFin2Qubit1 r₁) *
          (M x₁ (equivFin2Qubit1 r₂) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
          star (M x₁ (equivFin2Qubit1 r₁) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
        M x₁ (equivFin2Qubit1 r₂) * ρ (equivFin2Qubit1 r₂) (equivFin2Qubit1 r₁) *
          star (M x₁ (equivFin2Qubit1 r₁)) := by
    intro r₁ r₂ x₁
    rw [star_mul]
    calc 2 * ρ (equivFin2Qubit1 r₂) (equivFin2Qubit1 r₁) *
          (M x₁ (equivFin2Qubit1 r₂) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
          (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star (M x₁ (equivFin2Qubit1 r₁)))
        = (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
            (M x₁ (equivFin2Qubit1 r₂) * ρ (equivFin2Qubit1 r₂) (equivFin2Qubit1 r₁) *
              star (M x₁ (equivFin2Qubit1 r₁))) := by ring
      _ = _ := by rw [h2sq, one_mul]
  simp_rw [hterm]
  rw [equivFin2Qubit1.sum_comp (fun y => ∑ r₂ : Fin 2, ∑ x₁ : Qubits 1,
    M x₁ (equivFin2Qubit1 r₂) * ρ (equivFin2Qubit1 r₂) y * star (M x₁ y))]
  have hcomp2 : ∀ y : Qubits 1,
      (∑ r₂ : Fin 2, ∑ x₁ : Qubits 1,
        M x₁ (equivFin2Qubit1 r₂) * ρ (equivFin2Qubit1 r₂) y * star (M x₁ y)) =
      ∑ x₂ : Qubits 1, ∑ x₁ : Qubits 1, M x₁ x₂ * ρ x₂ y * star (M x₁ y) := fun y =>
    equivFin2Qubit1.sum_comp (fun x₂ => ∑ x₁ : Qubits 1, M x₁ x₂ * ρ x₂ y * star (M x₁ y))
  simp_rw [hcomp2]
  have hswap1 : ∀ y : Qubits 1,
      (∑ x₂ : Qubits 1, ∑ x₁ : Qubits 1, M x₁ x₂ * ρ x₂ y * star (M x₁ y)) =
      ∑ x₁ : Qubits 1, ∑ x₂ : Qubits 1, M x₁ x₂ * ρ x₂ y * star (M x₁ y) := fun y =>
    Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, mul_assoc]

lemma list_map_sum_eq_zero_of_forall_zero {α : Type*} (L : List α) (f : α → ℝ)
    (hf : ∀ a ∈ L, f a = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hf hd (by simp), zero_add]
      exact ih fun a ha => hf a (by simp [ha])

lemma list_map_sum_le_list_map_sum {α : Type*} (L : List α) (f g : α → ℝ)
    (hfg : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hfg hd (by simp)) (ih fun a ha => hfg a (by simp [ha]))

lemma list_map_sum_lt_of_exists_lt {α : Type*} (L : List α) (f g : α → ℝ)
    (hfg : ∀ a ∈ L, f a ≤ g a) (hex : ∃ a ∈ L, f a < g a) :
    (L.map f).sum < (L.map g).sum := by
  induction L with
  | nil => rcases hex with ⟨a, ha, _⟩; simp at ha
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases hex with ⟨a, ha, halt⟩
      simp only [List.mem_cons] at ha
      rcases ha with rfl | htl
      · exact add_lt_add_of_lt_of_le halt (list_map_sum_le_list_map_sum tl f g fun b hb => hfg b (by simp [hb]))
      · exact add_lt_add_of_le_of_lt (hfg hd (by simp))
          (ih (fun b hb => hfg b (by simp [hb])) ⟨a, htl, halt⟩)

lemma list_map_const_mul_sum {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map fun a => c * f a).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [ih, mul_add]

lemma exists_le_mul_of_sum_le {α : Type*} (L : List α)
    (mass leak : α → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hmass_nn : ∀ a ∈ L, 0 ≤ mass a)
    (hleak_nn : ∀ a ∈ L, 0 ≤ leak a)
    (hsum_mass : (1 / 2 : ℝ) ≤ (L.map mass).sum)
    (hsum_leak : (L.map leak).sum ≤ 2 * ε) :
    ∃ a ∈ L, 0 < mass a ∧ leak a ≤ (4 * ε) * mass a := by
  by_contra hnone
  push Not at hnone
  have hpointwise : ∀ a ∈ L, (4 * ε) * mass a ≤ leak a := by
    intro a ha
    by_cases hm : 0 < mass a
    · exact le_of_lt (hnone a ha hm)
    · have hm0 : mass a = 0 := le_antisymm (not_lt.mp hm) (hmass_nn a ha)
      rw [hm0, mul_zero]
      exact hleak_nn a ha
  have hpos_ex : ∃ a ∈ L, 0 < mass a := by
    by_contra hno
    push Not at hno
    have hzero : (L.map mass).sum = 0 :=
      list_map_sum_eq_zero_of_forall_zero L mass fun a ha =>
        le_antisymm (hno a ha) (hmass_nn a ha)
    linarith
  rcases hpos_ex with ⟨a0, ha0, ha0_pos⟩
  have hlt : (L.map (fun a => (4 * ε) * mass a)).sum < (L.map leak).sum :=
    list_map_sum_lt_of_exists_lt L (fun a => (4 * ε) * mass a) leak hpointwise
      ⟨a0, ha0, hnone a0 ha0 ha0_pos⟩
  rw [list_map_const_mul_sum] at hlt
  have h4 : 2 * ε ≤ (4 * ε) * (L.map mass).sum := by nlinarith
  linarith

end SpectralAndChoi

open Classical in
lemma expectedCountIn_eq_sum_krausWithTCount {n : ℕ} (A : AdaptiveCircuit CliffordTS n)
    (σ : Matrix (Qubits n) (Qubits n) ℂ) :
    A.expectedCountIn {tGate} σ =
      ((krausWithTCount A).map fun p => (p.2 : ℝ) * (p.1 * σ * p.1ᴴ).trace.re).sum := by
  induction A generalizing σ with
  | done =>
      simp [AdaptiveCircuit.expectedCountIn.eq_1, krausWithTCount]
  | gate g k ih =>
      let U := embedOp g.gate.mat g.wires
      have hU : Uᴴ * U = 1 :=
        embedOp_conjTranspose_mul_self g.wires (cliffordTS_unitary g.gate g.mem).1
      have htr_eq : (U * σ * Uᴴ).trace = σ.trace := by
        rw [Matrix.mul_assoc U σ Uᴴ, Matrix.trace_mul_comm U _, Matrix.mul_assoc σ Uᴴ U, hU,
          Matrix.mul_one]
      rw [AdaptiveCircuit.expectedCountIn.eq_2, Set.mem_singleton_iff, ih (U * σ * Uᴴ),
        krausWithTCount]
      simp only [List.map_map]
      have hsplit : ∀ L : List (Matrix (Qubits n) (Qubits n) ℂ × ℕ),
          (List.map
              ((fun p : Matrix (Qubits n) (Qubits n) ℂ × ℕ => (p.2 : ℝ) * (p.1 * σ * p.1ᴴ).trace.re) ∘
                fun p => (p.1 * U, p.2 + if g.gate = tGate then 1 else 0)) L).sum =
            (L.map fun p => (p.2 : ℝ) * (p.1 * (U * σ * Uᴴ) * p.1ᴴ).trace.re).sum +
            ((if g.gate = tGate then (1 : ℝ) else 0) *
              (L.map fun p => (p.1 * (U * σ * Uᴴ) * p.1ᴴ).trace.re).sum) := by
        intro L
        induction L with
        | nil => simp
        | cons hd tl ihtl =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply]
            have hconj : (hd.1 * U) * σ * (hd.1 * U)ᴴ = hd.1 * (U * σ * Uᴴ) * hd.1ᴴ := by
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
            rw [hconj, ihtl]
            split_ifs <;> simp <;> ring
      have hre : ∀ L : List (Matrix (Qubits n) (Qubits n) ℂ × ℕ),
          (L.map fun p : Matrix (Qubits n) (Qubits n) ℂ × ℕ =>
            (p.1 * (U * σ * Uᴴ) * p.1ᴴ).trace.re).sum =
            ((L.map fun p : Matrix (Qubits n) (Qubits n) ℂ × ℕ =>
              (p.1 * (U * σ * Uᴴ) * p.1ᴴ).trace).sum).re := by
        intro L
        induction L with
        | nil => simp
        | cons hd tl ihtl => simp [ihtl]
      have hkraus_sum :
          ((krausWithTCount k).map fun p => (p.1 * (U * σ * Uᴴ) * p.1ᴴ).trace.re).sum = σ.trace.re := by
        have hC : ((krausWithTCount k).map fun p => (p.1 * (U * σ * Uᴴ) * p.1ᴴ).trace).sum =
            σ.trace := by
          have h1 : ((krausWithTCount k).map fun p => (p.1 * (U * σ * Uᴴ) * p.1ᴴ).trace).sum =
              (k.krausList.map fun K => (K * (U * σ * Uᴴ) * Kᴴ).trace).sum := by
            rw [← krausWithTCount_map_fst k, List.map_map]
            rfl
          rw [h1, list_kraus_trace_sum, krausList_sum_conj_mul (fun g hg => (cliffordTS_unitary g hg).1) k,
            Matrix.one_mul, htr_eq]
        rw [hre (krausWithTCount k), hC]
      rw [hsplit (krausWithTCount k), hkraus_sum]
      split_ifs <;> simp <;> ring
  | measure q k ih =>
      rw [AdaptiveCircuit.expectedCountIn.eq_3, ih false, ih true, krausWithTCount, List.map_append,
        List.sum_append, List.map_map, List.map_map]
      have hfl : ∀ b (L : List (Matrix (Qubits n) (Qubits n) ℂ × ℕ)),
          (List.map
              ((fun p : Matrix (Qubits n) (Qubits n) ℂ × ℕ => (p.2 : ℝ) * (p.1 * σ * p.1ᴴ).trace.re) ∘
                fun p => (p.1 * AdaptiveCircuit.proj q b, p.2)) L).sum =
            (L.map fun p =>
              (p.2 : ℝ) * (p.1 * (AdaptiveCircuit.proj q b * σ * (AdaptiveCircuit.proj q b)ᴴ) * p.1ᴴ).trace.re).sum := by
        intro b L
        induction L with
        | nil => simp
        | cons hd tl ihtl =>
            simp only [List.map_cons, List.sum_cons, Function.comp_apply, ihtl]
            have hconj : (hd.1 * AdaptiveCircuit.proj q b) * σ * (hd.1 * AdaptiveCircuit.proj q b)ᴴ =
                hd.1 * (AdaptiveCircuit.proj q b * σ * (AdaptiveCircuit.proj q b)ᴴ) * hd.1ᴴ := by
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
            rw [hconj]
      rw [hfl false, hfl true]

lemma choose_j_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / (10 : ℝ) ^ 20) :
    ∃ j : ℕ, 1 ≤ j ∧ 100 * Real.sqrt ε ≤ Real.pi / (2 : ℝ) ^ j ∧
      Real.pi / (2 : ℝ) ^ j ≤ 200 * Real.sqrt ε := by
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_lt : Real.sqrt ε < 1 / (10 : ℝ) ^ 10 := by
    have h1 : ε < (1 / (10 : ℝ) ^ 10) ^ 2 := by
      calc ε < 1 / (10 : ℝ) ^ 20 := hε1
        _ = (1 / (10 : ℝ) ^ 10) ^ 2 := by norm_num
    exact Real.sqrt_lt' (by norm_num) |>.mpr h1
  let X : ℝ := Real.pi / (100 * Real.sqrt ε)
  have h2leX : 2 ≤ X := by
    dsimp [X]
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hden_pos : 0 < 100 * Real.sqrt ε := by linarith
    have hden_lt : 100 * Real.sqrt ε < 1 := by
      have : 100 * (1 / (10 : ℝ) ^ 10) < 1 := by norm_num
      nlinarith
    rw [le_div_iff₀ hden_pos]
    nlinarith
  let N : ℕ := ⌊X⌋₊
  have h2leN : 2 ≤ N := Nat.le_floor h2leX
  have hN_ne : N ≠ 0 := by omega
  let j : ℕ := Nat.log 2 N
  have hj1 : 1 ≤ j := by
    have hlog2 : 1 = Nat.log 2 2 := by decide
    rw [hlog2]
    exact Nat.log_mono_right h2leN
  refine ⟨j, hj1, ?_, ?_⟩
  · have hpow : 2 ^ j ≤ N := Nat.pow_log_le_self 2 hN_ne
    have hpowR : (2 : ℝ) ^ j ≤ (N : ℝ) := by exact_mod_cast hpow
    have hNR : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
    have h2X : (2 : ℝ) ^ j ≤ Real.pi / (100 * Real.sqrt ε) := hpowR.trans hNR
    have hden_pos : 0 < 100 * Real.sqrt ε := by linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [le_div_iff₀ h2pos]
    rw [le_div_iff₀ hden_pos] at h2X
    linarith
  · have hlt : N < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hle : N + 1 ≤ 2 * 2 ^ j := by
      rw [pow_succ'] at hlt
      omega
    have hleR : (N : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ j := by exact_mod_cast hle
    have hXlt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    have hXle : Real.pi / (100 * Real.sqrt ε) ≤ 2 * (2 : ℝ) ^ j := (hXlt.le).trans hleR
    have hden_pos : 0 < 100 * Real.sqrt ε := by linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [div_le_iff₀ h2pos]
    rw [div_le_iff₀ hden_pos] at hXle
    nlinarith

lemma exp_mul_I_sub_one_norm (θ : ℝ) :
    ‖Complex.exp (↑θ * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hfac : Complex.exp (↑θ * Complex.I) - 1 =
      Complex.exp (↑(θ / 2) * Complex.I) *
        (Complex.exp (↑(θ / 2) * Complex.I) - Complex.exp (↑(-(θ / 2)) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ↑(θ / 2) * Complex.I + ↑(θ / 2) * Complex.I = ↑θ * Complex.I := by
      push_cast; ring
    have h2 : ↑(θ / 2) * Complex.I + ↑(-(θ / 2)) * Complex.I = 0 := by
      push_cast; ring
    rw [h1, h2, Complex.exp_zero]
  have hdiff : Complex.exp (↑(θ / 2) * Complex.I) - Complex.exp (↑(-(θ / 2)) * Complex.I) =
      2 * Complex.I * ↑(Real.sin (θ / 2)) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [hfac, hdiff, norm_mul, norm_mul, norm_mul]
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs]
  ring

lemma exp_mul_I_sub_one_bounds {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / (10 : ℝ) ^ 20)
    (hθ_lo : 100 * Real.sqrt ε ≤ θ) (hθ_hi : θ ≤ 200 * Real.sqrt ε) :
    50 * Real.sqrt ε ≤ ‖Complex.exp (↑θ * Complex.I) - 1‖ ∧
      ‖Complex.exp (↑θ * Complex.I) - 1‖ ≤ 200 * Real.sqrt ε := by
  rw [exp_mul_I_sub_one_norm]
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_lt : Real.sqrt ε < 1 / (10 : ℝ) ^ 10 := by
    have h1 : ε < (1 / (10 : ℝ) ^ 10) ^ 2 := by
      calc ε < 1 / (10 : ℝ) ^ 20 := hε1
        _ = (1 / (10 : ℝ) ^ 10) ^ 2 := by norm_num
    exact Real.sqrt_lt' (by norm_num) |>.mpr h1
  have hθ_pos : 0 < θ := by linarith
  have hθ_half_pos : 0 ≤ θ / 2 := by linarith
  have hθ_half_le : θ / 2 ≤ Real.pi / 2 := by
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have : θ ≤ 200 * (1 / (10 : ℝ) ^ 10) := by nlinarith
    linarith
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_half_pos (by linarith [Real.two_le_pi])
  rw [abs_of_nonneg hsin_nn]
  constructor
  · have hmul := Real.mul_le_sin hθ_half_pos hθ_half_le
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h2 : 2 / Real.pi * (θ / 2) = θ / Real.pi := by ring
    rw [h2] at hmul
    have hpi_div : 2 * (θ / Real.pi) ≥ 2 * (100 * Real.sqrt ε) / 4 := by
      have h1 : 100 * Real.sqrt ε / 4 ≤ θ / Real.pi := by
        calc 100 * Real.sqrt ε / 4 ≤ θ / 4 := by linarith
          _ ≤ θ / Real.pi := div_le_div_of_nonneg_left hθ_pos.le hpi_pos hpi4.le
      linarith
    linarith
  · have hle := Real.sin_le hθ_half_pos
    linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

lemma two_pow_eight_t_le_inv_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / (10 : ℝ) ^ 20) :
    let t := ⌊4 * (1 / 100 : ℝ) * Real.log (1 / ε)⌋₊
    (2 : ℝ) ^ (8 * t) ≤ 1 / ε := by
  intro t
  have hlog_pos : 0 ≤ Real.log (1 / ε) := by
    apply Real.log_nonneg
    rw [one_le_div hε0]
    have : (1 / (10 : ℝ) ^ 20) ≤ 1 := by norm_num
    linarith
  have ht_le : (t : ℝ) ≤ 4 * (1 / 100 : ℝ) * Real.log (1 / ε) :=
    Nat.floor_le (by positivity)
  have hexp_eq : (2 : ℝ) ^ (8 * t) = Real.exp ((8 * t : ℕ) * Real.log 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) (8 * t), Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hexp_arg : ((8 * t : ℕ) : ℝ) * Real.log 2 ≤ Real.log (1 / ε) := by
    push_cast
    have hl2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc 8 * (t : ℝ) * Real.log 2
        ≤ 8 * (4 * (1 / 100 : ℝ) * Real.log (1 / ε)) * 1 := by
            have h8t : 8 * (t : ℝ) ≤ 8 * (4 * (1 / 100 : ℝ) * Real.log (1 / ε)) := by linarith
            calc 8 * (t : ℝ) * Real.log 2
                ≤ 8 * (4 * (1 / 100 : ℝ) * Real.log (1 / ε)) * Real.log 2 :=
                    mul_le_mul_of_nonneg_right h8t hl2_nn
              _ ≤ 8 * (4 * (1 / 100 : ℝ) * Real.log (1 / ε)) * 1 :=
                    mul_le_mul_of_nonneg_left log_two_lt_one.le (by positivity)
      _ ≤ Real.log (1 / ε) := by linarith
  have h1 : Real.exp ((8 * t : ℕ) * Real.log 2) ≤ Real.exp (Real.log (1 / ε)) :=
    Real.exp_le_exp.mpr hexp_arg
  rw [Real.exp_log (one_div_pos.mpr hε0)] at h1
  exact le_trans (le_of_eq hexp_eq) h1

lemma final_contradiction_ineq {ε : ℝ} {t : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1 / (10 : ℝ) ^ 20)
    (h2t : (2 : ℝ) ^ (8 * t) ≤ 1 / ε)
    (hbound : 1 ≤ 6656 * Real.sqrt ε * (2 : ℝ) ^ (2 * t)) : False := by
  have hpos : 0 ≤ 6656 * Real.sqrt ε * (2 : ℝ) ^ (2 * t) := by positivity
  have hpow4 : (1 : ℝ) ≤ (6656 * Real.sqrt ε * (2 : ℝ) ^ (2 * t)) ^ 4 := by
    calc (1 : ℝ) = 1 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hbound 4
  have halg : (6656 * Real.sqrt ε * (2 : ℝ) ^ (2 * t)) ^ 4 =
      (6656 : ℝ) ^ 4 * ε ^ 2 * (2 : ℝ) ^ (8 * t) := by
    have hsq : (Real.sqrt ε) ^ 4 = ε ^ 2 := by
      calc (Real.sqrt ε) ^ 4 = ((Real.sqrt ε) ^ 2) ^ 2 := by ring
        _ = ε ^ 2 := by rw [Real.sq_sqrt hε0.le]
    have hpow2 : ((2 : ℝ) ^ (2 * t)) ^ 4 = (2 : ℝ) ^ (8 * t) := by
      rw [← pow_mul]
      congr 1
      ring
    calc (6656 * Real.sqrt ε * (2 : ℝ) ^ (2 * t)) ^ 4
        = (6656 : ℝ) ^ 4 * (Real.sqrt ε) ^ 4 * ((2 : ℝ) ^ (2 * t)) ^ 4 := by ring
      _ = (6656 : ℝ) ^ 4 * ε ^ 2 * (2 : ℝ) ^ (8 * t) := by rw [hsq, hpow2]
  rw [halg] at hpow4
  have hle : (6656 : ℝ) ^ 4 * ε ^ 2 * (2 : ℝ) ^ (8 * t) ≤ (6656 : ℝ) ^ 4 * ε ^ 2 * (1 / ε) :=
    mul_le_mul_of_nonneg_left h2t (by positivity)
  have hcancel : (6656 : ℝ) ^ 4 * ε ^ 2 * (1 / ε) = (6656 : ℝ) ^ 4 * ε := by
    field_simp
  have hlt1 : (6656 : ℝ) ^ 4 * ε < 1 := by
    have h6656 : (6656 : ℝ) ^ 4 < (10 : ℝ) ^ 20 := by norm_num
    nlinarith
  linarith

lemma list_map_filter_add {α M : Type*} [AddCommMonoid M]
    (L : List α) (p : α → Bool) (f : α → M) :
    ((L.filter p).map f).sum + ((L.filter fun a => !p a).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      cases hp : p hd <;> simp [hp, ← ih] <;> abel

lemma list_sum_posSemidef {ι : Type*} [Fintype ι]
    (L : List (Matrix ι ι ℂ)) (hL : ∀ M ∈ L, M.PosSemidef) :
    L.sum.PosSemidef := by
  induction L with
  | nil => simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
  | cons hd tl ih =>
      rw [List.sum_cons]
      exact (hL hd (by simp)).add (ih fun M hM => hL M (by simp [hM]))

lemma finset_sum_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : κ → Matrix ι ι ℂ) (hf : ∀ k, (f k).PosSemidef) :
    (∑ k, f k).PosSemidef := by
  refine Finset.sum_induction f Matrix.PosSemidef (fun _ _ ha hb => ha.add hb)
    (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef) (fun k _ => hf k)

lemma matrix_mul_list_sum_trace {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (L : List α) (f : α → Matrix ι ι ℂ) :
    (T * (L.map f).sum).trace = (L.map fun a => (T * f a).trace).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.trace_add, ih]

lemma finset_sum_list_map_sum {α β M : Type*} [Fintype β] [AddCommMonoid M]
    (L : List α) (f : α → β → M) :
    ∑ b : β, (L.map fun a => f a b).sum = (L.map fun a => ∑ b : β, f a b).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [Finset.sum_add_distrib, ih]

lemma list_sum_trace_re_eq_re {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List α) (f : α → Matrix ι ι ℂ) :
    (L.map fun a => (f a).trace.re).sum = ((L.map fun a => (f a).trace).sum).re := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [ih]

lemma list_flatMap_finset_sum {α β : Type*} [Fintype β] [DecidableEq β]
    (L : List α) (f : α → β → ℝ) :
    ((L.flatMap fun a => (Finset.univ : Finset β).toList.map fun b => (a, b)).map
      fun p => f p.1 p.2).sum =
      ∑ b : β, (L.map fun a => f a b).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
        List.map_cons, List.sum_cons, ih]
      have hfin : (List.map ((fun p : α × β => f p.1 p.2) ∘ fun b => (hd, b))
          (Finset.univ : Finset β).toList).sum = ∑ b : β, f hd b := by
        have h1 : List.map ((fun p : α × β => f p.1 p.2) ∘ fun b => (hd, b))
            (Finset.univ : Finset β).toList =
            (Finset.univ : Finset β).toList.map (fun b => f hd b) := rfl
        rw [h1, ← List.sum_toFinset _ (Finset.nodup_toList _)]
        simp
      rw [hfin, Finset.sum_add_distrib]

lemma appendZeroDM_posSemidef {a : ℕ} {ρ : Matrix (Qubits 1) (Qubits 1) ℂ}
    (hρ : ρ.PosSemidef) :
    (appendZeroDM a ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext x y
    dsimp [appendZeroDM, Matrix.conjTranspose_apply]
    split_ifs with h1 h2 h2
    · exact congrFun (congrFun hρ.isHermitian.eq _) _
    · exfalso; exact h2 ⟨h1.2, h1.1⟩
    · exfalso; exact h1 ⟨h2.2, h2.1⟩
    · simp
  · intro v
    let e : Qubits 1 × Qubits a ≃ Qubits (1 + a) :=
      { toFun := fun p => Fin.append p.1 p.2
        invFun := fun x => (fun i => x (Fin.castAdd a i), fun l => x (Fin.natAdd 1 l))
        left_inv := fun ⟨u, w⟩ => Prod.ext (funext fun i => by simp [Fin.append_left])
          (funext fun l => by simp [Fin.append_right])
        right_inv := fun x => by
          ext i
          dsimp only
          by_cases hi : i.val < 1
          · have hi0 : i = Fin.castAdd a ⟨i.val, hi⟩ := Fin.ext rfl
            rw [hi0, Fin.append_left]
          · let l : Fin a := ⟨i.val - 1, by omega⟩
            have hil : i = Fin.natAdd 1 l := Fin.ext (by simp [l]; omega)
            rw [hil, Fin.append_right] }
    let v₀ : Qubits 1 → ℂ := fun x1 => v (Fin.append x1 (fun _ => false))
    have hquad : star v ⬝ᵥ (appendZeroDM a ρ).mulVec v = star v₀ ⬝ᵥ ρ.mulVec v₀ := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (fun _ => false)]
      · refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single (fun _ => false)]
        · refine Finset.sum_congr rfl fun y1 _ => ?_
          dsimp [appendZeroDM, e, v₀]
          have hfx : ∀ l : Fin a, (Fin.append x1 (fun _ => false)) (Fin.natAdd 1 l) = false :=
            fun l => by simp [Fin.append_right]
          have hfy : ∀ l : Fin a, (Fin.append y1 (fun _ => false)) (Fin.natAdd 1 l) = false :=
            fun l => by simp [Fin.append_right]
          rw [if_pos ⟨hfx, hfy⟩]
          have hx1eq : (fun i => (Fin.append x1 (fun _ => false)) (Fin.castAdd a i)) = x1 :=
            funext fun i => by simp [Fin.append_left]
          have hy1eq : (fun i => (Fin.append y1 (fun _ => false)) (Fin.castAdd a i)) = y1 :=
            funext fun i => by simp [Fin.append_left]
          rw [hx1eq, hy1eq]
        · intro y2 _ hy2
          refine Finset.sum_eq_zero fun y1 _ => ?_
          have hnot : ¬ ∀ l : Fin a, (e (y1, y2)) (Fin.natAdd 1 l) = false := by
            intro hall; apply hy2; ext l; simpa [e, Fin.append_right] using hall l
          dsimp [appendZeroDM]
          rw [if_neg (fun h => hnot h.2), zero_mul, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x2 _ hx2
        refine Finset.sum_eq_zero fun x1 _ => ?_
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun y2 _ => ?_
        have hnot : ¬ ∀ l : Fin a, (e (x1, x2)) (Fin.natAdd 1 l) = false := by
          intro hall; apply hx2; ext l; simpa [e, Fin.append_right] using hall l
        dsimp [appendZeroDM]
        rw [if_neg (fun h => hnot h.1), zero_mul, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hquad]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 v₀

lemma appendZeroDM_trace {a : ℕ} (ρ : Matrix (Qubits 1) (Qubits 1) ℂ) :
    (appendZeroDM a ρ).trace = ρ.trace := by
  let e : Qubits 1 × Qubits a ≃ Qubits (1 + a) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun x => (fun i => x (Fin.castAdd a i), fun l => x (Fin.natAdd 1 l))
      left_inv := fun ⟨u, w⟩ => Prod.ext (funext fun i => by simp [Fin.append_left])
        (funext fun l => by simp [Fin.append_right])
      right_inv := fun x => by
        ext i
        dsimp only
        by_cases hi : i.val < 1
        · have hi0 : i = Fin.castAdd a ⟨i.val, hi⟩ := Fin.ext rfl
          rw [hi0, Fin.append_left]
        · let l : Fin a := ⟨i.val - 1, by omega⟩
          have hil : i = Fin.natAdd 1 l := Fin.ext (by simp [l]; omega)
          rw [hil, Fin.append_right] }
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single (fun _ => false)]
  · refine Finset.sum_congr rfl fun x1 _ => ?_
    dsimp [appendZeroDM, e]
    have hfx : ∀ l : Fin a, (Fin.append x1 (fun _ => false)) (Fin.natAdd 1 l) = false :=
      fun l => by simp [Fin.append_right]
    rw [if_pos ⟨hfx, hfx⟩]
    have hx1eq : (fun i => (Fin.append x1 (fun _ => false)) (Fin.castAdd a i)) = x1 :=
      funext fun i => by simp [Fin.append_left]
    rw [hx1eq]
  · intro x2 _ hx2
    refine Finset.sum_eq_zero fun x1 _ => ?_
    have hnot : ¬ ∀ l : Fin a, (e (x1, x2)) (Fin.natAdd 1 l) = false := by
      intro hall; apply hx2; ext l; simpa [e, Fin.append_right] using hall l
    dsimp [appendZeroDM]
    rw [if_neg (fun h => hnot h.1)]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma rot1_mul_conjTranspose_self (θ : ℝ) : rot1 θ * (rot1 θ)ᴴ = 1 :=
  (gate_ofMatrix1_unitary (rot_conjTranspose_mul_self θ) (rot_mul_conjTranspose_self θ)).2

lemma rot1_conjTranspose_mul_self (θ : ℝ) : (rot1 θ)ᴴ * rot1 θ = 1 :=
  (gate_ofMatrix1_unitary (rot_conjTranspose_mul_self θ) (rot_mul_conjTranspose_self θ)).1

lemma choiTestOp_half_one :
    choiTestOp ((1 / 2 : ℂ) • (1 : Matrix (Qubits 1) (Qubits 1) ℂ)) = 1 := by
  ext ⟨r₁, x₁⟩ ⟨r₂, x₂⟩
  dsimp [choiTestOp]
  simp only [Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply,
    Matrix.submatrix_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hr : r₁ = r₂
  · subst hr
    by_cases hx : x₁ = x₂ <;> simp [hx]
  · have hne : equivFin2Qubit1 r₂ ≠ equivFin2Qubit1 r₁ :=
      fun h => hr (equivFin2Qubit1.injective h).symm
    simp [hr, hne]

lemma kronecker_one_mulVec_phiPlusVec (M : Matrix (Qubits 1) (Qubits 1) ℂ)
    (r : Fin 2) (x : Qubits 1) :
    ((Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ) M).mulVec phiPlusVec)
      (r, x) = M x (equivFin2Qubit1 r) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  dsimp [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single (equivFin2Qubit1 r)]
    · simp [phiPlusVec, equivFin2Qubit1, fin2ToQubit1]
    · intro y _ hy
      have hne : decide (r = 1) ≠ y 0 := by
        intro h; apply hy; ext i; fin_cases i; exact h.symm
      simp [phiPlusVec, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro r' _ hr'
    exact Finset.sum_eq_zero fun y _ => by
      dsimp only
      rw [Matrix.one_apply_ne hr'.symm, zero_mul, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ r) hm

lemma vecMulVec_trace_mul_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ u : ι → ℂ) :
    (Matrix.vecMulVec ψ (star ψ) * Matrix.vecMulVec u (star u)).trace.re = ‖star ψ ⬝ᵥ u‖ ^ 2 := by
  have htr : (Matrix.vecMulVec ψ (star ψ) * Matrix.vecMulVec u (star u)).trace =
      (star ψ ⬝ᵥ u) * star (star ψ ⬝ᵥ u) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, dotProduct, star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul, star_star]
    ring
  rw [htr, complex_mul_star_self, Complex.ofReal_re]

lemma vecMulVec_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) :
    (Matrix.vecMulVec u (star u)).trace.re = ∑ i, ‖u i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hre : (∑ i, u i * star (u i)) = ∑ i, ((‖u i‖ ^ 2 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun i _ => complex_mul_star_self (u i)
  rw [hre, Complex.re_sum]
  simp only [Complex.ofReal_re]

lemma vecMulVec_mul_self_of_norm_sq_one {ι : Type*} [Fintype ι] {ψ : ι → ℂ}
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) :
    Matrix.vecMulVec ψ (star ψ) * Matrix.vecMulVec ψ (star ψ) = Matrix.vecMulVec ψ (star ψ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hsum1 : (∑ i, ψ i * star (ψ i)) = 1 := by
    have hre : (∑ i, ψ i * star (ψ i)) = ∑ i, ((‖ψ i‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ => complex_mul_star_self (ψ i)
    rw [hre, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  calc ∑ z, (ψ x * star (ψ z)) * (ψ z * star (ψ y))
      = ψ x * (∑ z, ψ z * star (ψ z)) * star (ψ y) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => by ring
    _ = ψ x * star (ψ y) := by rw [hsum1, mul_one]

lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

lemma evalOmega_sub_tuple (z₁ z₀ : ℤ × ℤ × ℤ × ℤ) :
    evalOmega (z₁.1 - z₀.1, z₁.2.1 - z₀.2.1, z₁.2.2.1 - z₀.2.2.1, z₁.2.2.2 - z₀.2.2.2) =
      evalOmega z₁ - evalOmega z₀ := by
  dsimp [evalOmega]
  push_cast
  ring

lemma norm_evalOmega_le_four_mul (z : ℤ × ℤ × ℤ × ℤ) {B : ℝ} (hB : 0 ≤ B)
    (h1 : |(z.1 : ℝ)| ≤ B) (h2 : |(z.2.1 : ℝ)| ≤ B)
    (h3 : |(z.2.2.1 : ℝ)| ≤ B) (h4 : |(z.2.2.2 : ℝ)| ≤ B) :
    ‖evalOmega z‖ ≤ 4 * B := by
  have homega1 : ‖omega‖ = 1 := by
    dsimp [omega]
    rw [show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hz0 : ‖(z.1 : ℂ)‖ ≤ B := by
    rwa [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hz1 : ‖(z.2.1 : ℂ)‖ ≤ B := by
    rwa [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hz2 : ‖(z.2.2.1 : ℂ)‖ ≤ B := by
    rwa [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hz3 : ‖(z.2.2.2 : ℂ)‖ ≤ B := by
    rwa [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have ht1 := norm_add_le ((z.1 : ℂ) + (z.2.1 : ℂ) * omega + (z.2.2.1 : ℂ) * omega ^ 2)
    ((z.2.2.2 : ℂ) * omega ^ 3)
  have ht2 := norm_add_le ((z.1 : ℂ) + (z.2.1 : ℂ) * omega) ((z.2.2.1 : ℂ) * omega ^ 2)
  have ht3 := norm_add_le (z.1 : ℂ) ((z.2.1 : ℂ) * omega)
  have hn1 : ‖(z.2.1 : ℂ) * omega‖ = ‖(z.2.1 : ℂ)‖ := by simp [norm_mul, homega1]
  have hn2 : ‖(z.2.2.1 : ℂ) * omega ^ 2‖ = ‖(z.2.2.1 : ℂ)‖ := by simp [norm_mul, norm_pow, homega1]
  have hn3 : ‖(z.2.2.2 : ℂ) * omega ^ 3‖ = ‖(z.2.2.2 : ℂ)‖ := by simp [norm_mul, norm_pow, homega1]
  dsimp [evalOmega]
  linarith [ht1, ht2, ht3, hn1, hn2, hn3]

open Classical in
theorem prop15_contradiction :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ j : ℕ, 1 ≤ j ∧ ∀ (a : ℕ) (A : AdaptiveCircuit CliffordTS (1 + a)),
          DiamondClose A.dataChannelRef (rotCircuit (Real.pi / 2 ^ j)).channelRef (2 * ε) →
            ∀ ρ : Matrix (Qubits 1) (Qubits 1) ℂ, WildeQIT.IsDensityOperator ρ →
              c * Real.log (1 / ε) ≤ A.expectedCountIn {tGate} (appendZeroDM a ρ) := by
  refine ⟨(1 / 100 : ℝ), by norm_num, (1 / (10 : ℝ) ^ 20), by norm_num, ?_⟩
  intro ε hε0 hε1
  obtain ⟨j, hj1, hθ_lo, hθ_hi⟩ := choose_j_bounds hε0 hε1
  refine ⟨j, hj1, ?_⟩
  intro a A hDC ρ hρ
  let θ : ℝ := Real.pi / (2 : ℝ) ^ j
  have hθ_eq : Real.pi / 2 ^ j = θ := rfl
  rw [hθ_eq] at hDC
  by_contra hlt
  push Not at hlt
  obtain ⟨specs, hspecs_map, hspecs_rep⟩ := kraus_choi_vec_z_omega_rep A
  have hspecs_fst : specs.map Prod.fst = A.krausList := by
    have h1 : (specs.map fun s => (s.1, s.2.1)).map Prod.fst = specs.map Prod.fst := by
      rw [List.map_map]; rfl
    rw [← h1, hspecs_map, krausWithTCount_map_fst]
  let t : ℕ := ⌊4 * (1 / 100 : ℝ) * Real.log (1 / ε)⌋₊
  let specsLe := specs.filter fun s => decide (s.2.1 ≤ t)
  let specsGt := specs.filter fun s => !decide (s.2.1 ≤ t)
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_lt : Real.sqrt ε < 1 / (10 : ℝ) ^ 10 := by
    have h1 : ε < (1 / (10 : ℝ) ^ 10) ^ 2 := by
      calc ε < 1 / (10 : ℝ) ^ 20 := hε1
        _ = (1 / (10 : ℝ) ^ 10) ^ 2 := by norm_num
    exact Real.sqrt_lt' (by norm_num) |>.mpr h1
  have hlog_pos : 0 < Real.log (1 / ε) := by
    apply Real.log_pos
    rw [one_lt_div hε0]
    have h2 : (1 / (10 : ℝ) ^ 20) < 1 := by norm_num
    linarith
  have happ_psd : (appendZeroDM a ρ).PosSemidef := appendZeroDM_posSemidef hρ.1
  have happ_tr : (appendZeroDM a ρ).trace = 1 := by
    rw [appendZeroDM_trace, hρ.2]
  have hterm_nn : ∀ K : Matrix (Qubits (1 + a)) (Qubits (1 + a)) ℂ,
      0 ≤ (K * appendZeroDM a ρ * Kᴴ).trace.re := by
    intro K
    have hpsd : (K * appendZeroDM a ρ * Kᴴ).PosSemidef := happ_psd.mul_mul_conjTranspose_same K
    have htr := hpsd.trace_nonneg
    rw [Complex.nonneg_iff] at htr
    exact htr.1
  let sumLe : ℝ := (specsLe.map fun s => (s.1 * appendZeroDM a ρ * s.1ᴴ).trace.re).sum
  let sumGt : ℝ := (specsGt.map fun s => (s.1 * appendZeroDM a ρ * s.1ᴴ).trace.re).sum
  have hsum_add : sumLe + sumGt = 1 := by
    have hflt := list_map_filter_add specs (fun s => decide (s.2.1 ≤ t))
      (fun s => (s.1 * appendZeroDM a ρ * s.1ᴴ).trace.re)
    have htotC : (specs.map fun s => (s.1 * appendZeroDM a ρ * s.1ᴴ).trace).sum = 1 := by
      have h1 : (specs.map fun s => (s.1 * appendZeroDM a ρ * s.1ᴴ).trace).sum =
          (A.krausList.map fun K => (K * appendZeroDM a ρ * Kᴴ).trace).sum := by
        rw [← hspecs_fst, List.map_map]; rfl
      rw [h1, list_kraus_trace_sum, krausList_sum_conj_mul (fun g hg => (cliffordTS_unitary g hg).1) A,
        Matrix.one_mul, happ_tr]
    have htot : (specs.map fun s => (s.1 * appendZeroDM a ρ * s.1ᴴ).trace.re).sum = 1 := by
      rw [list_sum_trace_re_eq_re, htotC]; simp
    linarith
  have hsumGt_nn : 0 ≤ sumGt := by
    dsimp [sumGt]
    clear hsum_add
    induction specsGt with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (hterm_nn hd.1) ih
  have hmarkov_le : (4 * (1 / 100 : ℝ) * Real.log (1 / ε)) * sumGt ≤
      A.expectedCountIn {tGate} (appendZeroDM a ρ) := by
    have hexp_eq : A.expectedCountIn {tGate} (appendZeroDM a ρ) =
        (specs.map fun s => (s.2.1 : ℝ) * (s.1 * appendZeroDM a ρ * s.1ᴴ).trace.re).sum := by
      rw [expectedCountIn_eq_sum_krausWithTCount, ← hspecs_map, List.map_map]
      rfl
    have hsplit_exp := list_map_filter_add specs (fun s => decide (s.2.1 ≤ t))
      (fun s => (s.2.1 : ℝ) * (s.1 * appendZeroDM a ρ * s.1ᴴ).trace.re)
    have hle_nn : 0 ≤ (specsLe.map fun s => (s.2.1 : ℝ) * (s.1 * appendZeroDM a ρ * s.1ᴴ).trace.re).sum := by
      clear hsplit_exp hsum_add hsumGt_nn
      induction specsLe with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hterm_nn hd.1)) ih
    have hgt_bound : (4 * (1 / 100 : ℝ) * Real.log (1 / ε)) * sumGt ≤
        (specsGt.map fun s => (s.2.1 : ℝ) * (s.1 * appendZeroDM a ρ * s.1ᴴ).trace.re).sum := by
      dsimp [sumGt]
      rw [← list_map_const_mul_sum]
      refine list_map_sum_le_list_map_sum specsGt _ _ fun s hs => ?_
      have hnot : ¬ s.2.1 ≤ t := by
        have hm := (List.mem_filter.mp hs).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hm
        exact hm
      have ht_lt : 4 * (1 / 100 : ℝ) * Real.log (1 / ε) < (t : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hs_ge : (t : ℝ) + 1 ≤ (s.2.1 : ℝ) := by
        exact_mod_cast (by omega : t + 1 ≤ s.2.1)
      exact mul_le_mul_of_nonneg_right (ht_lt.le.trans hs_ge) (hterm_nn s.1)
    linarith
  have hsumGt_lt : sumGt < 1 / 4 := by
    have hmul : (4 * sumGt) * ((1 / 100 : ℝ) * Real.log (1 / ε)) <
        1 * ((1 / 100 : ℝ) * Real.log (1 / ε)) := by
      have halg : (4 * sumGt) * ((1 / 100 : ℝ) * Real.log (1 / ε)) =
          (4 * (1 / 100 : ℝ) * Real.log (1 / ε)) * sumGt := by ring
      rw [halg]
      linarith [hmarkov_le, hlt]
    have hc_pos : 0 < (1 / 100 : ℝ) * Real.log (1 / ε) := by positivity
    have h4 : 4 * sumGt < 1 := lt_of_mul_lt_mul_right hmul hc_pos.le
    linarith
  have hsumLe_gt : 3 / 4 < sumLe := by linarith
  let krausMat (s : Matrix (Qubits (1 + a)) (Qubits (1 + a)) ℂ × ℕ × QuadTemplate ((1 + a) + 1))
      (j_anc : Qubits a) : Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ :=
    (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (AdaptiveCircuit.ancillaCompress s.1 j_anc)) * phiPlusMat *
      (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (AdaptiveCircuit.ancillaCompress s.1 j_anc))ᴴ
  have hkrausMat_psd : ∀ s j_anc, (krausMat s j_anc).PosSemidef := fun s j_anc =>
    isDensityOperator_phiPlusMat.1.mul_mul_conjTranspose_same _
  let D_mat : Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ := A.dataChannelRef 2 phiPlusMat
  let A_mat : Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ :=
    ∑ j_anc : Qubits a, (specsLe.map fun s => krausMat s j_anc).sum
  let B_mat : Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ :=
    ∑ j_anc : Qubits a, (specsGt.map fun s => krausMat s j_anc).sum
  have hD_split : D_mat = A_mat + B_mat := by
    dsimp [D_mat, A_mat, B_mat, AdaptiveCircuit.dataChannelRef]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j_anc _ => ?_
    have h1 : (A.krausList.map fun K =>
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (AdaptiveCircuit.ancillaCompress K j_anc)) * phiPlusMat *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (AdaptiveCircuit.ancillaCompress K j_anc))ᴴ).sum =
        (specs.map fun s => krausMat s j_anc).sum := by
      rw [← hspecs_fst, List.map_map]; rfl
    rw [h1, ← list_map_filter_add specs (fun s => decide (s.2.1 ≤ t)) (fun s => krausMat s j_anc)]
  have hA_psd : A_mat.PosSemidef :=
    finset_sum_posSemidef _ fun j_anc => list_sum_posSemidef _ fun M hM => by
      rcases List.mem_map.mp hM with ⟨s, _, rfl⟩
      exact hkrausMat_psd s j_anc
  have hB_psd : B_mat.PosSemidef :=
    finset_sum_posSemidef _ fun j_anc => list_sum_posSemidef _ fun M hM => by
      rcases List.mem_map.mp hM with ⟨s, _, rfl⟩
      exact hkrausMat_psd s j_anc
  have hD_psd : D_mat.PosSemidef := by
    rw [hD_split]; exact hA_psd.add hB_psd
  let ψ_U : (Fin 2 × Qubits 1) → ℂ :=
    (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ) (rot1 θ)).mulVec
      phiPlusVec
  let Pproj : Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ := Matrix.vecMulVec ψ_U (star ψ_U)
  let Q : Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ := 1 - Pproj
  have hPproj_psd : Pproj.PosSemidef := posSemidef_vecMulVec_self ψ_U
  have hrot_ref : (rotCircuit θ).channelRef 2 phiPlusMat = Pproj :=
    rotCircuit_channelRef_phiPlusMat θ
  have hchoi_rot : ∀ σ : Matrix (Qubits 1) (Qubits 1) ℂ,
      (choiTestOp σ * Pproj).trace = σ.trace := by
    intro σ
    have hp : Pproj = (Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (rot1 θ)) * phiPlusMat *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
          (1 : Matrix (Fin 2) (Fin 2) ℂ) (rot1 θ))ᴴ := by
      dsimp [phiPlusMat, Pproj, ψ_U]
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
      congr 1
      ext p
      simp [Matrix.vecMul, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, mul_comm]
    rw [hp, choiTestOp_trace_kraus, Matrix.mul_assoc (rot1 θ) σ (rot1 θ)ᴴ,
      Matrix.trace_mul_comm (rot1 θ) _, Matrix.mul_assoc σ (rot1 θ)ᴴ (rot1 θ),
      rot1_conjTranspose_mul_self, Matrix.mul_one]
  have hPproj_tr : Pproj.trace = 1 := by
    have h1 := hchoi_rot ((1 / 2 : ℂ) • (1 : Matrix (Qubits 1) (Qubits 1) ℂ))
    rw [choiTestOp_half_one, Matrix.one_mul] at h1
    rw [h1, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    norm_num
  have hPproj_tr_re : Pproj.trace.re = 1 := by rw [hPproj_tr]; simp
  have hψU_norm : ∑ p : Fin 2 × Qubits 1, ‖ψ_U p‖ ^ 2 = 1 := by
    have h := vecMulVec_trace_re ψ_U
    change Pproj.trace.re = _ at h
    rw [hPproj_tr_re] at h
    exact h.symm
  have hPproj_sq : Pproj * Pproj = Pproj := vecMulVec_mul_self_of_norm_sq_one hψU_norm
  have hQ_psd : Q.PosSemidef := by
    simpa [Q, hPproj_tr_re] using psd_le_trace_smul_one hPproj_psd
  have hQ_le_one : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ) - Q = Pproj := by
    dsimp [Q]
    simp
  have hQ_Pproj : Q * Pproj = 0 := by
    dsimp [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, hPproj_sq, sub_self]
  have hchoi_A_list : ∀ σ : Matrix (Qubits 1) (Qubits 1) ℂ,
      (choiTestOp σ * A_mat).trace =
        (specsLe.map fun s => (s.1 * appendZeroDM a σ * s.1ᴴ).trace).sum := by
    intro σ
    dsimp [A_mat]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    have hstep : ∀ j_anc : Qubits a,
        (choiTestOp σ * (specsLe.map fun s => krausMat s j_anc).sum).trace =
          (specsLe.map fun s => (AdaptiveCircuit.ancillaCompress s.1 j_anc * σ *
            (AdaptiveCircuit.ancillaCompress s.1 j_anc)ᴴ).trace).sum := by
      intro j_anc
      rw [matrix_mul_list_sum_trace]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      dsimp [krausMat]
      exact choiTestOp_trace_kraus
    simp_rw [hstep, finset_sum_list_map_sum]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    exact (ancillaChannel_trace_identity s.1 σ).symm
  have hchoi_D_half : D_mat.trace = 1 := by
    let ρ_half : Matrix (Qubits 1) (Qubits 1) ℂ := (1 / 2 : ℂ) • 1
    have hD1 : D_mat.trace = (choiTestOp ρ_half * D_mat).trace := by
      rw [choiTestOp_half_one, Matrix.one_mul]
    rw [hD1]
    dsimp [D_mat, AdaptiveCircuit.dataChannelRef]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    have hstep : ∀ j_anc : Qubits a,
        (choiTestOp ρ_half * (A.krausList.map fun K =>
          (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ)
            (AdaptiveCircuit.ancillaCompress K j_anc)) * phiPlusMat *
          (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ)
            (AdaptiveCircuit.ancillaCompress K j_anc))ᴴ).sum).trace =
          (A.krausList.map fun K => (AdaptiveCircuit.ancillaCompress K j_anc * ρ_half *
            (AdaptiveCircuit.ancillaCompress K j_anc)ᴴ).trace).sum := by
      intro j_anc
      rw [matrix_mul_list_sum_trace]
      congr 1
      refine List.map_congr_left fun K _ => choiTestOp_trace_kraus
    simp_rw [hstep, finset_sum_list_map_sum]
    have hanc : (A.krausList.map fun K => ∑ j_anc : Qubits a,
        (AdaptiveCircuit.ancillaCompress K j_anc * ρ_half *
          (AdaptiveCircuit.ancillaCompress K j_anc)ᴴ).trace).sum =
        (A.krausList.map fun K => (K * appendZeroDM a ρ_half * Kᴴ).trace).sum := by
      congr 1
      refine List.map_congr_left fun K _ => (ancillaChannel_trace_identity K ρ_half).symm
    rw [hanc, list_kraus_trace_sum, krausList_sum_conj_mul (fun g hg => (cliffordTS_unitary g hg).1) A,
      Matrix.one_mul, appendZeroDM_trace]
    dsimp [ρ_half]
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    norm_num
  have hQ_A_le : (Q * A_mat).trace.re ≤ 2 * ε := by
    have htd : WildeQIT.traceNorm (D_mat - Pproj) ≤ 2 * ε := by
      have h := hDC 2 phiPlusMat isDensityOperator_phiPlusMat
      simpa [WildeQIT.traceDist, D_mat, hrot_ref] using h
    have hQtc : (((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ) - Q).PosSemidef := by
      rw [hQ_le_one]; exact hPproj_psd
    have hDP_herm : (D_mat - Pproj).IsHermitian :=
      hD_psd.isHermitian.sub hPproj_psd.isHermitian
    have habs := trace_re_abs_le_of_le_smul_one (by norm_num : (0 : ℝ) ≤ 1) hQ_psd hQtc hDP_herm
    have hQDP : (Q * (D_mat - Pproj)).trace = (Q * D_mat).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub, hQ_Pproj, Matrix.trace_zero, sub_zero]
    have hQD_le : (Q * D_mat).trace.re ≤ 2 * ε := by
      rw [← hQDP]
      exact (le_abs_self _).trans (habs.trans (by simpa using htd))
    have hQD_split : (Q * D_mat).trace.re = (Q * A_mat).trace.re + (Q * B_mat).trace.re := by
      rw [hD_split, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have hQB_nn : 0 ≤ (Q * B_mat).trace.re := psd_trace_mul_nonneg hQ_psd hB_psd
    linarith
  let q : ℝ := (Pproj * A_mat).trace.re
  have hq_nn : 0 ≤ q := psd_trace_mul_nonneg hPproj_psd hA_psd
  have hq_le1 : q ≤ 1 := by
    have hQA_nn : 0 ≤ (Q * A_mat).trace.re := psd_trace_mul_nonneg hQ_psd hA_psd
    have hP_add_Q : q + (Q * A_mat).trace.re = A_mat.trace.re := by
      dsimp [q, Q]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
      ring
    have hA_le1 : A_mat.trace.re ≤ 1 := by
      have hB_tr_nn : 0 ≤ B_mat.trace.re := by
        have h := hB_psd.trace_nonneg
        rw [Complex.nonneg_iff] at h
        exact h.1
      have hD_re : D_mat.trace.re = A_mat.trace.re + B_mat.trace.re := by
        rw [hD_split, Matrix.trace_add, Complex.add_re]
      have hD1 : D_mat.trace.re = 1 := by rw [hchoi_D_half]; simp
      linarith
    linarith
  have hfrob := frob_sub_proj_le hA_psd hψU_norm (by linarith : 0 ≤ 2 * ε) hQ_A_le
  have hfrob_sq : ((A_mat - (q : ℂ) • Pproj) * (A_mat - (q : ℂ) • Pproj)).trace.re ≤
      ((5 / 2 : ℝ) * Real.sqrt ε) ^ 2 := by
    have hq2 : 2 * q * (2 * ε) ≤ 2 * 1 * (2 * ε) :=
      mul_le_mul_of_nonneg_right (by linarith [hq_le1]) (by positivity)
    have h1 : 2 * q * (2 * ε) + (2 * ε) ^ 2 ≤ 4 * ε + 4 * ε ^ 2 := by linarith
    have h2 : 4 * ε ^ 2 ≤ ε := by
      have hε_le : 4 * ε ≤ 1 := by linarith
      calc 4 * ε ^ 2 = (4 * ε) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hε_le hε0.le
        _ = ε := one_mul ε
    have h3 : ((5 / 2 : ℝ) * Real.sqrt ε) ^ 2 = (25 / 4 : ℝ) * ε := by
      rw [mul_pow, Real.sq_sqrt hε0.le]
      ring
    linarith
  have hdiff_herm : (A_mat - (q : ℂ) • Pproj).IsHermitian := by
    refine hA_psd.isHermitian.sub ?_
    exact (hPproj_psd.smul (complex_nonneg_ofReal hq_nn)).isHermitian
  have htn_le : WildeQIT.traceNorm (A_mat - (q : ℂ) • Pproj) ≤ 5 * Real.sqrt ε := by
    have h := traceNorm_hermitian_le_sqrt_card_mul_frob (by positivity : 0 ≤ (5 / 2 : ℝ) * Real.sqrt ε)
      hdiff_herm hfrob_sq
    have hcard : Real.sqrt (Fintype.card (Fin 2 × Qubits 1)) = 2 := by
      have hc : Fintype.card (Fin 2 × Qubits 1) = 4 := by decide
      rw [hc]
      norm_num [show (4 : ℝ) = 2 ^ 2 by norm_num]
    rw [hcard] at h
    linarith
  have hchoi_close : |sumLe - q| ≤ 10 * Real.sqrt ε := by
    obtain ⟨hT_psd, hT_le⟩ := choiTestOp_psd_and_le_two hρ
    have habs := trace_re_abs_le_of_le_smul_one (by norm_num : (0 : ℝ) ≤ 2) hT_psd hT_le hdiff_herm
    have htr_diff : (choiTestOp ρ * (A_mat - (q : ℂ) • Pproj)).trace.re = sumLe - q := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        hchoi_rot ρ, hρ.2, mul_one, Complex.sub_re]
      have hA_re : (choiTestOp ρ * A_mat).trace.re = sumLe := by
        rw [hchoi_A_list ρ]
        exact (list_sum_trace_re_eq_re specsLe _).symm
      rw [hA_re]
      simp [Complex.ofReal_re]
    rw [htr_diff] at habs
    linarith
  have hq_half : (1 / 2 : ℝ) ≤ q := by
    have h10sq : 10 * Real.sqrt ε < 1 / 4 := by linarith [hsq_lt]
    linarith [abs_le.mp hchoi_close]
  let pairs := specsLe.flatMap fun s => (Finset.univ : Finset (Qubits a)).toList.map fun j_anc => (s, j_anc)
  let vPair (p : (Matrix (Qubits (1 + a)) (Qubits (1 + a)) ℂ × ℕ × QuadTemplate ((1 + a) + 1)) × Qubits a) :
      (Fin 2 × Qubits 1) → ℂ :=
    (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (AdaptiveCircuit.ancillaCompress p.1.1 p.2)).mulVec phiPlusVec
  let matPair p := Matrix.vecMulVec (vPair p) (star (vPair p))
  have hmatPair_eq : ∀ s j_anc, matPair (s, j_anc) = krausMat s j_anc := by
    intro s j_anc
    dsimp [matPair, vPair, krausMat, phiPlusMat]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    congr 1
    ext p
    simp [Matrix.vecMul, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, mul_comm]
  let massPair p : ℝ := (Pproj * matPair p).trace.re
  let leakPair p : ℝ := (Q * matPair p).trace.re
  have hmass_nn : ∀ p ∈ pairs, 0 ≤ massPair p := fun p _ =>
    psd_trace_mul_nonneg hPproj_psd (posSemidef_vecMulVec_self _)
  have hleak_nn : ∀ p ∈ pairs, 0 ≤ leakPair p := fun p _ =>
    psd_trace_mul_nonneg hQ_psd (posSemidef_vecMulVec_self _)
  have hsum_T : ∀ T : Matrix (Fin 2 × Qubits 1) (Fin 2 × Qubits 1) ℂ,
      (pairs.map fun p => (T * matPair p).trace.re).sum = (T * A_mat).trace.re := by
    intro T
    dsimp [pairs, A_mat]
    rw [list_flatMap_finset_sum specsLe (fun s j_anc => (T * matPair (s, j_anc)).trace.re)]
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j_anc _ => ?_
    have htr_re : ∀ L : List (Matrix (Qubits (1 + a)) (Qubits (1 + a)) ℂ × ℕ × QuadTemplate ((1 + a) + 1)),
        (L.map fun s => (T * matPair (s, j_anc)).trace.re).sum =
          (T * (L.map fun s => krausMat s j_anc).sum).trace.re := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ihtl =>
          simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.trace_add,
            Complex.add_re]
          rw [ihtl, hmatPair_eq]
    exact htr_re specsLe
  obtain ⟨⟨s, j_anc⟩, hp_mem, hmass_pos, hleak_le⟩ :=
    exists_le_mul_of_sum_le pairs massPair leakPair hε0 hmass_nn hleak_nn
      (by rw [hsum_T Pproj]; exact hq_half)
      (by rw [hsum_T Q]; exact hQ_A_le)
  have hs_le_mem : s ∈ specsLe := by
    rcases List.mem_flatMap.mp hp_mem with ⟨s', hs', hj'⟩
    rcases List.mem_map.mp hj' with ⟨j', _, heq⟩
    have hs_eq : s' = s := (Prod.ext_iff.mp heq).1
    rwa [← hs_eq]
  have hs_mem : s ∈ specs := (List.mem_filter.mp hs_le_mem).1
  have hs_t : s.2.1 ≤ t := by
    have hm := (List.mem_filter.mp hs_le_mem).2
    simpa using hm
  let u : (Fin 2 × Qubits 1) → ℂ := vPair (s, j_anc)
  let q0 : Qubits 1 := equivFin2Qubit1 0
  let q1 : Qubits 1 := equivFin2Qubit1 1
  have hψU_val : ∀ r : Fin 2, ∀ x : Qubits 1,
      ψ_U (r, x) = rot1 θ x (equivFin2Qubit1 r) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ :=
    fun r x => kronecker_one_mulVec_phiPlusVec (rot1 θ) r x
  have hψU_00 : ψ_U (0, q0) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [hψU_val]
    dsimp [q0, rot1, rot, equivQubits1Bool, equivFin2Qubit1, fin2ToQubit1]
    simp
  have hψU_01 : ψ_U (0, q1) = 0 := by
    rw [hψU_val]
    dsimp [q1, rot1, rot, equivQubits1Bool, equivFin2Qubit1, fin2ToQubit1]
    simp
  have hψU_10 : ψ_U (1, q0) = 0 := by
    rw [hψU_val]
    dsimp [q0, rot1, rot, equivQubits1Bool, equivFin2Qubit1, fin2ToQubit1]
    simp
  have hψU_11 : ψ_U (1, q1) = Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [hψU_val]
    dsimp [q1, rot1, rot, equivQubits1Bool, equivFin2Qubit1, fin2ToQubit1]
    simp
  let a00 : ℂ := u (0, q0)
  let b11 : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * u (1, q1)
  have hdot : star ψ_U ⬝ᵥ u = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (a00 + b11) := by
    rw [dotProduct, Fintype.sum_prod_type]
    have hsum_q : ∀ f : Qubits 1 → ℂ, ∑ x : Qubits 1, f x = f q0 + f q1 := fun f => by
      rw [← equivFin2Qubit1.sum_comp f, Fin.sum_univ_two]
    simp_rw [hsum_q]
    rw [Fin.sum_univ_two]
    simp only [Pi.star_apply, hψU_00, hψU_01, hψU_10, hψU_11, star_zero, zero_mul, add_zero, zero_add]
    have hst_sqrt : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
    have hst_exp : star (Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_I]
    rw [star_mul, hst_sqrt, hst_exp]
    dsimp [a00, b11]
    ring
  have hmass_eq : massPair (s, j_anc) = (1 / 2 : ℝ) * ‖a00 + b11‖ ^ 2 := by
    change (Pproj * Matrix.vecMulVec u (star u)).trace.re = _
    rw [vecMulVec_trace_mul_vecMulVec, hdot, norm_mul, mul_pow]
    have hinv_sq : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [hinv_sq]
  let S_norm : ℝ := ∑ rx : Fin 2 × Qubits 1, ‖u rx‖ ^ 2
  have hS_split : S_norm = ‖a00‖ ^ 2 + ‖b11‖ ^ 2 + ‖u (0, q1)‖ ^ 2 + ‖u (1, q0)‖ ^ 2 := by
    have hsum_q : ∀ f : Qubits 1 → ℝ, ∑ x : Qubits 1, f x = f q0 + f q1 := fun f => by
      rw [← equivFin2Qubit1.sum_comp f, Fin.sum_univ_two]
    dsimp [S_norm]
    rw [Fintype.sum_prod_type]
    simp_rw [hsum_q]
    rw [Fin.sum_univ_two]
    have hb_norm : ‖b11‖ = ‖u (1, q1)‖ := by
      dsimp [b11]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hb_norm]
    dsimp [a00]
    ring
  have hleak_eq : leakPair (s, j_anc) =
      (1 / 2 : ℝ) * ‖a00 - b11‖ ^ 2 + ‖u (0, q1)‖ ^ 2 + ‖u (1, q0)‖ ^ 2 := by
    have h1 : leakPair (s, j_anc) = S_norm - massPair (s, j_anc) := by
      change (Q * Matrix.vecMulVec u (star u)).trace.re = _
      dsimp [Q, Pproj, S_norm, massPair, matPair, vPair]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, vecMulVec_trace_re]
    have hpara := parallelogram_law_with_norm ℂ a00 b11
    rw [h1, hS_split, hmass_eq]
    linarith
  have hS_pos : 0 < S_norm := by
    have hnn := hleak_nn (s, j_anc) hp_mem
    have hsub : leakPair (s, j_anc) = S_norm - massPair (s, j_anc) := by
      change (Q * Matrix.vecMulVec u (star u)).trace.re = _
      dsimp [Q, Pproj, S_norm, massPair, matPair, vPair]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, vecMulVec_trace_re]
    linarith
  have hleak_le_S : leakPair (s, j_anc) ≤ (4 * ε) * S_norm := by
    have hsub : leakPair (s, j_anc) = S_norm - massPair (s, j_anc) := by
      change (Q * Matrix.vecMulVec u (star u)).trace.re = _
      dsimp [Q, Pproj, S_norm, massPair, matPair, vPair]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, vecMulVec_trace_re]
    have hnn := hleak_nn (s, j_anc) hp_mem
    have hm_le_S : massPair (s, j_anc) ≤ S_norm := by linarith
    exact hleak_le.trans (mul_le_mul_of_nonneg_left hm_le_S (by positivity))
  have hdiff_sq_S : ‖a00 - b11‖ ^ 2 ≤ 8 * ε * S_norm := by
    have hn1 : 0 ≤ ‖u (0, q1)‖ ^ 2 := sq_nonneg _
    have hn2 : 0 ≤ ‖u (1, q0)‖ ^ 2 := sq_nonneg _
    linarith
  have hoff_sq_S : ‖u (0, q1)‖ ^ 2 + ‖u (1, q0)‖ ^ 2 ≤ 4 * ε * S_norm := by
    have hn : 0 ≤ ‖a00 - b11‖ ^ 2 := sq_nonneg _
    linarith
  have hb_sq_le : ‖b11‖ ^ 2 ≤ 2 * ‖a00‖ ^ 2 + 2 * ‖a00 - b11‖ ^ 2 := by
    have hpara := parallelogram_law_with_norm ℂ a00 (a00 - b11)
    have h0 : 0 ≤ ‖a00 + (a00 - b11)‖ ^ 2 := sq_nonneg _
    have hsub : a00 - (a00 - b11) = b11 := by ring
    rw [hsub] at hpara
    linarith
  have hS_le_4a00 : S_norm ≤ 4 * ‖a00‖ ^ 2 := by
    have h20 : 20 * ε ≤ (1 / 4 : ℝ) := by linarith
    have h1 : S_norm ≤ 3 * ‖a00‖ ^ 2 + 20 * (ε * S_norm) := by
      calc S_norm = ‖a00‖ ^ 2 + ‖b11‖ ^ 2 + (‖u (0, q1)‖ ^ 2 + ‖u (1, q0)‖ ^ 2) := by
            rw [hS_split]; ring
        _ ≤ ‖a00‖ ^ 2 + (2 * ‖a00‖ ^ 2 + 2 * (8 * ε * S_norm)) + 4 * ε * S_norm := by
            linarith [hb_sq_le, hdiff_sq_S, hoff_sq_S]
        _ = 3 * ‖a00‖ ^ 2 + 20 * (ε * S_norm) := by ring
    have h2 : 20 * (ε * S_norm) ≤ (1 / 4 : ℝ) * S_norm := by
      calc 20 * (ε * S_norm) = (20 * ε) * S_norm := by ring
        _ ≤ (1 / 4 : ℝ) * S_norm := mul_le_mul_of_nonneg_right h20 hS_pos.le
    linarith
  have ha00_pos : 0 < ‖a00‖ := by
    have ha2 : 0 < ‖a00‖ ^ 2 := by linarith [hS_pos, hS_le_4a00]
    exact lt_of_le_of_ne (norm_nonneg a00) (Ne.symm fun h0 => by
      rw [h0, zero_pow (by norm_num)] at ha2
      exact lt_irrefl 0 ha2)
  have hrot_diff_eq : ‖u (1, q1) - Complex.exp ((θ : ℂ) * Complex.I) * u (0, q0)‖ = ‖a00 - b11‖ := by
    have hid : u (1, q1) - Complex.exp ((θ : ℂ) * Complex.I) * u (0, q0) =
        -(Complex.exp ((θ : ℂ) * Complex.I) * (a00 - b11)) := by
      dsimp [a00, b11]
      have hexp1 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have hz : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
        rw [hz, Complex.exp_zero]
      calc u (1, q1) - Complex.exp ((θ : ℂ) * Complex.I) * u (0, q0)
          = (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) * u (1, q1) -
              Complex.exp ((θ : ℂ) * Complex.I) * u (0, q0) := by rw [hexp1, one_mul]
        _ = -(Complex.exp ((θ : ℂ) * Complex.I) * (u (0, q0) -
              Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * u (1, q1))) := by ring
    rw [hid, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hrot_diff_le :
      ‖u (1, q1) - Complex.exp ((θ : ℂ) * Complex.I) * u (0, q0)‖ ≤ 6 * Real.sqrt ε * ‖a00‖ := by
    have hsq : ‖u (1, q1) - Complex.exp ((θ : ℂ) * Complex.I) * u (0, q0)‖ ^ 2 ≤
        (6 * Real.sqrt ε * ‖a00‖) ^ 2 := by
      rw [hrot_diff_eq]
      calc ‖a00 - b11‖ ^ 2
          ≤ 8 * ε * S_norm := hdiff_sq_S
        _ ≤ 8 * ε * (4 * ‖a00‖ ^ 2) := mul_le_mul_of_nonneg_left hS_le_4a00 (by positivity)
        _ = 32 * (ε * ‖a00‖ ^ 2) := by ring
        _ ≤ 36 * (ε * ‖a00‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hε0.le (sq_nonneg _))
        _ = (6 * Real.sqrt ε * ‖a00‖) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hε0.le]; ring
    exact le_of_sq_le_sq_nonneg (norm_nonneg _) (by positivity) hsq
  obtain ⟨c_alg, hc_ne, w, hw_bound, hw_val⟩ := hspecs_rep s hs_mem j_anc
  let z₀ := w (0, q0)
  let z₁ := w (1, q1)
  let dz : ℤ × ℤ × ℤ × ℤ := (z₁.1 - z₀.1, z₁.2.1 - z₀.2.1, z₁.2.2.1 - z₀.2.2.1, z₁.2.2.2 - z₀.2.2.2)
  have hu00 : u (0, q0) = c_alg * evalOmega z₀ := hw_val (0, q0)
  have hu11 : u (1, q1) = c_alg * evalOmega z₁ := hw_val (1, q1)
  have hc_pos : 0 < ‖c_alg‖ := norm_pos_iff.mpr hc_ne
  have heval_z0_pos : 0 < ‖evalOmega z₀‖ := by
    have ha : 0 < ‖c_alg‖ * ‖evalOmega z₀‖ := by
      rw [← norm_mul, ← hu00]; exact ha00_pos
    exact pos_of_mul_pos_right ha hc_pos.le
  have hdiv : ‖evalOmega z₁ - Complex.exp ((θ : ℂ) * Complex.I) * evalOmega z₀‖ ≤
      6 * Real.sqrt ε * ‖evalOmega z₀‖ := by
    have hmul : ‖c_alg‖ * ‖evalOmega z₁ - Complex.exp ((θ : ℂ) * Complex.I) * evalOmega z₀‖ ≤
        ‖c_alg‖ * (6 * Real.sqrt ε * ‖evalOmega z₀‖) := by
      have hl : ‖c_alg‖ * ‖evalOmega z₁ - Complex.exp ((θ : ℂ) * Complex.I) * evalOmega z₀‖ =
          ‖u (1, q1) - Complex.exp ((θ : ℂ) * Complex.I) * u (0, q0)‖ := by
        rw [← norm_mul, hu11, hu00]
        congr 1; ring
      have hr : ‖c_alg‖ * (6 * Real.sqrt ε * ‖evalOmega z₀‖) = 6 * Real.sqrt ε * ‖a00‖ := by
        change _ = 6 * Real.sqrt ε * ‖u (0, q0)‖
        rw [hu00, norm_mul]
        ring
      rw [hl, hr]
      exact hrot_diff_le
    exact le_of_mul_le_mul_left hmul hc_pos
  have hexp_bds := exp_mul_I_sub_one_bounds hε0 hε1 hθ_lo hθ_hi
  have hdz_ne : dz ≠ 0 := by
    intro hzero
    have h1 : z₁.1 = z₀.1 := sub_eq_zero.mp (congrArg Prod.fst hzero)
    have h2 : z₁.2.1 = z₀.2.1 := sub_eq_zero.mp (congrArg (fun p => p.2.1) hzero)
    have h3 : z₁.2.2.1 = z₀.2.2.1 := sub_eq_zero.mp (congrArg (fun p => p.2.2.1) hzero)
    have h4 : z₁.2.2.2 = z₀.2.2.2 := sub_eq_zero.mp (congrArg (fun p => p.2.2.2) hzero)
    have hz_eq : z₁ = z₀ := Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    rw [hz_eq] at hdiv
    have hid : evalOmega z₀ - Complex.exp ((θ : ℂ) * Complex.I) * evalOmega z₀ =
        -(Complex.exp ((θ : ℂ) * Complex.I) - 1) * evalOmega z₀ := by ring
    rw [hid, norm_mul, norm_neg] at hdiv
    have hge : 50 * Real.sqrt ε * ‖evalOmega z₀‖ ≤
        ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ * ‖evalOmega z₀‖ :=
      mul_le_mul_of_nonneg_right hexp_bds.1 heval_z0_pos.le
    have hcontra : 50 * Real.sqrt ε * ‖evalOmega z₀‖ ≤ 6 * Real.sqrt ε * ‖evalOmega z₀‖ :=
      hge.trans hdiv
    have hmul_pos : 0 < Real.sqrt ε * ‖evalOmega z₀‖ := mul_pos hsq_pos heval_z0_pos
    have halg : 50 * (Real.sqrt ε * ‖evalOmega z₀‖) ≤ 6 * (Real.sqrt ε * ‖evalOmega z₀‖) := by linarith
    linarith
  have h2pow_le : (2 : ℝ) ^ s.2.1 ≤ (2 : ℝ) ^ t := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hs_t
  have hz0_b : |(z₀.1 : ℝ)| ≤ (2 : ℝ) ^ t ∧ |(z₀.2.1 : ℝ)| ≤ (2 : ℝ) ^ t ∧
      |(z₀.2.2.1 : ℝ)| ≤ (2 : ℝ) ^ t ∧ |(z₀.2.2.2 : ℝ)| ≤ (2 : ℝ) ^ t := by
    have hb := hw_bound (0, q0)
    exact ⟨hb.1.trans h2pow_le, hb.2.1.trans h2pow_le, hb.2.2.1.trans h2pow_le, hb.2.2.2.trans h2pow_le⟩
  have hz1_b : |(z₁.1 : ℝ)| ≤ (2 : ℝ) ^ t ∧ |(z₁.2.1 : ℝ)| ≤ (2 : ℝ) ^ t ∧
      |(z₁.2.2.1 : ℝ)| ≤ (2 : ℝ) ^ t ∧ |(z₁.2.2.2 : ℝ)| ≤ (2 : ℝ) ^ t := by
    have hb := hw_bound (1, q1)
    exact ⟨hb.1.trans h2pow_le, hb.2.1.trans h2pow_le, hb.2.2.1.trans h2pow_le, hb.2.2.2.trans h2pow_le⟩
  have heval_z0_le : ‖evalOmega z₀‖ ≤ 4 * (2 : ℝ) ^ t :=
    norm_evalOmega_le_four_mul z₀ (by positivity) hz0_b.1 hz0_b.2.1 hz0_b.2.2.1 hz0_b.2.2.2
  have hdz_norm_le : ‖evalOmega dz‖ ≤ 824 * Real.sqrt ε * (2 : ℝ) ^ t := by
    dsimp [dz]
    rw [evalOmega_sub_tuple]
    have htri : ‖evalOmega z₁ - evalOmega z₀‖ ≤
        ‖evalOmega z₁ - Complex.exp ((θ : ℂ) * Complex.I) * evalOmega z₀‖ +
        ‖(Complex.exp ((θ : ℂ) * Complex.I) - 1) * evalOmega z₀‖ := by
      have hid : evalOmega z₁ - evalOmega z₀ =
          (evalOmega z₁ - Complex.exp ((θ : ℂ) * Complex.I) * evalOmega z₀) +
          (Complex.exp ((θ : ℂ) * Complex.I) - 1) * evalOmega z₀ := by ring
      rw [hid]
      exact norm_add_le _ _
    have h2 : ‖(Complex.exp ((θ : ℂ) * Complex.I) - 1) * evalOmega z₀‖ ≤
        200 * Real.sqrt ε * ‖evalOmega z₀‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hexp_bds.2 heval_z0_pos.le
    calc ‖evalOmega z₁ - evalOmega z₀‖
        ≤ 206 * Real.sqrt ε * ‖evalOmega z₀‖ := by linarith
      _ ≤ 206 * Real.sqrt ε * (4 * (2 : ℝ) ^ t) :=
            mul_le_mul_of_nonneg_left heval_z0_le (by positivity)
      _ = 824 * Real.sqrt ε * (2 : ℝ) ^ t := by ring
  have hdz_B : |(dz.1 : ℝ)| ≤ 2 * (2 : ℝ) ^ t ∧ |(dz.2.1 : ℝ)| ≤ 2 * (2 : ℝ) ^ t ∧
      |(dz.2.2.1 : ℝ)| ≤ 2 * (2 : ℝ) ^ t ∧ |(dz.2.2.2 : ℝ)| ≤ 2 * (2 : ℝ) ^ t := by
    dsimp [dz]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (abs_sub _ _).trans (by linarith [hz1_b.1, hz0_b.1])
    · exact (abs_sub _ _).trans (by linarith [hz1_b.2.1, hz0_b.2.1])
    · exact (abs_sub _ _).trans (by linarith [hz1_b.2.2.1, hz0_b.2.2.1])
    · exact (abs_sub _ _).trans (by linarith [hz1_b.2.2.2, hz0_b.2.2.2])
  have hlow := z_omega_norm_lower_bound dz hdz_ne (2 * (2 : ℝ) ^ t)
    hdz_B.1 hdz_B.2.1 hdz_B.2.2.1 hdz_B.2.2.2
  have hbound : 1 ≤ 6656 * Real.sqrt ε * (2 : ℝ) ^ (2 * t) := by
    have hmul : ‖evalOmega dz‖ * (4 * (2 * (2 : ℝ) ^ t)) ≤
        (824 * Real.sqrt ε * (2 : ℝ) ^ t) * (4 * (2 * (2 : ℝ) ^ t)) :=
      mul_le_mul_of_nonneg_right hdz_norm_le (by positivity)
    have hpow2 : (2 : ℝ) ^ t * (2 : ℝ) ^ t = (2 : ℝ) ^ (2 * t) := by
      rw [← pow_add]; congr 1; omega
    have hfinal_alg : (824 * Real.sqrt ε * (2 : ℝ) ^ t) * (4 * (2 * (2 : ℝ) ^ t)) =
        6592 * Real.sqrt ε * (2 : ℝ) ^ (2 * t) := by
      calc (824 * Real.sqrt ε * (2 : ℝ) ^ t) * (4 * (2 * (2 : ℝ) ^ t))
          = 6592 * Real.sqrt ε * ((2 : ℝ) ^ t * (2 : ℝ) ^ t) := by ring
        _ = 6592 * Real.sqrt ε * (2 : ℝ) ^ (2 * t) := by rw [hpow2]
    have h6592 : 6592 * Real.sqrt ε * (2 : ℝ) ^ (2 * t) ≤ 6656 * Real.sqrt ε * (2 : ℝ) ^ (2 * t) := by
      have : 0 ≤ Real.sqrt ε * (2 : ℝ) ^ (2 * t) := by positivity
      linarith
    exact hlow.trans (hmul.trans (le_of_eq hfinal_alg |>.trans h6592))
  exact final_contradiction_ineq hε0 hε1 (two_pow_eight_t_le_inv_eps hε0 hε1) hbound

end Prop15Proof

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ j : ℕ, 1 ≤ j ∧ ∀ (a : ℕ) (A : AdaptiveCircuit CliffordTS (1 + a)),
          DiamondClose A.dataChannelRef (rotCircuit (Real.pi / 2 ^ j)).channelRef (2 * ε) →
            ∀ ρ : Matrix (Qubits 1) (Qubits 1) ℂ, WildeQIT.IsDensityOperator ρ →
              c * Real.log (1 / ε) ≤ A.expectedCountIn {tGate} (appendZeroDM a ρ) :=
  Prop15Proof.prop15_contradiction

