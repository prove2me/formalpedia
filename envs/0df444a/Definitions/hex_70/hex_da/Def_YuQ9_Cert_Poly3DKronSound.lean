-- Prove2me | Definitions.hex_70.hex_da.Def_YuQ9_Cert_Poly3DKronSound
-- name    : YuQ9_Cert_Poly3DKronSound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:23:16.476815+00:00
-- url     : https://prove2.me/theorems/70daa47e-1875-5f0a-911c-b6fa4c5fc52a
-- title:
--   YuQ9.Cert.Poly3DKronSound: verbatim lift of upstream YuQ9/Cert/Poly3DKronSound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Poly3DKronSound.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 94 public constants, 4 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 560-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_59.hex_c6.Def_QStab_Exterior_Poly3D_Kernel
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Poly3DKronSound`: Soundness of Kronecker Packing & `S_TAB` Degree-12 Slices

Proves:
1. Low-level `Nat`/`Int` shift, bitwise, and raw-`Init` arithmetic bridges.
2. Core base-`2^B` digit nonnegativity (`digits_nonneg`, `bits_of_land`, `nonneg_of_digit_test`).
3. `MvPolynomial (Fin 3) ℤ` homogeneous degree-8 Kronecker bijection (`eval_digits8`),
   `L¹` coefficient majorant (`polyL1`), and `homog8_reval_nonneg_of_check`.
4. Double-symmetry `S_TAB` degree-12 slice soundness (`checkBernSlices_sound`).
-/

namespace YuQ9.Cert.Poly3D

open MvPolynomial Finset

/-! ## Section 1: Low-Level `Nat`/`Int` Shift & Bitwise Bridges -/

@[simp] lemma int_add_eq (a b : ℤ) : Int.add a b = a + b := rfl
@[simp] lemma int_sub_eq (a b : ℤ) : Int.sub a b = a - b := rfl
@[simp] lemma int_mul_eq (a b : ℤ) : Int.mul a b = a * b := rfl
@[simp] lemma int_neg_eq (a : ℤ) : Int.neg a = -a := rfl
@[simp] lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
@[simp] lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
@[simp] lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
@[simp] lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

lemma nat_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hq : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hq) h

lemma two_pow_nine_mul (B : ℕ) : (2 : ℤ) ^ (9 * B) = ((2 : ℤ) ^ B) ^ 9 := by
  rw [mul_comm 9 B, pow_mul]

lemma natShiftLeft_eq (n k : ℕ) : Nat.shiftLeft n k = n * 2 ^ k := by
  simp [Nat.shiftLeft_eq]

lemma intShiftL_eq (z : ℤ) (k : ℕ) : intShiftL z k = z * (2 : ℤ) ^ k := by
  cases z with
  | ofNat n =>
    simp only [intShiftL, natShiftLeft_eq, Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  | negSucc n =>
    simp only [intShiftL, natShiftLeft_eq, nat_add_eq, Int.negOfNat_eq, Int.negSucc_eq,
      Int.ofNat_eq_natCast]
    push_cast
    ring

lemma mkCtx2D_B_eq (B : ℕ) : (mkCtx2D B).B = B := rfl
lemma mkCtx2D_B9_eq (B : ℕ) : (mkCtx2D B).B9 = 9 * B := rfl
lemma mkCtx2D_Xnat_eq (B : ℕ) : (mkCtx2D B).Xnat = 2 ^ B := by
  simp [mkCtx2D, Nat.shiftLeft_eq]

lemma mulSAB_eq (B : ℕ) (z : ℤ) :
    mulSAB (mkCtx2D B) z = z * (1 + (2 : ℤ) ^ B + ((2 : ℤ) ^ B) ^ 9) := by
  simp only [mulSAB, int_add_eq, intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq, two_pow_nine_mul]
  ring

lemma mulSAB2_eq (B : ℕ) (z : ℤ) :
    mulSAB2 (mkCtx2D B) z = z * (1 + (2 : ℤ) ^ B + ((2 : ℤ) ^ B) ^ 9) ^ 2 := by
  simp only [mulSAB2, mulSAB_eq]; ring

lemma mulSAB3_eq (B : ℕ) (z : ℤ) :
    mulSAB3 (mkCtx2D B) z = z * (1 + (2 : ℤ) ^ B + ((2 : ℤ) ^ B) ^ 9) ^ 3 := by
  simp only [mulSAB3, mulSAB2_eq, mulSAB_eq]; ring

lemma mulSAB4_eq (B : ℕ) (z : ℤ) :
    mulSAB4 (mkCtx2D B) z = z * (1 + (2 : ℤ) ^ B + ((2 : ℤ) ^ B) ^ 9) ^ 4 := by
  simp only [mulSAB4, mulSAB2_eq]; ring

lemma mulSAB7_eq (B : ℕ) (z : ℤ) :
    mulSAB7 (mkCtx2D B) z = z * (1 + (2 : ℤ) ^ B + ((2 : ℤ) ^ B) ^ 9) ^ 7 := by
  simp only [mulSAB7, mulSAB4_eq, mulSAB3_eq]; ring

lemma mulSAB8_eq (B : ℕ) (z : ℤ) :
    mulSAB8 (mkCtx2D B) z = z * (1 + (2 : ℤ) ^ B + ((2 : ℤ) ^ B) ^ 9) ^ 8 := by
  simp only [mulSAB8, mulSAB4_eq]; ring

lemma getCtx_eq (B : ℕ) : getCtx ctx160 B = mkCtx2D B := by
  unfold getCtx ctx160
  split_ifs with h
  · have hB : B = 160 := Nat.eq_of_beq_eq_true h
    subst hB; rfl
  · rfl

/-! ## Section 2: Base-`2^B` Digit Nonnegativity Lemma -/

/-- Base-`X` integer evaluation `∑_k l_k · X^k`. -/
def ieval (X : ℤ) : List ℤ → ℤ
  | []     => 0
  | a :: l => a + X * ieval X l

@[simp] lemma ieval_nil (X : ℤ) : ieval X [] = 0 := rfl
@[simp] lemma ieval_cons (X a : ℤ) (l : List ℤ) : ieval X (a :: l) = a + X * ieval X l := rfl

lemma ieval_append (X : ℤ) : ∀ r l : List ℤ, ieval X (r ++ l) = ieval X r + X ^ r.length * ieval X l
  | [], l => by simp
  | a :: r, l => by
    simp only [List.cons_append, ieval_cons, ieval_append X r l, List.length_cons, pow_succ]
    ring

lemma ieval_map_range (X : ℤ) (f : ℕ → ℤ) :
    ∀ n : ℕ, ieval X ((List.range n).map f) = ∑ k ∈ Finset.range n, f k * X ^ k
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, ieval_append,
      ieval_map_range X f n, List.length_map, List.length_range, Finset.sum_range_succ]
    simp only [ieval_cons, ieval_nil, mul_zero, add_zero]
    ring

/-- **Digit lemma**: if `W = ∑_k f_k · (2h)^k` with `-h ≤ f_k < 2h` and bit `h` of every base-`2h`
digit of `W` is clear, then every `f_k ≥ 0`. -/
theorem digits_nonneg {h : ℕ} (hh : 0 < h) :
    ∀ (l : List ℤ) (W : ℕ), (W : ℤ) = ieval (2 * h) l →
      (∀ f ∈ l, -(h : ℤ) ≤ f ∧ f < 2 * h) →
      (∀ k < l.length, W / (2 * h) ^ k / h % 2 = 0) →
      ∀ f ∈ l, 0 ≤ f := by
  intro l
  induction l with
  | nil => intro W _ _ _ f hf; simp at hf
  | cons a l ih =>
    intro W hW hbd hbits
    obtain ⟨ha1, ha2⟩ := hbd a (by simp)
    have h0 := hbits 0 (by simp)
    simp only [pow_zero, Nat.div_one] at h0
    rw [ieval_cons] at hW
    have hh' : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
    have ha : 0 ≤ a := by
      by_contra hneg
      push Not at hneg
      have hW'1 : 1 ≤ ieval (2 * h) l := by
        by_contra hc
        push Not at hc
        have h1 : ieval (2 * (h : ℤ)) l ≤ 0 := by omega
        have h2 : (2 * (h : ℤ)) * ieval (2 * h) l ≤ 0 := by nlinarith
        have hWnn : (0 : ℤ) ≤ (W : ℤ) := by positivity
        linarith
      obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = ieval (2 * h) l - 1 :=
        ⟨(ieval (2 * h) l - 1).toNat, Int.toNat_of_nonneg (by linarith)⟩
      obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = a + 2 * h :=
        ⟨(a + 2 * h).toNat, Int.toNat_of_nonneg (by linarith)⟩
      have hWn : W = r + h * (2 * q) := by
        have : (W : ℤ) = r + h * (2 * q) := by rw [hW, hr, hq]; ring
        exact_mod_cast this
      have hr1 : h ≤ r := by
        have : (h : ℤ) ≤ r := by rw [hr]; linarith
        exact_mod_cast this
      have hr2 : r < 2 * h := by
        have : (r : ℤ) < 2 * h := by rw [hr]; linarith
        exact_mod_cast this
      have hdiv : W / h = r / h + 2 * q := by rw [hWn, Nat.add_mul_div_left _ _ hh]
      have hrh : r / h = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hdiv, hrh] at h0
      omega
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact ha
    · have hW'0 : 0 ≤ ieval (2 * h) l := by
        by_contra hc
        push Not at hc
        have h1 : ieval (2 * (h : ℤ)) l ≤ -1 := by omega
        have h2 : (2 * (h : ℤ)) * ieval (2 * h) l ≤ -(2 * h) := by nlinarith
        have hWnn : (0 : ℤ) ≤ (W : ℤ) := by positivity
        linarith
      obtain ⟨w', hw'⟩ : ∃ w' : ℕ, (w' : ℤ) = ieval (2 * h) l :=
        ⟨(ieval (2 * h) l).toNat, Int.toNat_of_nonneg hW'0⟩
      obtain ⟨an, han⟩ : ∃ an : ℕ, (an : ℤ) = a := ⟨a.toNat, Int.toNat_of_nonneg ha⟩
      have hWn : W = an + 2 * h * w' := by
        have : (W : ℤ) = an + 2 * h * w' := by rw [hW, han, hw']
        exact_mod_cast this
      have han2 : an < 2 * h := by
        have : (an : ℤ) < 2 * h := by rw [han]; exact ha2
        exact_mod_cast this
      have hdivX : W / (2 * h) = w' := by
        rw [hWn, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt han2, zero_add]
      refine ih w' hw' (fun g hg => hbd g (List.mem_cons_of_mem a hg)) (fun k hk => ?_) f hf'
      have hb := hbits (k + 1) (by simp; omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdivX] at hb
      exact hb

/-- `onesN X K = ∑_{k < K} X^k`. -/
def onesN (X : ℕ) : ℕ → ℕ
  | 0     => 0
  | K + 1 => 1 + X * onesN X K

lemma onesN_mul_sub_one (X : ℕ) (hX : 1 ≤ X) : ∀ K : ℕ, onesN X K * (X - 1) + 1 = X ^ K := by
  intro K
  induction K with
  | zero => simp [onesN]
  | succ K ih =>
    simp only [onesN, pow_succ]
    zify [hX] at ih ⊢
    have h1 : ((X : ℤ) ^ K) = (onesN X K : ℤ) * ((X : ℤ) - 1) + 1 := by rw [← ih]
    rw [h1]; ring

lemma onesN_eq {B : ℕ} (hB : 1 ≤ B) (K : ℕ) :
    (2 ^ (B * K) - 1) / (2 ^ B - 1) = onesN (2 ^ B) K := by
  have h2 : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have h := onesN_mul_sub_one (2 ^ B) (by omega) K
  rw [← pow_mul] at h
  apply Nat.div_eq_of_eq_mul_left (by omega)
  omega

lemma onesN_div_pow {X : ℕ} (hX : 2 ≤ X) : ∀ (k K : ℕ), k ≤ K → onesN X K / X ^ k = onesN X (K - k) := by
  intro k
  induction k with
  | zero => intro K _; simp
  | succ k ih =>
    intro K hK
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have h1 : onesN X (K' + 1) / X = onesN X K' := by
      show (1 + X * onesN X K') / X = onesN X K'
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, h1, ih K' (by omega), Nat.add_sub_add_right]

lemma onesN_odd {X : ℕ} (hX : 2 ∣ X) : ∀ K, 1 ≤ K → onesN X K % 2 = 1 := by
  intro K hK
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  obtain ⟨c, rfl⟩ := hX
  show (1 + 2 * c * onesN (2 * c) K') % 2 = 1
  rw [mul_assoc, Nat.add_mul_mod_self_left]

lemma two_mul_two_pow_pred {B : ℕ} (hB : 1 ≤ B) : 2 * 2 ^ (B - 1) = 2 ^ B := by
  rw [← pow_succ']; congr 1; omega

/-- `z &&& TOP = 0` clears bit `B - 1` of every base-`2^B` digit of `z` below `K`. -/
theorem bits_of_land {B K : ℕ} (hB : 1 ≤ B) {z : ℕ}
    (hz : Nat.land z (onesN (2 ^ B) K * 2 ^ (B - 1)) = 0) :
    ∀ k < K, z / (2 ^ B) ^ k / 2 ^ (B - 1) % 2 = 0 := by
  intro k hk
  have hX : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have hpow : 2 ^ (B * k + (B - 1)) = 2 ^ (B - 1) * (2 ^ B) ^ k := by
    rw [pow_add, pow_mul, mul_comm]
  have htop : (onesN (2 ^ B) K * 2 ^ (B - 1)).testBit (B * k + (B - 1)) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, hpow, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by positivity), onesN_div_pow hX k K hk.le]
    exact onesN_odd ⟨2 ^ (B - 1), (two_mul_two_pow_pred hB).symm⟩ (K - k) (by omega)
  have hz' : z &&& (onesN (2 ^ B) K * 2 ^ (B - 1)) = 0 := hz
  have hzb : z.testBit (B * k + (B - 1)) = false := by
    have := congrArg (fun n => n.testBit (B * k + (B - 1))) hz'
    simp only [Nat.testBit_and, Nat.zero_testBit, htop, Bool.and_true] at this
    exact this
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, hpow, mul_comm,
    ← Nat.div_div_eq_div_mul] at hzb
  rcases Nat.mod_two_eq_zero_or_one (z / (2 ^ B) ^ k / 2 ^ (B - 1)) with h | h
  · exact h
  · exact absurd h hzb

lemma mkCtx2D_TOP_eq {B : ℕ} (hB : 1 ≤ B) :
    (mkCtx2D B).TOP = onesN (2 ^ B) 81 * 2 ^ (B - 1) := by
  simp only [mkCtx2D, natShiftLeft_eq, one_mul, nat_mul_eq, nat_sub_eq, nat_div_eq,
    Nat.mul_comm 81 B]
  rw [onesN_eq hB 81]

/-- Digit test soundness for nonnegativity (`≥ 0`): `2 * M < 2^B`, `|e| ≤ M`,
`checkPackedNonneg (mkCtx2D B).TOP (ieval (2^B) l) = true` (`l.length = 81`) `→ ∀ e ∈ l, 0 ≤ e`. -/
theorem nonneg_of_digit_test {B : ℕ} (hB : 1 ≤ B) (l : List ℤ) (hlen : l.length = 81)
    {M : ℕ} (hM : 2 * M < 2 ^ B) (hl : ∀ e ∈ l, e.natAbs ≤ M)
    (hok : checkPackedNonneg (mkCtx2D B).TOP (ieval ((2 : ℤ) ^ B) l) = true) :
    ∀ e ∈ l, 0 ≤ e := by
  unfold checkPackedNonneg at hok
  split at hok
  · rename_i z hz
    have hand : Nat.land z (onesN (2 ^ B) 81 * 2 ^ (B - 1)) = 0 := by
      rw [← mkCtx2D_TOP_eq hB]
      exact Nat.eq_of_beq_eq_true hok
    have hh : 0 < 2 ^ (B - 1) := by positivity
    have h2 : 2 * 2 ^ (B - 1) = 2 ^ B := two_mul_two_pow_pred hB
    have h2z : (2 : ℤ) * ((2 ^ (B - 1) : ℕ) : ℤ) = (2 : ℤ) ^ B := by exact_mod_cast h2
    refine digits_nonneg hh l z ?_ ?_ ?_
    · rw [Int.ofNat_eq_natCast] at hz
      rw [h2z, ← hz]
    · intro f hf
      have hfm : f.natAbs ≤ M := hl f hf
      have hM' : M < 2 ^ (B - 1) := by omega
      have hna : (f.natAbs : ℤ) < (2 ^ (B - 1) : ℕ) := by
        exact_mod_cast lt_of_le_of_lt hfm hM'
      have hcast : ((2 ^ (B - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (B - 1) := by push_cast; rfl
      have hf1 : -(2 ^ (B - 1) : ℤ) ≤ f := by
        rcases Int.natAbs_eq f with h | h <;> linarith
      have hf2 : f < 2 * ((2 ^ (B - 1) : ℕ) : ℤ) := by
        rcases Int.natAbs_eq f with h | h <;> linarith
      exact ⟨hf1, hf2⟩
    · intro k hk
      rw [hlen] at hk
      rw [h2]
      exact bits_of_land hB hand k hk
  · exact absurd hok Bool.false_ne_true

/-! ## Section 3: `MvPolynomial (Fin 3) ℤ` Homogeneous Degree-8 Bridge & `polyL1` -/

abbrev P3 := MvPolynomial (Fin 3) ℤ

noncomputable def U3 : P3 := MvPolynomial.X 0
noncomputable def V3 : P3 := MvPolynomial.X 1
noncomputable def W3 : P3 := MvPolynomial.X 2
noncomputable def SAB3 : P3 := U3 + V3 + W3

/-- Evaluation of `P : P3` at the Kronecker point `(1, 2^B, (2^B)^9)`. -/
noncomputable def keval (B : ℕ) (P : P3) : ℤ :=
  MvPolynomial.eval (![1, (2 : ℤ) ^ B, ((2 : ℤ) ^ B) ^ 9] : Fin 3 → ℤ) P

/-- Real evaluation of `P : P3` at `(u, v, w) : ℝ³`. -/
noncomputable def reval (u v w : ℝ) (P : P3) : ℝ :=
  MvPolynomial.aeval (![u, v, w] : Fin 3 → ℝ) P

@[simp] lemma keval_zero (B : ℕ) : keval B 0 = 0 := map_zero _
@[simp] lemma keval_C (B : ℕ) (c : ℤ) : keval B (C c) = c := eval_C _
@[simp] lemma keval_U3 (B : ℕ) : keval B U3 = 1 := by simp [keval, U3]
@[simp] lemma keval_V3 (B : ℕ) : keval B V3 = (2 : ℤ) ^ B := by simp [keval, V3]
@[simp] lemma keval_W3 (B : ℕ) : keval B W3 = ((2 : ℤ) ^ B) ^ 9 := by simp [keval, W3]
@[simp] lemma keval_SAB3 (B : ℕ) : keval B SAB3 = 1 + (2 : ℤ) ^ B + ((2 : ℤ) ^ B) ^ 9 := by
  simp [keval, SAB3, U3, V3, W3]
@[simp] lemma keval_add (B : ℕ) (P Q : P3) : keval B (P + Q) = keval B P + keval B Q := map_add _ _ _
@[simp] lemma keval_sub (B : ℕ) (P Q : P3) : keval B (P - Q) = keval B P - keval B Q := map_sub _ _ _
@[simp] lemma keval_neg (B : ℕ) (P : P3) : keval B (-P) = -keval B P := map_neg _ _
@[simp] lemma keval_mul (B : ℕ) (P Q : P3) : keval B (P * Q) = keval B P * keval B Q := map_mul _ _ _
@[simp] lemma keval_pow (B : ℕ) (P : P3) (n : ℕ) : keval B (P ^ n) = keval B P ^ n := map_pow _ _ _

@[simp] lemma reval_zero (u v w : ℝ) : reval u v w 0 = 0 := map_zero _
@[simp] lemma reval_C (u v w : ℝ) (c : ℤ) : reval u v w (C c) = (c : ℝ) := by simp [reval]
@[simp] lemma reval_U3 (u v w : ℝ) : reval u v w U3 = u := by simp [reval, U3]
@[simp] lemma reval_V3 (u v w : ℝ) : reval u v w V3 = v := by simp [reval, V3]
@[simp] lemma reval_W3 (u v w : ℝ) : reval u v w W3 = w := by simp [reval, W3]
@[simp] lemma reval_SAB3 (u v w : ℝ) : reval u v w SAB3 = u + v + w := by
  simp [reval, SAB3, U3, V3, W3]
@[simp] lemma reval_add (u v w : ℝ) (P Q : P3) : reval u v w (P + Q) = reval u v w P + reval u v w Q := map_add _ _ _
@[simp] lemma reval_sub (u v w : ℝ) (P Q : P3) : reval u v w (P - Q) = reval u v w P - reval u v w Q := map_sub _ _ _
@[simp] lemma reval_neg (u v w : ℝ) (P : P3) : reval u v w (-P) = -reval u v w P := map_neg _ _
@[simp] lemma reval_mul (u v w : ℝ) (P Q : P3) : reval u v w (P * Q) = reval u v w P * reval u v w Q := map_mul _ _ _
@[simp] lemma reval_pow (u v w : ℝ) (P : P3) (n : ℕ) : reval u v w (P ^ n) = reval u v w P ^ n := map_pow _ _ _

/-- Exact `L¹` norm (sum of `natAbs` of coefficients) of a 3-variable integer polynomial. -/
noncomputable def polyL1 (P : P3) : ℕ :=
  P.support.sum fun m => (P.coeff m).natAbs

lemma polyL1_zero : polyL1 0 = 0 := by simp [polyL1]

lemma polyL1_monomial (d : Fin 3 →₀ ℕ) (c : ℤ) : polyL1 (monomial d c) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc; simp [polyL1]
  · simp [polyL1, MvPolynomial.support_monomial, hc]

lemma polyL1_C (c : ℤ) : polyL1 (C c) = c.natAbs := by
  rw [← monomial_zero', polyL1_monomial]

lemma polyL1_X (i : Fin 3) : polyL1 (MvPolynomial.X i) = 1 := by
  rw [MvPolynomial.X, polyL1_monomial]; rfl

lemma coeff_natAbs_le_polyL1 (P : P3) (m : Fin 3 →₀ ℕ) : (P.coeff m).natAbs ≤ polyL1 P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.mp hm]; simp

lemma polyL1_eq_sum_of_subset {P : P3} {s : Finset (Fin 3 →₀ ℕ)} (hs : P.support ⊆ s) :
    polyL1 P = s.sum (fun m => (P.coeff m).natAbs) := by
  unfold polyL1
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]; simp

lemma polyL1_add (P Q : P3) : polyL1 (P + Q) ≤ polyL1 P + polyL1 Q := by
  classical
  have hsub : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  rw [polyL1_eq_sum_of_subset hsub, polyL1_eq_sum_of_subset Finset.subset_union_left,
    polyL1_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

lemma polyL1_neg (P : P3) : polyL1 (-P) = polyL1 P := by
  simp only [polyL1, MvPolynomial.support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

lemma polyL1_sub (P Q : P3) : polyL1 (P - Q) ≤ polyL1 P + polyL1 Q := by
  rw [sub_eq_add_neg]; exact (polyL1_add P (-Q)).trans (by rw [polyL1_neg])

lemma polyL1_sum_le {ι : Type*} (s : Finset ι) (f : ι → P3) :
    polyL1 (s.sum f) ≤ s.sum (fun i => polyL1 (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1_add _ _).trans (Nat.add_le_add_left ih _)

lemma polyL1_C_mul (c : ℤ) (P : P3) : polyL1 (C c * P) = c.natAbs * polyL1 P := by
  by_cases hc : c = 0
  · subst hc; simp [polyL1_zero]
  · have hsupp : (C c * P).support = P.support := by
      ext m
      rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul,
        mul_ne_zero_iff]
      exact and_iff_right hc
    simp only [polyL1, hsupp, MvPolynomial.coeff_C_mul, Int.natAbs_mul, ← Finset.mul_sum]

lemma polyL1_mul (P Q : P3) : polyL1 (P * Q) ≤ polyL1 P * polyL1 Q := by
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul]
  refine (polyL1_sum_le _ _).trans ?_
  simp only [Finset.mul_sum]
  have h1 : ∀ a ∈ P.support, polyL1 (∑ b ∈ Q.support, monomial a (P.coeff a) * monomial b (Q.coeff b)) ≤
      (P.coeff a).natAbs * polyL1 Q := by
    intro a _
    refine (polyL1_sum_le _ _).trans ?_
    simp only [MvPolynomial.monomial_mul, polyL1_monomial, Int.natAbs_mul, ← Finset.mul_sum]
    rfl
  calc ∑ a ∈ P.support, polyL1 (∑ b ∈ Q.support, monomial a (P.coeff a) * monomial b (Q.coeff b))
      ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * polyL1 Q := Finset.sum_le_sum h1
    _ = polyL1 P * polyL1 Q := by rw [← Finset.sum_mul]; rfl

lemma polyL1_SAB3 : polyL1 SAB3 ≤ 3 := by
  unfold SAB3 U3 V3 W3
  calc polyL1 (X 0 + X 1 + X 2)
      ≤ polyL1 (X 0 + X 1) + polyL1 (X 2) := polyL1_add _ _
    _ ≤ (polyL1 (X 0) + polyL1 (X 1)) + polyL1 (X 2) := Nat.add_le_add_right (polyL1_add _ _) _
    _ = 3 := by simp [polyL1_X]

lemma polyL1_C_mul_SAB3 (c : ℤ) : polyL1 (C c * SAB3) ≤ 3 * c.natAbs := by
  rw [polyL1_C_mul]
  calc c.natAbs * polyL1 SAB3
      ≤ c.natAbs * 3 := Nat.mul_le_mul_left _ polyL1_SAB3
    _ = 3 * c.natAbs := mul_comm _ _

lemma polyL1_pow_le (P : P3) (n : ℕ) : polyL1 (P ^ n) ≤ (polyL1 P) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change polyL1 (C 1) ≤ 1
    rw [polyL1_C]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polyL1_mul _ _).trans (Nat.mul_le_mul_right _ ih)

lemma polyL1_SAB3_pow (n : ℕ) : polyL1 (SAB3 ^ n) ≤ 3 ^ n :=
  (polyL1_pow_le SAB3 n).trans (Nat.pow_le_pow_left polyL1_SAB3 n)

lemma polyL1_VW_pow (a b : ℕ) : polyL1 (V3 ^ a * W3 ^ b) ≤ 1 := by
  calc polyL1 (V3 ^ a * W3 ^ b)
      ≤ polyL1 (V3 ^ a) * polyL1 (W3 ^ b) := polyL1_mul _ _
    _ ≤ (polyL1 V3) ^ a * (polyL1 W3) ^ b := Nat.mul_le_mul (polyL1_pow_le _ _) (polyL1_pow_le _ _)
    _ = 1 := by simp [V3, W3, polyL1_X]

lemma polyL1_C_mul_VW (c : ℤ) (a b : ℕ) : polyL1 (C c * (V3 ^ a * W3 ^ b)) ≤ c.natAbs := by
  rw [polyL1_C_mul]
  calc c.natAbs * polyL1 (V3 ^ a * W3 ^ b)
      ≤ c.natAbs * 1 := Nat.mul_le_mul_left _ (polyL1_VW_pow a b)
    _ = c.natAbs := mul_one _

lemma polyL1_term (c : ℤ) (iv iw k : ℕ) :
    polyL1 (C c * V3 ^ iv * W3 ^ iw * SAB3 ^ k) ≤ c.natAbs * 3 ^ k := by
  have h1 : C c * V3 ^ iv * W3 ^ iw * SAB3 ^ k = C c * ((V3 ^ iv * W3 ^ iw) * SAB3 ^ k) := by ring
  rw [h1, polyL1_C_mul]
  refine Nat.mul_le_mul_left _ ?_
  calc polyL1 ((V3 ^ iv * W3 ^ iw) * SAB3 ^ k)
      ≤ polyL1 (V3 ^ iv * W3 ^ iw) * polyL1 (SAB3 ^ k) := polyL1_mul _ _
    _ ≤ 1 * 3 ^ k := Nat.mul_le_mul (polyL1_VW_pow iv iw) (polyL1_SAB3_pow k)
    _ = 3 ^ k := one_mul _

/-! ### Homogeneity & 81-Slot Kronecker Bijection -/

lemma isHomog_U3 : U3.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℤ 0
lemma isHomog_V3 : V3.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℤ 1
lemma isHomog_W3 : W3.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℤ 2
lemma isHomog_SAB3 : SAB3.IsHomogeneous 1 := (isHomog_U3.add isHomog_V3).add isHomog_W3

lemma isHomog_C_mul {P : P3} {d : ℕ} (c : ℤ) (h : P.IsHomogeneous d) :
    (C c * P).IsHomogeneous d := by
  simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul h

lemma isHomog_pow {P : P3} {d : ℕ} (h : P.IsHomogeneous d) (k : ℕ) :
    (P ^ k).IsHomogeneous (d * k) := by
  induction k with
  | zero => simpa [mul_zero] using MvPolynomial.isHomogeneous_C (Fin 3) (1 : ℤ)
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

lemma isHomog_sub {P Q : P3} {d : ℕ} (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) :
    (P - Q).IsHomogeneous d := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

/-- Monomial `(8 - iv - iw, iv, iw)` indexed by `k = iv + 9 * iw`. -/
noncomputable def mon8 (k : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (8 - k % 9 - k / 9) + Finsupp.single 1 (k % 9) + Finsupp.single 2 (k / 9)

lemma mon8_apply0 (k : ℕ) : mon8 k 0 = 8 - k % 9 - k / 9 := by simp [mon8]
lemma mon8_apply1 (k : ℕ) : mon8 k 1 = k % 9 := by simp [mon8]
lemma mon8_apply2 (k : ℕ) : mon8 k 2 = k / 9 := by simp [mon8]

lemma mon8_of_deg8 {d : Fin 3 →₀ ℕ} (hd : d 0 + d 1 + d 2 = 8) :
    mon8 (d 1 + 9 * d 2) = d := by
  have hmod : (d 1 + 9 * d 2) % 9 = d 1 := by omega
  have hdiv : (d 1 + 9 * d 2) / 9 = d 2 := by omega
  ext i
  fin_cases i
  · simp [mon8_apply0, hmod, hdiv]; omega
  · simp [mon8_apply1, hmod]
  · simp [mon8_apply2, hdiv]

/-- `k`-th Kronecker digit of a homogeneous degree-8 polynomial `P : P3`. -/
noncomputable def digitAt (P : P3) (k : ℕ) : ℤ :=
  if k % 9 + k / 9 ≤ 8 then P.coeff (mon8 k) else 0

/-- All 81 Kronecker digits of `P : P3`. -/
noncomputable def digits8 (P : P3) : List ℤ :=
  (List.range 81).map (digitAt P)

lemma digits8_length (P : P3) : (digits8 P).length = 81 := by simp [digits8]

lemma fin3_sum_finsupp (d : Fin 3 →₀ ℕ) : d.sum (fun _ n => n) = d 0 + d 1 + d 2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]

/-- Exact Kronecker evaluation identity for any homogeneous degree-8 polynomial `P : P3`. -/
theorem eval_digits8 (P : P3) (hP : P.IsHomogeneous 8) (X : ℤ) :
    MvPolynomial.eval (![1, X, X ^ 9] : Fin 3 → ℤ) P = ieval X (digits8 P) := by
  rw [digits8, ieval_map_range, MvPolynomial.eval_eq']
  have hdeg : ∀ d ∈ P.support, d 0 + d 1 + d 2 = 8 := fun d hd => by
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    rw [fin3_sum_finsupp] at h
    exact h
  have hterm : ∀ d : Fin 3 →₀ ℕ,
      ∏ i : Fin 3, (![1, X, X ^ 9] : Fin 3 → ℤ) i ^ d i = X ^ (d 1 + 9 * d 2) := by
    intro d
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, one_mul, ← pow_mul, ← pow_add]
  have hsupp_eq : ∑ k ∈ Finset.range 81, digitAt P k * X ^ k =
      ∑ k ∈ (Finset.range 81).filter (fun k => k % 9 + k / 9 ≤ 8 ∧ P.coeff (mon8 k) ≠ 0),
        P.coeff (mon8 k) * X ^ k := by
    have hsub := Finset.filter_subset (fun k => k % 9 + k / 9 ≤ 8 ∧ P.coeff (mon8 k) ≠ 0) (Finset.range 81)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_filter] at hk
      simp [digitAt, hk.2.1]
    · intro k hk hnot
      rw [Finset.mem_filter] at hnot
      unfold digitAt
      split_ifs with hle
      · have : P.coeff (mon8 k) = 0 := by
          by_contra hne
          exact hnot ⟨hk, hle, hne⟩
        simp [this]
      · simp
  rw [hsupp_eq]
  symm
  refine Finset.sum_nbij' (fun k => mon8 k) (fun d => d 1 + 9 * d 2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact MvPolynomial.mem_support_iff.mpr hk.2.2
  · intro d hd
    have h8 := hdeg d hd
    rw [Finset.mem_filter, Finset.mem_range]
    have hmod : (d 1 + 9 * d 2) % 9 = d 1 := by omega
    have hdiv : (d 1 + 9 * d 2) / 9 = d 2 := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [mon8_of_deg8 h8]
    exact MvPolynomial.mem_support_iff.mp hd
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    simp only [mon8_apply1, mon8_apply2]
    omega
  · intro d hd
    exact mon8_of_deg8 (hdeg d hd)
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [hterm (mon8 k)]
    simp only [mon8_apply1, mon8_apply2]
    congr 2; omega

/-- If all monomial coefficients of `P` are nonnegative, then `reval u v w P ≥ 0` for `u, v, w ≥ 0`. -/
lemma reval_nonneg_of_coeff_nonneg (P : P3) (hc : ∀ d ∈ P.support, 0 ≤ P.coeff d)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ reval u v w P := by
  unfold reval
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_nonneg fun d hd => ?_
  refine mul_nonneg ?_ ?_
  · rw [eq_intCast]; exact_mod_cast hc d hd
  · rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    positivity

/-- Master single-slice Kronecker soundness theorem: if `P` is homogeneous of degree `8`,
`polyL1 P ≤ M`, `2 * M < 2^B`, and `checkPackedNonneg (mkCtx2D B).TOP (keval B P) = true`,
then `reval u v w P ≥ 0` for all `u, v, w ≥ 0`. -/
theorem homog8_reval_nonneg_of_check {B : ℕ} (hB : 1 ≤ B) (P : P3) (hP : P.IsHomogeneous 8)
    {M : ℕ} (hL1 : polyL1 P ≤ M) (hM : 2 * M < 2 ^ B)
    (hok : checkPackedNonneg (mkCtx2D B).TOP (keval B P) = true)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ reval u v w P := by
  have hev : keval B P = ieval ((2 : ℤ) ^ B) (digits8 P) := eval_digits8 P hP ((2 : ℤ) ^ B)
  rw [hev] at hok
  have hbd : ∀ e ∈ digits8 P, e.natAbs ≤ M := by
    intro e he
    rw [digits8, List.mem_map] at he
    obtain ⟨k, _, rfl⟩ := he
    unfold digitAt
    split_ifs
    · exact (coeff_natAbs_le_polyL1 P (mon8 k)).trans hL1
    · simp
  have hall := nonneg_of_digit_test hB (digits8 P) (digits8_length P) hM hbd hok
  refine reval_nonneg_of_coeff_nonneg P (fun d hd => ?_) hu hv hw
  have h8 : d 0 + d 1 + d 2 = 8 := by
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    rw [fin3_sum_finsupp] at h
    exact h
  have hmem : digitAt P (d 1 + 9 * d 2) ∈ digits8 P := by
    rw [digits8, List.mem_map]
    exact ⟨d 1 + 9 * d 2, List.mem_range.mpr (by omega), rfl⟩
  have hge := hall _ hmem
  unfold digitAt at hge
  have hmod : (d 1 + 9 * d 2) % 9 = d 1 := by omega
  have hdiv : (d 1 + 9 * d 2) / 9 = d 2 := by omega
  rw [if_pos (by omega), mon8_of_deg8 h8] at hge
  exact hge

/-! ## Section 4: `Vec13P` & Double-Symmetry `S_TAB` Soundness -/

/-- 13-slice polynomial vector (coefficients of `s^0..s^12`) over `P3 = MvPolynomial (Fin 3) ℤ`. -/
structure Vec13P where
  p0  : P3
  p1  : P3
  p2  : P3
  p3  : P3
  p4  : P3
  p5  : P3
  p6  : P3
  p7  : P3
  p8  : P3
  p9  : P3
  p10 : P3
  p11 : P3
  p12 : P3

def Vec13P.homog8 (v : Vec13P) : Prop :=
  v.p0.IsHomogeneous 8 ∧ v.p1.IsHomogeneous 8 ∧ v.p2.IsHomogeneous 8 ∧ v.p3.IsHomogeneous 8 ∧
  v.p4.IsHomogeneous 8 ∧ v.p5.IsHomogeneous 8 ∧ v.p6.IsHomogeneous 8 ∧ v.p7.IsHomogeneous 8 ∧
  v.p8.IsHomogeneous 8 ∧ v.p9.IsHomogeneous 8 ∧ v.p10.IsHomogeneous 8 ∧ v.p11.IsHomogeneous 8 ∧
  v.p12.IsHomogeneous 8

noncomputable def Vec13P.l1 (v : Vec13P) : ℕ :=
  polyL1 v.p0 + polyL1 v.p1 + polyL1 v.p2 + polyL1 v.p3 + polyL1 v.p4 + polyL1 v.p5 + polyL1 v.p6 +
  polyL1 v.p7 + polyL1 v.p8 + polyL1 v.p9 + polyL1 v.p10 + polyL1 v.p11 + polyL1 v.p12

noncomputable def Vec13P.toVec13 (B : ℕ) (v : Vec13P) : Vec13 :=
  ⟨keval B v.p0, keval B v.p1, keval B v.p2, keval B v.p3, keval B v.p4, keval B v.p5,
   keval B v.p6, keval B v.p7, keval B v.p8, keval B v.p9, keval B v.p10, keval B v.p11,
   keval B v.p12⟩

noncomputable def Vec13P.evalR (v : Vec13P) (u v' w s : ℝ) : ℝ :=
  reval u v' w v.p0 + reval u v' w v.p1 * s + reval u v' w v.p2 * s ^ 2 +
  reval u v' w v.p3 * s ^ 3 + reval u v' w v.p4 * s ^ 4 + reval u v' w v.p5 * s ^ 5 +
  reval u v' w v.p6 * s ^ 6 + reval u v' w v.p7 * s ^ 7 + reval u v' w v.p8 * s ^ 8 +
  reval u v' w v.p9 * s ^ 9 + reval u v' w v.p10 * s ^ 10 + reval u v' w v.p11 * s ^ 11 +
  reval u v' w v.p12 * s ^ 12

noncomputable def Vec13P.add (a b : Vec13P) : Vec13P :=
  ⟨a.p0 + b.p0, a.p1 + b.p1, a.p2 + b.p2, a.p3 + b.p3, a.p4 + b.p4, a.p5 + b.p5, a.p6 + b.p6,
   a.p7 + b.p7, a.p8 + b.p8, a.p9 + b.p9, a.p10 + b.p10, a.p11 + b.p11, a.p12 + b.p12⟩

noncomputable def Vec13P.sub (a b : Vec13P) : Vec13P :=
  ⟨a.p0 - b.p0, a.p1 - b.p1, a.p2 - b.p2, a.p3 - b.p3, a.p4 - b.p4, a.p5 - b.p5, a.p6 - b.p6,
   a.p7 - b.p7, a.p8 - b.p8, a.p9 - b.p9, a.p10 - b.p10, a.p11 - b.p11, a.p12 - b.p12⟩

noncomputable def Vec13P.scalePow2 (v : Vec13P) (k : ℕ) : Vec13P :=
  let c := C ((2 : ℤ) ^ k)
  ⟨c * v.p0, c * v.p1, c * v.p2, c * v.p3, c * v.p4, c * v.p5, c * v.p6,
   c * v.p7, c * v.p8, c * v.p9, c * v.p10, c * v.p11, c * v.p12⟩

lemma Vec13P.add_homog8 {a b : Vec13P} (ha : a.homog8) (hb : b.homog8) : (a.add b).homog8 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩ := ha
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩ := hb
  exact ⟨a0.add b0, a1.add b1, a2.add b2, a3.add b3, a4.add b4, a5.add b5, a6.add b6,
    a7.add b7, a8.add b8, a9.add b9, a10.add b10, a11.add b11, a12.add b12⟩

lemma Vec13P.sub_homog8 {a b : Vec13P} (ha : a.homog8) (hb : b.homog8) : (a.sub b).homog8 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩ := ha
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩ := hb
  exact ⟨isHomog_sub a0 b0, isHomog_sub a1 b1, isHomog_sub a2 b2, isHomog_sub a3 b3,
    isHomog_sub a4 b4, isHomog_sub a5 b5, isHomog_sub a6 b6, isHomog_sub a7 b7,
    isHomog_sub a8 b8, isHomog_sub a9 b9, isHomog_sub a10 b10, isHomog_sub a11 b11,
    isHomog_sub a12 b12⟩

lemma Vec13P.scalePow2_homog8 {v : Vec13P} (hv : v.homog8) (k : ℕ) : (v.scalePow2 k).homog8 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hv
  exact ⟨isHomog_C_mul _ h0, isHomog_C_mul _ h1, isHomog_C_mul _ h2, isHomog_C_mul _ h3,
    isHomog_C_mul _ h4, isHomog_C_mul _ h5, isHomog_C_mul _ h6, isHomog_C_mul _ h7,
    isHomog_C_mul _ h8, isHomog_C_mul _ h9, isHomog_C_mul _ h10, isHomog_C_mul _ h11,
    isHomog_C_mul _ h12⟩

lemma Vec13P.add_l1 (a b : Vec13P) : (a.add b).l1 ≤ a.l1 + b.l1 := by
  unfold Vec13P.l1 Vec13P.add
  dsimp only
  have := polyL1_add a.p0 b.p0; have := polyL1_add a.p1 b.p1; have := polyL1_add a.p2 b.p2
  have := polyL1_add a.p3 b.p3; have := polyL1_add a.p4 b.p4; have := polyL1_add a.p5 b.p5
  have := polyL1_add a.p6 b.p6; have := polyL1_add a.p7 b.p7; have := polyL1_add a.p8 b.p8
  have := polyL1_add a.p9 b.p9; have := polyL1_add a.p10 b.p10; have := polyL1_add a.p11 b.p11
  have := polyL1_add a.p12 b.p12
  omega

lemma Vec13P.sub_l1 (a b : Vec13P) : (a.sub b).l1 ≤ a.l1 + b.l1 := by
  unfold Vec13P.l1 Vec13P.sub
  dsimp only
  have := polyL1_sub a.p0 b.p0; have := polyL1_sub a.p1 b.p1; have := polyL1_sub a.p2 b.p2
  have := polyL1_sub a.p3 b.p3; have := polyL1_sub a.p4 b.p4; have := polyL1_sub a.p5 b.p5
  have := polyL1_sub a.p6 b.p6; have := polyL1_sub a.p7 b.p7; have := polyL1_sub a.p8 b.p8
  have := polyL1_sub a.p9 b.p9; have := polyL1_sub a.p10 b.p10; have := polyL1_sub a.p11 b.p11
  have := polyL1_sub a.p12 b.p12
  omega

lemma Vec13P.scalePow2_l1 (v : Vec13P) (k : ℕ) : (v.scalePow2 k).l1 = Nat.shiftLeft v.l1 k := by
  unfold Vec13P.l1 Vec13P.scalePow2
  dsimp only
  have hna : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by
    exact_mod_cast (show ((2 : ℕ) ^ k : ℤ).natAbs = 2 ^ k from Int.natAbs_natCast _)
  simp only [polyL1_C_mul, hna, natShiftLeft_eq]
  ring

lemma Vec13P.add_toVec13 (B : ℕ) (a b : Vec13P) :
    (a.add b).toVec13 B = addVec13 (a.toVec13 B) (b.toVec13 B) := by
  simp [Vec13P.add, Vec13P.toVec13, addVec13]

lemma Vec13P.sub_toVec13 (B : ℕ) (a b : Vec13P) :
    (a.sub b).toVec13 B = subVec13 (a.toVec13 B) (b.toVec13 B) := by
  simp [Vec13P.sub, Vec13P.toVec13, subVec13]

lemma Vec13P.scalePow2_toVec13 (B : ℕ) (v : Vec13P) (k : ℕ) :
    (v.scalePow2 k).toVec13 B = shiftVec13 (v.toVec13 B) k := by
  unfold Vec13P.scalePow2 Vec13P.toVec13 shiftVec13
  by_cases hk : k = 0
  · subst hk; simp [Nat.beq]
  · have hne : Nat.beq k 0 = false := nat_beq_false_of_ne hk
    simp only [hne, Bool.false_eq_true, ↓reduceIte, keval_mul, keval_C, intShiftL_eq]
    congr 1 <;> ring

lemma Vec13P.add_evalR (a b : Vec13P) (u v' w s : ℝ) :
    (a.add b).evalR u v' w s = a.evalR u v' w s + b.evalR u v' w s := by
  simp only [Vec13P.add, Vec13P.evalR, reval_add]; ring

lemma Vec13P.sub_evalR (a b : Vec13P) (u v' w s : ℝ) :
    (a.sub b).evalR u v' w s = a.evalR u v' w s - b.evalR u v' w s := by
  simp only [Vec13P.sub, Vec13P.evalR, reval_sub]; ring

lemma Vec13P.scalePow2_evalR (v : Vec13P) (k : ℕ) (u v' w s : ℝ) :
    (v.scalePow2 k).evalR u v' w s = (2 : ℝ) ^ k * v.evalR u v' w s := by
  simp only [Vec13P.scalePow2, Vec13P.evalR, reval_mul, reval_C, Int.cast_pow, Int.cast_ofNat]; ring

/-- Helper for linear combination `L¹` bound of a degree-12 `S_TAB` slice. -/
private lemma polyL1_lin13 (v : Vec13P) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℤ)
    (h0 : c0.natAbs ≤ 924) (h1 : c1.natAbs ≤ 924) (h2 : c2.natAbs ≤ 924) (h3 : c3.natAbs ≤ 924)
    (h4 : c4.natAbs ≤ 924) (h5 : c5.natAbs ≤ 924) (h6 : c6.natAbs ≤ 924) (h7 : c7.natAbs ≤ 924)
    (h8 : c8.natAbs ≤ 924) (h9 : c9.natAbs ≤ 924) (h10 : c10.natAbs ≤ 924)
    (h11 : c11.natAbs ≤ 924) (h12 : c12.natAbs ≤ 924) :
    polyL1 (C c0 * v.p0 + C c1 * v.p1 + C c2 * v.p2 + C c3 * v.p3 + C c4 * v.p4 + C c5 * v.p5 +
      C c6 * v.p6 + C c7 * v.p7 + C c8 * v.p8 + C c9 * v.p9 + C c10 * v.p10 + C c11 * v.p11 +
      C c12 * v.p12) ≤ 924 * v.l1 := by
  have ha := polyL1_add
  have hm := polyL1_C_mul
  calc polyL1 (C c0 * v.p0 + C c1 * v.p1 + C c2 * v.p2 + C c3 * v.p3 + C c4 * v.p4 + C c5 * v.p5 +
        C c6 * v.p6 + C c7 * v.p7 + C c8 * v.p8 + C c9 * v.p9 + C c10 * v.p10 + C c11 * v.p11 +
        C c12 * v.p12)
      ≤ c0.natAbs * polyL1 v.p0 + c1.natAbs * polyL1 v.p1 + c2.natAbs * polyL1 v.p2 +
        c3.natAbs * polyL1 v.p3 + c4.natAbs * polyL1 v.p4 + c5.natAbs * polyL1 v.p5 +
        c6.natAbs * polyL1 v.p6 + c7.natAbs * polyL1 v.p7 + c8.natAbs * polyL1 v.p8 +
        c9.natAbs * polyL1 v.p9 + c10.natAbs * polyL1 v.p10 + c11.natAbs * polyL1 v.p11 +
        c12.natAbs * polyL1 v.p12 := by
        refine (ha _ _).trans (Nat.add_le_add ?_ (by rw [hm]))
        refine (ha _ _).trans (Nat.add_le_add ?_ (by rw [hm]))
        refine (ha _ _).trans (Nat.add_le_add ?_ (by rw [hm]))
        refine (ha _ _).trans (Nat.add_le_add ?_ (by rw [hm]))
        refine (ha _ _).trans (Nat.add_le_add ?_ (by rw [hm]))
        refine (ha _ _).trans (Nat.add_le_add ?_ (by rw [hm]))
        refine (ha _ _).trans (Nat.add_le_add ?_ (by rw [hm]))
        refine (ha _ _).trans (Nat.add_le_add ?_ (by rw [hm]))
        refine (ha _ _).trans (Nat.add_le_add ?_ (by rw [hm]))
        refine (ha _ _).trans (Nat.add_le_add ?_ (by rw [hm]))
        refine (ha _ _).trans (Nat.add_le_add ?_ (by rw [hm]))
        exact (ha _ _).trans (Nat.add_le_add (by rw [hm]) (by rw [hm]))
    _ ≤ 924 * v.l1 := by
        unfold Vec13P.l1
        have := Nat.mul_le_mul_right (polyL1 v.p0) h0
        have := Nat.mul_le_mul_right (polyL1 v.p1) h1
        have := Nat.mul_le_mul_right (polyL1 v.p2) h2
        have := Nat.mul_le_mul_right (polyL1 v.p3) h3
        have := Nat.mul_le_mul_right (polyL1 v.p4) h4
        have := Nat.mul_le_mul_right (polyL1 v.p5) h5
        have := Nat.mul_le_mul_right (polyL1 v.p6) h6
        have := Nat.mul_le_mul_right (polyL1 v.p7) h7
        have := Nat.mul_le_mul_right (polyL1 v.p8) h8
        have := Nat.mul_le_mul_right (polyL1 v.p9) h9
        have := Nat.mul_le_mul_right (polyL1 v.p10) h10
        have := Nat.mul_le_mul_right (polyL1 v.p11) h11
        have := Nat.mul_le_mul_right (polyL1 v.p12) h12
        linarith

private lemma homog8_lin13 {v : Vec13P} (hh : v.homog8)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℤ) :
    (C c0 * v.p0 + C c1 * v.p1 + C c2 * v.p2 + C c3 * v.p3 + C c4 * v.p4 + C c5 * v.p5 +
      C c6 * v.p6 + C c7 * v.p7 + C c8 * v.p8 + C c9 * v.p9 + C c10 * v.p10 + C c11 * v.p11 +
      C c12 * v.p12).IsHomogeneous 8 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := hh
  exact ((((((((((((isHomog_C_mul c0 h0).add (isHomog_C_mul c1 h1)).add
    (isHomog_C_mul c2 h2)).add (isHomog_C_mul c3 h3)).add (isHomog_C_mul c4 h4)).add
    (isHomog_C_mul c5 h5)).add (isHomog_C_mul c6 h6)).add (isHomog_C_mul c7 h7)).add
    (isHomog_C_mul c8 h8)).add (isHomog_C_mul c9 h9)).add (isHomog_C_mul c10 h10)).add
    (isHomog_C_mul c11 h11)).add (isHomog_C_mul c12 h12)

/-- Exact degree-12 Bernstein basis identity for `S_TAB` on `t = (1 - s)/2`, `sp = (1 + s)/2`. -/
private lemma stab_bern_identity (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 s : ℝ) :
    let t := (1 - s) / 2
    let sp := (1 + s) / 2
    let h0  := a0 - a1 + a2 - a3 + a4 - a5 + a6 - a7 + a8 - a9 + a10 - a11 + a12
    let h12 := a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12
    let h1  := 12 * a0 - 10 * a1 + 8 * a2 - 6 * a3 + 4 * a4 - 2 * a5 + 2 * a7 - 4 * a8 + 6 * a9 - 8 * a10 + 10 * a11 - 12 * a12
    let h11 := 12 * a0 + 10 * a1 + 8 * a2 + 6 * a3 + 4 * a4 + 2 * a5 - 2 * a7 - 4 * a8 - 6 * a9 - 8 * a10 - 10 * a11 - 12 * a12
    let h2  := 66 * a0 - 44 * a1 + 26 * a2 - 12 * a3 + 2 * a4 + 4 * a5 - 6 * a6 + 4 * a7 + 2 * a8 - 12 * a9 + 26 * a10 - 44 * a11 + 66 * a12
    let h10 := 66 * a0 + 44 * a1 + 26 * a2 + 12 * a3 + 2 * a4 - 4 * a5 - 6 * a6 - 4 * a7 + 2 * a8 + 12 * a9 + 26 * a10 + 44 * a11 + 66 * a12
    let h3  := 220 * a0 - 110 * a1 + 40 * a2 - 2 * a3 - 12 * a4 + 10 * a5 - 10 * a7 + 12 * a8 + 2 * a9 - 40 * a10 + 110 * a11 - 220 * a12
    let h9  := 220 * a0 + 110 * a1 + 40 * a2 + 2 * a3 - 12 * a4 - 10 * a5 + 10 * a7 + 12 * a8 - 2 * a9 - 40 * a10 - 110 * a11 - 220 * a12
    let h4  := 495 * a0 - 165 * a1 + 15 * a2 + 27 * a3 - 17 * a4 - 5 * a5 + 15 * a6 - 5 * a7 - 17 * a8 + 27 * a9 + 15 * a10 - 165 * a11 + 495 * a12
    let h8  := 495 * a0 + 165 * a1 + 15 * a2 - 27 * a3 - 17 * a4 + 5 * a5 + 15 * a6 + 5 * a7 - 17 * a8 - 27 * a9 + 15 * a10 + 165 * a11 + 495 * a12
    let h5  := 792 * a0 - 132 * a1 - 48 * a2 + 36 * a3 + 8 * a4 - 20 * a5 + 20 * a7 - 8 * a8 - 36 * a9 + 48 * a10 + 132 * a11 - 792 * a12
    let h7  := 792 * a0 + 132 * a1 - 48 * a2 - 36 * a3 + 8 * a4 + 20 * a5 - 20 * a7 - 8 * a8 + 36 * a9 + 48 * a10 - 132 * a11 - 792 * a12
    let h6  := 924 * a0 - 84 * a2 + 28 * a4 - 20 * a6 + 28 * a8 - 84 * a10 + 924 * a12
    h0 * t ^ 12 + h1 * t ^ 11 * sp + h2 * t ^ 10 * sp ^ 2 + h3 * t ^ 9 * sp ^ 3 +
    h4 * t ^ 8 * sp ^ 4 + h5 * t ^ 7 * sp ^ 5 + h6 * t ^ 6 * sp ^ 6 + h7 * t ^ 5 * sp ^ 7 +
    h8 * t ^ 4 * sp ^ 8 + h9 * t ^ 3 * sp ^ 9 + h10 * t ^ 2 * sp ^ 10 + h11 * t * sp ^ 11 +
    h12 * sp ^ 12 =
    a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 + a5 * s ^ 5 + a6 * s ^ 6 +
    a7 * s ^ 7 + a8 * s ^ 8 + a9 * s ^ 9 + a10 * s ^ 10 + a11 * s ^ 11 + a12 * s ^ 12 := by
  dsimp only
  ring

private lemma if_not_and_eq_true {a b c : Bool} (h : (if !(a && b) then false else c) = true) :
    a = true ∧ b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> simp_all

set_option maxHeartbeats 800000 in
/-- **Master `S_TAB` soundness**: if `checkBernSlices` passes on `v.toVec13 B` with `2 * (924 * M) < 2^B`
and `v.l1 ≤ M`, then `v.evalR u v' w s ≥ 0` on `u, v', w ≥ 0`, `s ∈ [-1, 1]`. -/
theorem checkBernSlices_sound {B : ℕ} (hB : 1 ≤ B) (v : Vec13P) (hh : v.homog8)
    {M : ℕ} (hL1 : v.l1 ≤ M) (hM : 2 * (924 * M) < 2 ^ B)
    (hok : checkBernSlices (mkCtx2D B).TOP (v.toVec13 B) = true) :
    ∀ u v' w s : ℝ, 0 ≤ u → 0 ≤ v' → 0 ≤ w → -1 ≤ s → s ≤ 1 → 0 ≤ v.evalR u v' w s := by
  unfold checkBernSlices at hok
  dsimp only [Vec13P.toVec13] at hok
  obtain ⟨ok0, ok12, hok⟩ := if_not_and_eq_true hok
  obtain ⟨ok1, ok11, hok⟩ := if_not_and_eq_true hok
  obtain ⟨ok2, ok10, hok⟩ := if_not_and_eq_true hok
  obtain ⟨ok3, ok9, hok⟩ := if_not_and_eq_true hok
  obtain ⟨ok4, ok8, hok⟩ := if_not_and_eq_true hok
  obtain ⟨ok5, ok7, ok6⟩ := if_not_and_eq_true hok
  simp only [int_add_eq, int_sub_eq, int_neg_eq] at ok0 ok12
  simp only [int_add_eq, int_sub_eq, int_mul_eq] at ok1 ok2 ok3 ok4 ok5 ok6 ok7 ok8 ok9 ok10 ok11
  have slice_nn :
      ∀ (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℤ) (z : ℤ),
      c0.natAbs ≤ 924 → c1.natAbs ≤ 924 → c2.natAbs ≤ 924 → c3.natAbs ≤ 924 →
      c4.natAbs ≤ 924 → c5.natAbs ≤ 924 → c6.natAbs ≤ 924 → c7.natAbs ≤ 924 →
      c8.natAbs ≤ 924 → c9.natAbs ≤ 924 → c10.natAbs ≤ 924 → c11.natAbs ≤ 924 →
      c12.natAbs ≤ 924 →
      c0 * keval B v.p0 + c1 * keval B v.p1 + c2 * keval B v.p2 + c3 * keval B v.p3 +
      c4 * keval B v.p4 + c5 * keval B v.p5 + c6 * keval B v.p6 + c7 * keval B v.p7 +
      c8 * keval B v.p8 + c9 * keval B v.p9 + c10 * keval B v.p10 + c11 * keval B v.p11 +
      c12 * keval B v.p12 = z →
      checkPackedNonneg (mkCtx2D B).TOP z = true →
      ∀ u v' w : ℝ, 0 ≤ u → 0 ≤ v' → 0 ≤ w →
        0 ≤ (c0 : ℝ) * reval u v' w v.p0 + (c1 : ℝ) * reval u v' w v.p1 +
            (c2 : ℝ) * reval u v' w v.p2 + (c3 : ℝ) * reval u v' w v.p3 +
            (c4 : ℝ) * reval u v' w v.p4 + (c5 : ℝ) * reval u v' w v.p5 +
            (c6 : ℝ) * reval u v' w v.p6 + (c7 : ℝ) * reval u v' w v.p7 +
            (c8 : ℝ) * reval u v' w v.p8 + (c9 : ℝ) * reval u v' w v.p9 +
            (c10 : ℝ) * reval u v' w v.p10 + (c11 : ℝ) * reval u v' w v.p11 +
            (c12 : ℝ) * reval u v' w v.p12 := by
    intro c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 z
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hz hcz u v' w hu hv' hw
    set H : P3 := C c0 * v.p0 + C c1 * v.p1 + C c2 * v.p2 + C c3 * v.p3 + C c4 * v.p4 +
      C c5 * v.p5 + C c6 * v.p6 + C c7 * v.p7 + C c8 * v.p8 + C c9 * v.p9 + C c10 * v.p10 +
      C c11 * v.p11 + C c12 * v.p12
    have hH : H.IsHomogeneous 8 := homog8_lin13 hh c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
    have hHL1 : polyL1 H ≤ 924 * M :=
      (polyL1_lin13 v c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
        hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12).trans (Nat.mul_le_mul_left 924 hL1)
    have hkev : keval B H = z := by
      simp only [H, keval_add, keval_mul, keval_C]; exact hz
    have hnn := homog8_reval_nonneg_of_check hB H hH hHL1 hM (by rw [hkev]; exact hcz) hu hv' hw
    simpa only [H, reval_add, reval_mul, reval_C] using hnn
  intro u v' w s hu hv' hw hs1 hs2
  have hn0  := slice_nn 1 (-1) 1 (-1) 1 (-1) 1 (-1) 1 (-1) 1 (-1) 1 _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok0 u v' w hu hv' hw
  have hn12 := slice_nn 1 1 1 1 1 1 1 1 1 1 1 1 1 _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok12 u v' w hu hv' hw
  have hn1  := slice_nn 12 (-10) 8 (-6) 4 (-2) 0 2 (-4) 6 (-8) 10 (-12) _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok1 u v' w hu hv' hw
  have hn11 := slice_nn 12 10 8 6 4 2 0 (-2) (-4) (-6) (-8) (-10) (-12) _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok11 u v' w hu hv' hw
  have hn2  := slice_nn 66 (-44) 26 (-12) 2 4 (-6) 4 2 (-12) 26 (-44) 66 _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok2 u v' w hu hv' hw
  have hn10 := slice_nn 66 44 26 12 2 (-4) (-6) (-4) 2 12 26 44 66 _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok10 u v' w hu hv' hw
  have hn3  := slice_nn 220 (-110) 40 (-2) (-12) 10 0 (-10) 12 2 (-40) 110 (-220) _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok3 u v' w hu hv' hw
  have hn9  := slice_nn 220 110 40 2 (-12) (-10) 0 10 12 (-2) (-40) (-110) (-220) _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok9 u v' w hu hv' hw
  have hn4  := slice_nn 495 (-165) 15 27 (-17) (-5) 15 (-5) (-17) 27 15 (-165) 495 _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok4 u v' w hu hv' hw
  have hn8  := slice_nn 495 165 15 (-27) (-17) 5 15 5 (-17) (-27) 15 165 495 _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok8 u v' w hu hv' hw
  have hn5  := slice_nn 792 (-132) (-48) 36 8 (-20) 0 20 (-8) (-36) 48 132 (-792) _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok5 u v' w hu hv' hw
  have hn7  := slice_nn 792 132 (-48) (-36) 8 20 0 (-20) (-8) 36 48 (-132) (-792) _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok7 u v' w hu hv' hw
  have hn6  := slice_nn 924 0 (-84) 0 28 0 (-20) 0 28 0 (-84) 0 924 _
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by ring) ok6 u v' w hu hv' hw
  have hid := stab_bern_identity (reval u v' w v.p0) (reval u v' w v.p1) (reval u v' w v.p2)
    (reval u v' w v.p3) (reval u v' w v.p4) (reval u v' w v.p5) (reval u v' w v.p6)
    (reval u v' w v.p7) (reval u v' w v.p8) (reval u v' w v.p9) (reval u v' w v.p10)
    (reval u v' w v.p11) (reval u v' w v.p12) s
  dsimp only at hid
  unfold Vec13P.evalR
  rw [← hid]
  have ht : 0 ≤ (1 - s) / 2 := by linarith
  have hsp : 0 ≤ (1 + s) / 2 := by linarith
  have h0' : 0 ≤ reval u v' w v.p0 - reval u v' w v.p1 + reval u v' w v.p2 - reval u v' w v.p3 +
      reval u v' w v.p4 - reval u v' w v.p5 + reval u v' w v.p6 - reval u v' w v.p7 +
      reval u v' w v.p8 - reval u v' w v.p9 + reval u v' w v.p10 - reval u v' w v.p11 +
      reval u v' w v.p12 := by push_cast at hn0; linarith
  have h12' : 0 ≤ reval u v' w v.p0 + reval u v' w v.p1 + reval u v' w v.p2 + reval u v' w v.p3 +
      reval u v' w v.p4 + reval u v' w v.p5 + reval u v' w v.p6 + reval u v' w v.p7 +
      reval u v' w v.p8 + reval u v' w v.p9 + reval u v' w v.p10 + reval u v' w v.p11 +
      reval u v' w v.p12 := by push_cast at hn12; linarith
  have h1' : 0 ≤ 12 * reval u v' w v.p0 - 10 * reval u v' w v.p1 + 8 * reval u v' w v.p2 -
      6 * reval u v' w v.p3 + 4 * reval u v' w v.p4 - 2 * reval u v' w v.p5 +
      2 * reval u v' w v.p7 - 4 * reval u v' w v.p8 + 6 * reval u v' w v.p9 -
      8 * reval u v' w v.p10 + 10 * reval u v' w v.p11 - 12 * reval u v' w v.p12 := by
    push_cast at hn1; linarith
  have h11' : 0 ≤ 12 * reval u v' w v.p0 + 10 * reval u v' w v.p1 + 8 * reval u v' w v.p2 +
      6 * reval u v' w v.p3 + 4 * reval u v' w v.p4 + 2 * reval u v' w v.p5 -
      2 * reval u v' w v.p7 - 4 * reval u v' w v.p8 - 6 * reval u v' w v.p9 -
      8 * reval u v' w v.p10 - 10 * reval u v' w v.p11 - 12 * reval u v' w v.p12 := by
    push_cast at hn11; linarith
  have h2' : 0 ≤ 66 * reval u v' w v.p0 - 44 * reval u v' w v.p1 + 26 * reval u v' w v.p2 -
      12 * reval u v' w v.p3 + 2 * reval u v' w v.p4 + 4 * reval u v' w v.p5 -
      6 * reval u v' w v.p6 + 4 * reval u v' w v.p7 + 2 * reval u v' w v.p8 -
      12 * reval u v' w v.p9 + 26 * reval u v' w v.p10 - 44 * reval u v' w v.p11 +
      66 * reval u v' w v.p12 := by push_cast at hn2; linarith
  have h10' : 0 ≤ 66 * reval u v' w v.p0 + 44 * reval u v' w v.p1 + 26 * reval u v' w v.p2 +
      12 * reval u v' w v.p3 + 2 * reval u v' w v.p4 - 4 * reval u v' w v.p5 -
      6 * reval u v' w v.p6 - 4 * reval u v' w v.p7 + 2 * reval u v' w v.p8 +
      12 * reval u v' w v.p9 + 26 * reval u v' w v.p10 + 44 * reval u v' w v.p11 +
      66 * reval u v' w v.p12 := by push_cast at hn10; linarith
  have h3' : 0 ≤ 220 * reval u v' w v.p0 - 110 * reval u v' w v.p1 + 40 * reval u v' w v.p2 -
      2 * reval u v' w v.p3 - 12 * reval u v' w v.p4 + 10 * reval u v' w v.p5 -
      10 * reval u v' w v.p7 + 12 * reval u v' w v.p8 + 2 * reval u v' w v.p9 -
      40 * reval u v' w v.p10 + 110 * reval u v' w v.p11 - 220 * reval u v' w v.p12 := by
    push_cast at hn3; linarith
  have h9' : 0 ≤ 220 * reval u v' w v.p0 + 110 * reval u v' w v.p1 + 40 * reval u v' w v.p2 +
      2 * reval u v' w v.p3 - 12 * reval u v' w v.p4 - 10 * reval u v' w v.p5 +
      10 * reval u v' w v.p7 + 12 * reval u v' w v.p8 - 2 * reval u v' w v.p9 -
      40 * reval u v' w v.p10 - 110 * reval u v' w v.p11 - 220 * reval u v' w v.p12 := by
    push_cast at hn9; linarith
  have h4' : 0 ≤ 495 * reval u v' w v.p0 - 165 * reval u v' w v.p1 + 15 * reval u v' w v.p2 +
      27 * reval u v' w v.p3 - 17 * reval u v' w v.p4 - 5 * reval u v' w v.p5 +
      15 * reval u v' w v.p6 - 5 * reval u v' w v.p7 - 17 * reval u v' w v.p8 +
      27 * reval u v' w v.p9 + 15 * reval u v' w v.p10 - 165 * reval u v' w v.p11 +
      495 * reval u v' w v.p12 := by push_cast at hn4; linarith
  have h8' : 0 ≤ 495 * reval u v' w v.p0 + 165 * reval u v' w v.p1 + 15 * reval u v' w v.p2 -
      27 * reval u v' w v.p3 - 17 * reval u v' w v.p4 + 5 * reval u v' w v.p5 +
      15 * reval u v' w v.p6 + 5 * reval u v' w v.p7 - 17 * reval u v' w v.p8 -
      27 * reval u v' w v.p9 + 15 * reval u v' w v.p10 + 165 * reval u v' w v.p11 +
      495 * reval u v' w v.p12 := by push_cast at hn8; linarith
  have h5' : 0 ≤ 792 * reval u v' w v.p0 - 132 * reval u v' w v.p1 - 48 * reval u v' w v.p2 +
      36 * reval u v' w v.p3 + 8 * reval u v' w v.p4 - 20 * reval u v' w v.p5 +
      20 * reval u v' w v.p7 - 8 * reval u v' w v.p8 - 36 * reval u v' w v.p9 +
      48 * reval u v' w v.p10 + 132 * reval u v' w v.p11 - 792 * reval u v' w v.p12 := by
    push_cast at hn5; linarith
  have h7' : 0 ≤ 792 * reval u v' w v.p0 + 132 * reval u v' w v.p1 - 48 * reval u v' w v.p2 -
      36 * reval u v' w v.p3 + 8 * reval u v' w v.p4 + 20 * reval u v' w v.p5 -
      20 * reval u v' w v.p7 - 8 * reval u v' w v.p8 + 36 * reval u v' w v.p9 +
      48 * reval u v' w v.p10 - 132 * reval u v' w v.p11 - 792 * reval u v' w v.p12 := by
    push_cast at hn7; linarith
  have h6' : 0 ≤ 924 * reval u v' w v.p0 - 84 * reval u v' w v.p2 + 28 * reval u v' w v.p4 -
      20 * reval u v' w v.p6 + 28 * reval u v' w v.p8 - 84 * reval u v' w v.p10 +
      924 * reval u v' w v.p12 := by push_cast at hn6; linarith
  positivity

end YuQ9.Cert.Poly3D


