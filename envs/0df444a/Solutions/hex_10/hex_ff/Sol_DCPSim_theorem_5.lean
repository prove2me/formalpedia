-- Prove2me | solution 1 for DCPSim.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:48:30.862496+00:00
-- url     : https://prove2.me/submissions/c86284be-3848-4e54-8ca5-4d6d69885e58

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Theorems.hex_a7.hex_38.Thm_DCPSim_theorem_A_1
import Theorems.hex_73.hex_91.Thm_DCPSim_corollary_A_1
import Theorems.hex_7d.hex_cd.Thm_DCPSim_theorem_A_4
import Theorems.hex_57.hex_4a.Thm_DCPSim_proposition_2
import Theorems.hex_33.hex_0e.Thm_DCPSim_proposition_D_1

open DCPSim

namespace P2M_thm5

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  revert t
  decide

/-- `a ↦ 2a` from `ℤ₄` to `ℤ₈`. -/
def phi2 : ZMod 4 →+ ZMod 8 :=
  AddMonoidHom.mk' (fun a => 2 * ((a.val : ℕ) : ZMod 8)) (by decide)

/-- `a ↦ 4a` from `𝔽₂` to `ℤ₈`. -/
def phi4 : ZMod 2 →+ ZMod 8 :=
  AddMonoidHom.mk' (fun a => 4 * ((a.val : ℕ) : ZMod 8)) (by decide)

lemma phi2_apply (a : ZMod 4) : phi2 a = 2 * ((a.val : ℕ) : ZMod 8) := rfl

lemma phi4_apply (a : ZMod 2) : phi4 a = 4 * ((a.val : ℕ) : ZMod 8) := rfl

lemma bit_quad (s t : ZMod 2) :
    (4 : ZMod 8) * bitCast s * bitCast t = 2 * bitCast s + 2 * bitCast t - 2 * bitCast (s + t) := by
  revert s t
  decide

lemma bitCast_mul8 (u v : ZMod 2) : (bitCast (u * v) : ZMod 8) = bitCast u * bitCast v := by
  revert u v
  decide

lemma bitCast_add_two (s t : ZMod 2) :
    (2 : ZMod 8) * bitCast (s + t) = 2 * bitCast s + 2 * bitCast t - 4 * bitCast s * bitCast t := by
  revert s t
  decide

lemma bitCast_add_four (u v : ZMod 2) :
    (4 : ZMod 8) * bitCast (u + v) = 4 * bitCast u + 4 * bitCast v := by
  revert u v
  decide

lemma four_bitCast_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (4 : ZMod 8) * bitCast (∑ i ∈ s, f i) = ∑ i ∈ s, 4 * bitCast (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitCast]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bitCast_add_four, ih]

/-- `2·[t₁ ⊕ ⋯ ⊕ t_k] = 2∑tᵢ − 2∑_{i ≠ j} tᵢtⱼ (mod 8)`. -/
lemma two_bitCast_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod 2) :
    (2 : ZMod 8) * bitCast (∑ i ∈ s, f i) = ∑ i ∈ s, 2 * bitCast (f i) -
      2 * ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then bitCast (f i) * bitCast (f j) else 0) := by
  induction s using Finset.induction_on with
  | empty => simp [bitCast]
  | insert a s ha ih =>
      set B : ι → ZMod 8 := fun i => bitCast (f i) with hB
      have hQ : ∑ i ∈ insert a s, ∑ j ∈ insert a s, (if i ≠ j then B i * B j else 0) =
          ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then B i * B j else 0) +
            2 * ∑ j ∈ s, B a * B j := by
        rw [Finset.sum_insert ha, Finset.sum_insert ha, if_neg (not_not.mpr rfl), zero_add]
        have e1 : ∀ i ∈ s, (∑ j ∈ insert a s, (if i ≠ j then B i * B j else 0)) =
            B i * B a + ∑ j ∈ s, (if i ≠ j then B i * B j else 0) := by
          intro i hi
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          rw [Finset.sum_insert ha, if_pos hia]
        have e2 : (∑ j ∈ s, (if a ≠ j then B a * B j else 0)) = ∑ j ∈ s, B a * B j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have haj : a ≠ j := fun h => ha (h ▸ hj)
          rw [if_pos haj]
        rw [Finset.sum_congr rfl e1, e2, Finset.sum_add_distrib]
        have e3 : ∑ i ∈ s, B i * B a = ∑ j ∈ s, B a * B j :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [e3]
        ring
      have hlin : (4 : ZMod 8) * B a * bitCast (∑ i ∈ s, f i) = 4 * ∑ j ∈ s, B a * B j := by
        rw [mul_comm (4 : ZMod 8), mul_assoc, four_bitCast_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB]
        ring
      rw [Finset.sum_insert ha]
      show 2 * bitCast (f a + ∑ i ∈ s, f i) = ∑ i ∈ insert a s, 2 * B i -
        2 * ∑ i ∈ insert a s, ∑ j ∈ insert a s, (if i ≠ j then B i * B j else 0)
      rw [bitCast_add_two, ih, hQ, Finset.sum_insert ha]
      change 2 * B a + (∑ i ∈ s, 2 * B i - 2 * ∑ i ∈ s, ∑ j ∈ s, (if i ≠ j then B i * B j else 0)) -
        4 * B a * bitCast (∑ i ∈ s, f i) = _
      rw [hlin]
      ring

lemma two_val_add (a b : ZMod 4) :
    (2 : ZMod 8) * (((a + b).val : ℕ) : ZMod 8) = 2 * ((a.val : ℕ) : ZMod 8) + 2 * ((b.val : ℕ) : ZMod 8) := by
  revert a b
  decide

lemma four_val_add (a b : ZMod 2) :
    (4 : ZMod 8) * (((a + b).val : ℕ) : ZMod 8) = 4 * ((a.val : ℕ) : ZMod 8) + 4 * ((b.val : ℕ) : ZMod 8) := by
  revert a b
  decide

lemma two_val_nsmul (k : ℕ) (a : ZMod 4) :
    (2 : ZMod 8) * (((((k : ZMod 4) * a).val : ℕ) : ZMod 8)) =
      (k : ZMod 8) * (2 * ((a.val : ℕ) : ZMod 8)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      push_cast
      rw [add_mul, one_mul, two_val_add, ih]
      ring

lemma four_val_nsmul (k : ℕ) (a : ZMod 2) :
    (4 : ZMod 8) * (((((k : ZMod 2) * a).val : ℕ) : ZMod 8)) =
      (k : ZMod 8) * (4 * ((a.val : ℕ) : ZMod 8)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      push_cast
      rw [add_mul, one_mul, four_val_add, ih]
      ring

lemma sum_ne_eq {n : ℕ} (g : Fin n → Fin n → ZMod 8) (hg : ∀ i j, g i j = g j i) :
    ∑ i, ∑ j, (if i ≠ j then g i j else 0) = 2 * ∑ i, ∑ j, (if i < j then g i j else 0) := by
  have e1 : ∀ i j, (if i ≠ j then g i j else 0) =
      (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos (ne_of_lt h), if_pos h, if_neg (not_lt.mpr h.le), add_zero]
    · subst h
      simp
    · rw [if_pos (ne_of_gt h), if_neg (not_lt.mpr h.le), if_pos h, zero_add]
  simp only [e1, Finset.sum_add_distrib]
  have e2 : ∑ i, ∑ j, (if j < i then g i j else 0) = ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hg]
  rw [e2]
  ring

lemma cliff_zero {n : ℕ} (c : ZMod 8) : IsCliffordPP (fun _ : Bits n => c) :=
  ⟨c, 0, 0, fun x => by simp [bitCast]⟩

lemma cliff_add {n : ℕ} (f g : Bits n → ZMod 8) (hf : IsCliffordPP f) (hg : IsCliffordPP g) :
    IsCliffordPP (fun x => f x + g x) := by
  obtain ⟨d₀, α, β, hf⟩ := hf
  obtain ⟨d₀', α', β', hg⟩ := hg
  refine ⟨d₀ + d₀', α + α', β + β', fun x => ?_⟩
  have k1 : (2 : ZMod 8) * ∑ i, (((α + α') i).val : ZMod 8) * bitCast (x i) =
      2 * ∑ i, ((α i).val : ZMod 8) * bitCast (x i) +
        2 * ∑ i, ((α' i).val : ZMod 8) * bitCast (x i) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply]
    have := two_val_add (α i) (α' i)
    linear_combination bitCast (x i) * this
  have k2 : (4 : ZMod 8) * ∑ i, ∑ j, (if i < j then (((β + β') i j).val : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) =
      4 * ∑ i, ∑ j, (if i < j then ((β i j).val : ZMod 8) * bitCast (x i) * bitCast (x j) else 0) +
      4 * ∑ i, ∑ j, (if i < j then ((β' i j).val : ZMod 8) * bitCast (x i) * bitCast (x j)
        else 0) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Pi.add_apply]
      have := four_val_add (β i j) (β' i j)
      linear_combination bitCast (x i) * bitCast (x j) * this
    · ring
  show f x + g x = _
  rw [hf x, hg x, k1, k2]
  ring

lemma cliff_smul {n : ℕ} (k : ℕ) (f : Bits n → ZMod 8) (hf : IsCliffordPP f) :
    IsCliffordPP (fun x => (k : ZMod 8) * f x) := by
  obtain ⟨d₀, α, β, hf⟩ := hf
  refine ⟨k * d₀, fun i => (k : ZMod 4) * α i, fun i j => (k : ZMod 2) * β i j, fun x => ?_⟩
  have k1 : (2 : ZMod 8) * ∑ i, ((((k : ZMod 4) * α i)).val : ZMod 8) * bitCast (x i) =
      (k : ZMod 8) * (2 * ∑ i, ((α i).val : ZMod 8) * bitCast (x i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := two_val_nsmul k (α i)
    linear_combination bitCast (x i) * this
  have k2 : (4 : ZMod 8) * ∑ i, ∑ j, (if i < j then ((((k : ZMod 2) * β i j)).val : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) =
      (k : ZMod 8) * (4 * ∑ i, ∑ j, (if i < j then ((β i j).val : ZMod 8) * bitCast (x i) *
        bitCast (x j) else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have := four_val_nsmul k (β i j)
      linear_combination bitCast (x i) * bitCast (x j) * this
    · ring
  show (k : ZMod 8) * f x = _
  rw [hf x, k1, k2]
  ring

lemma cliff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Bits n → ZMod 8)
    (hF : ∀ i ∈ s, IsCliffordPP (F i)) : IsCliffordPP (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cliff_zero (n := n) 0
  | insert a s ha ih =>
      have h1 := cliff_add (F a) _ (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h1

lemma cliff_parity {n : ℕ} (u : Bits n) : IsCliffordPP (fun x => 2 * bitCast (dot u x)) := by
  classical
  refine ⟨0, fun i => bitCast (u i), fun i j => u i * u j, fun x => ?_⟩
  show 2 * bitCast (∑ i, u i * x i) = _
  rw [two_bitCast_sum]
  have e1 : ∀ i, (2 : ZMod 8) * bitCast (u i * x i) =
      2 * (((bitCast (u i) : ZMod 4).val : ℕ) : ZMod 8) * bitCast (x i) := by
    intro i
    generalize u i = a
    generalize x i = b
    revert a b
    decide
  have e2 := sum_ne_eq (fun i j => (bitCast (u i * x i) : ZMod 8) * bitCast (u j * x j))
    (fun i j => mul_comm _ _)
  rw [e2]
  have e3 : ∀ i j, (4 : ZMod 8) * (bitCast (u i * x i) * bitCast (u j * x j)) =
      4 * ((((u i * u j).val : ℕ) : ZMod 8) * bitCast (x i) * bitCast (x j)) := by
    intro i j
    generalize u i = a
    generalize u j = b
    generalize x i = c
    generalize x j = e
    revert a b c e
    decide
  rw [Finset.mul_sum (s := Finset.univ) (a := (2 : ZMod 8)) (f := fun i =>
      ((bitCast (u i) : ZMod 4).val : ZMod 8) * bitCast (x i))]
  simp only [e1]
  have e4 : (2 : ZMod 8) * (2 * ∑ i, ∑ j, (if i < j then (bitCast (u i * x i) : ZMod 8) *
      bitCast (u j * x j) else 0)) = 4 * ∑ i, ∑ j, (if i < j then (((u i * u j).val : ℕ) : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) := by
    rw [← mul_assoc, show (2 : ZMod 8) * 2 = 4 by norm_num, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact e3 i j
    · ring
  rw [e4]
  have e5 : (4 : ZMod 8) = -4 := by decide
  conv_lhs => rw [show ∀ a b : ZMod 8, a - b = a + (-1) * b from fun a b => by ring]
  rw [show (-1 : ZMod 8) * (4 * ∑ i, ∑ j, (if i < j then (((u i * u j).val : ℕ) : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0)) = 4 * ∑ i, ∑ j, (if i < j then
      (((u i * u j).val : ℕ) : ZMod 8) * bitCast (x i) * bitCast (x j) else 0) by
    rw [← mul_assoc, show (-1 : ZMod 8) * 4 = 4 by decide]]
  ring

lemma dot_eb {n : ℕ} (i : Fin n) (x : Bits n) : dot (eb i) x = x i := by
  unfold dot eb
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma dot_add_left {n : ℕ} (u v x : Bits n) : dot (u + v) x = dot u x + dot v x := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_mul]

lemma omega8_prim : IsPrimitiveRoot ω8 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have e : ω8 = Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
    unfold ω8
    congr 1
    push_cast
    ring
  rw [e]
  exact h

lemma w8_add (a b : ZMod 8) : w8 (a + b) = w8 a * w8 b := by
  unfold w8
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ omega8_prim.pow_eq_one).symm

lemma w8_inj {a b : ZMod 8} (h : w8 a = w8 b) : a = b := by
  unfold w8 at h
  exact ZMod.val_injective 8 (omega8_prim.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

lemma norm_ω8 : ‖ω8‖ = 1 := by
  unfold ω8
  have : (Real.pi / 4 * Complex.I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_w8 (a : ZMod 8) : ‖w8 a‖ = 1 := by
  unfold w8
  rw [norm_pow, norm_ω8, one_pow]

lemma w8_zero : w8 0 = 1 := by simp [w8]

lemma w8_mul_conj (a : ZMod 8) : w8 a * (starRingEnd ℂ) (w8 a) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_w8]
  simp

lemma conj_w8 (a : ZMod 8) : (starRingEnd ℂ) (w8 a) = w8 (-a) := by
  have h1 := w8_mul_conj a
  have h2 : w8 a * w8 (-a) = 1 := by rw [← w8_add, add_neg_cancel, w8_zero]
  have hne : w8 a ≠ 0 := by
    intro h; have := norm_w8 a; rw [h, norm_zero] at this; exact zero_ne_one this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma ω8_sq : ω8 ^ 2 = Complex.I := by
  unfold ω8
  rw [← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = (Real.pi / 2 : ℝ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

lemma I_pow_eq_w8 (k : ℕ) : Complex.I ^ k = w8 (2 * (k : ZMod 8)) := by
  unfold w8
  rw [← ω8_sq, ← pow_mul]
  rw [pow_eq_pow_mod _ omega8_prim.pow_eq_one]
  congr 1
  rw [ZMod.val_mul, ZMod.val_natCast]
  have : (2 : ZMod 8).val = 2 := rfl
  rw [this]
  omega

lemma neg_one_pow_eq_w8 (t : ZMod 2) : (-1 : ℂ) ^ t.val = w8 (4 * bitCast t) := by
  rcases zmod2_cases t with rfl | rfl
  · simp [w8, bitCast]
  · have h4 : ((4 : ZMod 8) * bitCast (1 : ZMod 2)).val = 4 := by decide
    unfold w8
    rw [h4]
    have : ω8 ^ 4 = -1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ω8_sq, Complex.I_sq]
    rw [this, show (1 : ZMod 2).val = 1 from rfl, pow_one]

lemma I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

lemma neg_one_pow_add (s t : ZMod 2) :
    (-1 : ℂ) ^ (s + t).val = (-1 : ℂ) ^ s.val * (-1 : ℂ) ^ t.val := by
  rw [ZMod.val_add, ← pow_add, ← neg_one_pow_eq_pow_mod_two]

lemma Xs_apply {n : ℕ} (a : Bits n) (y z : Bits n) : Xs a y z = if y = z + a then 1 else 0 := rfl

lemma exp_mul_conj (θ : ℝ) :
    Complex.exp (θ * Complex.I) * (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  simp

lemma w8_ne_zero (a : ZMod 8) : w8 a ≠ 0 := by
  intro h
  have := norm_w8 a
  rw [h, norm_zero] at this
  exact zero_ne_one this

lemma ω8_pow_four : ω8 ^ 4 = -1 := by
  unfold ω8
  rw [← Complex.exp_nat_mul]
  have : ((4 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

lemma w8_four_bitCast (μ : ZMod 2) : w8 (4 * bitCast μ) = (-1 : ℂ) ^ μ.val := by
  rcases zmod2_cases μ with rfl | rfl
  · have h0 : ((4 : ZMod 8) * bitCast (0 : ZMod 2)).val = 0 := by decide
    simp only [w8]
    rw [h0, ZMod.val_zero, pow_zero, pow_zero]
  · have h4 : ((4 : ZMod 8) * bitCast (1 : ZMod 2)).val = 4 := by decide
    simp only [w8]
    rw [h4, ω8_pow_four, show (1 : ZMod 2).val = 1 from rfl, pow_one]

lemma add_self_bits {n : ℕ} (z : Bits n) : z + z = 0 := by
  funext i
  have h : ∀ t : ZMod 2, t + t = 0 := by decide
  simpa using h (z i)

lemma Xs_mulVec {n : ℕ} (m : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    (Xs m).mulVec ψ y = ψ (y + m) := by
  unfold Xs
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + m)]
  · have h : y = y + m + m := by rw [add_assoc, add_self_bits, add_zero]
    rw [if_pos h, one_mul]
  · intro x _ hx
    have h : ¬ y = x + m := by
      intro h
      apply hx
      rw [h, add_assoc, add_self_bits, add_zero]
    rw [if_neg h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma neg_one_pow_inj (a b : ZMod 2) (h : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val) : a = b := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · rw [ZMod.val_zero, h1] at h
    norm_num at h
  · rw [ZMod.val_zero, h1] at h
    norm_num at h
  · rfl

lemma vnorm_smul {n : ℕ} (a : ℂ) (ψ : Bits n → ℂ) : vnorm (a • ψ) = ‖a‖ * vnorm ψ := by
  unfold vnorm
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma sum_indicator_const {n : ℕ} (T : Set (Bits n)) (r : ℝ) :
    ∑ y, T.indicator (fun _ => r) y = (T.ncard : ℝ) * r := by
  classical
  simp only [Set.indicator_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Set.filter_mem_univ_eq_toFinset, Set.ncard_eq_toFinset_card']

lemma vnorm_ppVec {n : ℕ} (T : Set (Bits n)) (hT : T.Nonempty) (q : Bits n → ZMod 8) :
    vnorm (ppVec T q) = 1 := by
  unfold vnorm ppVec
  have hN : 0 < T.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hT
  have h : ∀ y, ‖T.indicator (fun x => ((Real.sqrt (T.ncard : ℝ))⁻¹ : ℂ) * w8 (q x)) y‖ ^ 2 =
      T.indicator (fun _ => ((T.ncard : ℝ))⁻¹) y := by
    intro y
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, norm_mul, norm_w8, mul_one, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero]
      ring
  simp_rw [h]
  rw [sum_indicator_const, mul_inv_cancel₀ (by exact_mod_cast hN.ne'), Real.sqrt_one]

lemma third_add_four {n : ℕ} (p : Bits n → ZMod 8) (hp : IsThirdOrderPP p) (μ c : ZMod 2)
    (z : Bits n) :
    IsThirdOrderPP (fun y => p y + 4 * bitCast μ * bitCast (dot z y + c)) := by
  obtain ⟨d, a, b, cc, h⟩ := hp
  refine ⟨d + 4 * bitCast μ * bitCast c, fun i => a i + 4 * bitCast μ * bitCast (z i), b, cc, ?_⟩
  intro x
  have h1 : (4 : ZMod 8) * bitCast (dot z x + c) =
      (∑ i, 4 * (bitCast (z i) * bitCast (x i))) + 4 * bitCast c := by
    rw [bitCast_add_four]
    unfold dot
    rw [four_bitCast_sum]
    simp only [bitCast_mul8]
  have key : (4 : ZMod 8) * bitCast μ * bitCast (dot z x + c) =
      4 * bitCast μ * bitCast c + ∑ i, 4 * bitCast μ * bitCast (z i) * bitCast (x i) := by
    rw [show (4 : ZMod 8) * bitCast μ * bitCast (dot z x + c) =
      bitCast μ * (4 * bitCast (dot z x + c)) by ring, h1, mul_add, Finset.mul_sum]
    have e : ∀ i, (bitCast μ : ZMod 8) * (4 * (bitCast (z i) * bitCast (x i))) =
        4 * bitCast μ * bitCast (z i) * bitCast (x i) := fun i => by ring
    simp only [e]
    ring
  simp only [h x, key, add_mul, Finset.sum_add_distrib]
  ring

/-- `π(U)` is the `X` part of a normal form of the DCP operator `U`. -/
lemma piX_spec {n : ℕ} (U : Mat n) (hU : IsDCP U) :
    ∃ (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      IsSymZD M ∧ U = nfOp k s M (piX U) := by
  obtain ⟨p, hp, _⟩ := proposition_2 U hU
  have hex : ∃ x : Bits n, ∃ (k : ZMod 8) (s : Fin n → ZMod 4)
      (M : Matrix (Fin n) (Fin n) (ZMod 2)), IsSymZD M ∧ U = nfOp k s M x :=
    ⟨p.2.2.2, p.1, p.2.1, p.2.2.1, hp.1, hp.2⟩
  exact Classical.epsilon_spec hex

lemma piX_eq {n : ℕ} (U : Mat n) (hU : IsDCP U) (k : ZMod 8) (s : Fin n → ZMod 4)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Bits n) (hM : IsSymZD M)
    (h : U = nfOp k s M x) : piX U = x := by
  obtain ⟨k', s', M', hM', h'⟩ := piX_spec U hU
  obtain ⟨p, _, huniq⟩ := proposition_2 U hU
  have e1 := huniq (k', s', M', piX U) ⟨hM', h'⟩
  have e2 := huniq (k, s, M, x) ⟨hM, h⟩
  exact congrArg (fun p : ZMod 8 × (Fin n → ZMod 4) × Matrix (Fin n) (Fin n) (ZMod 2) × Bits n =>
    p.2.2.2) (e1.trans e2.symm)

lemma isSymZD_add {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2)} (h₁ : IsSymZD M₁)
    (h₂ : IsSymZD M₂) : IsSymZD (M₁ + M₂) :=
  ⟨h₁.1.add h₂.1, fun i => by rw [Matrix.add_apply, h₁.2 i, h₂.2 i, add_zero]⟩

/-- `π` is additive on DCP operators (Proposition D.1). -/
lemma piX_mul {n : ℕ} (U V : Mat n) (hU : IsDCP U) (hV : IsDCP V) (hUV : IsDCP (U * V)) :
    piX (U * V) = piX U + piX V := by
  obtain ⟨k₁, s₁, M₁, hM₁, h₁⟩ := piX_spec U hU
  obtain ⟨k₂, s₂, M₂, hM₂, h₂⟩ := piX_spec V hV
  have hprod := ((proposition_D_1 (n := n)).2 k₁ k₂ s₁ s₂ M₁ M₂ (piX U) (piX V) hM₁ hM₂).1
  have e : U * V = nfOp (k₁ + k₂ + 2 * ((phiSM s₂ M₂ (piX U)).val : ZMod 8))
      (fun i => s₁ i + s₂ i * (1 - 2 * bitCast ((piX U) i)) + 2 * bitCast ((M₂.mulVec (piX U)) i))
      (M₁ + M₂) (piX U + piX V) := by
    conv_lhs => rw [h₁, h₂]
    exact hprod
  exact piX_eq (U * V) hUV _ _ _ _ (isSymZD_add hM₁ hM₂) e

lemma Dsm_mulVec {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (φ : Bits n → ℂ) (y : Bits n) :
    (Dsm s M).mulVec φ y = Complex.I ^ (phiSM s M y).val * φ y := by
  have hD := (proposition_D_1 (n := n)).1 s M hM
  have hentry : ∀ v, Dsm s M y v = if y = v then Complex.I ^ (phiSM s M v).val else 0 := by
    intro v
    have h1 := congrFun (hD v) y
    simp only [ket, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  simp only [Matrix.mulVec, dotProduct, hentry, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The action of a normal form on a vector. -/
lemma nfOp_mulVec {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (x : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    (nfOp k s M x).mulVec ψ y = w8 k * (Complex.I ^ (phiSM s M y).val * ψ (y + x)) := by
  unfold nfOp
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, Dsm_mulVec s M hM,
    Xs_mulVec]

lemma mulVec_ket_apply {n : ℕ} (A : Mat n) (z y : Bits n) : A.mulVec (ket z) y = A y z := by
  simp [ket, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The image of a basis vector under a normal form. -/
lemma nfOp_ket {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (w x : Bits n) :
    (nfOp k s M w).mulVec (ket x) =
      (w8 k * Complex.I ^ (phiSM s M (x + w)).val) • ket (x + w) := by
  funext y
  rw [nfOp_mulVec k s M hM, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = x + w
  · subst hy
    simp [ket, Pi.single_apply, add_assoc, add_self_bits, mul_assoc]
  · have h1 : ¬ y + w = x := by
      intro h
      apply hy
      rw [← h, add_assoc, add_self_bits, add_zero]
    simp [ket, Pi.single_apply, h1, hy]


/-! ### DCP operators -/

lemma isDCP_mul {n : ℕ} {U V : Mat n} (hU : IsDCP U) (hV : IsDCP V) : IsDCP (U * V) := by
  obtain ⟨u, hu, rfl⟩ := hU
  obtain ⟨v, hv, rfl⟩ := hV
  exact ⟨u * v, (DCPGroup n).mul_mem hu hv, Units.val_mul u v⟩

lemma isDCP_one {n : ℕ} : IsDCP (1 : Mat n) := ⟨1, (DCPGroup n).one_mem, rfl⟩

lemma isDCP_pow {n : ℕ} {U : Mat n} (hU : IsDCP U) (k : ℕ) : IsDCP (U ^ k) := by
  induction k with
  | zero => simpa using isDCP_one
  | succ k ih =>
      rw [pow_succ]
      exact isDCP_mul ih hU

lemma isDCP_of_gen {n : ℕ} (U : Mat n) (hU : U ∈ dcpGens n) (hunit : IsUnit U) : IsDCP U :=
  ⟨hunit.unit, Subgroup.subset_closure (show ((hunit.unit : (Mat n)ˣ) : Mat n) ∈ dcpGens n from hU),
    rfl⟩

lemma isDCP_list_prod {n : ℕ} (l : List (Mat n)) (h : ∀ U ∈ l, IsDCP U) : IsDCP l.prod := by
  induction l with
  | nil => simpa using isDCP_one
  | cons a l ih =>
      rw [List.prod_cons]
      exact isDCP_mul (h a (by simp)) (ih fun U hU => h U (by simp [hU]))

lemma isDCP_Sq {n : ℕ} (i : Fin n) : IsDCP (Sq i) := by
  apply isDCP_of_gen _ (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
  unfold Sq
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro x
  rw [isUnit_iff_ne_zero]
  split_ifs
  · exact Complex.I_ne_zero
  · exact one_ne_zero

lemma isDCP_CZ {n : ℕ} (i j : Fin n) (hij : i ≠ j) : IsDCP (CZ i j) := by
  apply isDCP_of_gen _ (Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩)))
  unfold CZ
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro x
  rw [isUnit_iff_ne_zero]
  split_ifs
  · exact neg_ne_zero.mpr one_ne_zero
  · exact one_ne_zero

lemma isDCP_omega {n : ℕ} : IsDCP (ω8 • (1 : Mat n)) := by
  apply isDCP_of_gen _ (Or.inl rfl)
  have hne : ω8 ≠ 0 := by
    intro h
    have := norm_ω8
    rw [h, norm_zero] at this
    exact zero_ne_one this
  rw [Matrix.smul_one_eq_diagonal, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro _
  exact isUnit_iff_ne_zero.mpr hne

lemma isDCP_w8_smul {n : ℕ} (k : ZMod 8) {U : Mat n} (hU : IsDCP U) : IsDCP (w8 k • U) := by
  have e : w8 k • U = (ω8 • (1 : Mat n)) ^ k.val * U := by
    rw [smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul]
    rfl
  rw [e]
  exact isDCP_mul (isDCP_pow isDCP_omega _) hU

lemma isDCP_Dsm {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsDCP (Dsm s M) := by
  unfold Dsm
  apply isDCP_mul
  · apply isDCP_list_prod
    intro U hU
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hU
    exact isDCP_pow (isDCP_Sq i) _
  · apply isDCP_list_prod
    intro U hU
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hU
    have hlt : p.1 < p.2 := by
      simp only [pairsLex, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
        List.mem_finRange, true_and] at hp
      obtain ⟨a, b, hab, rfl⟩ := hp
      exact hab
    exact isDCP_pow (isDCP_CZ p.1 p.2 (ne_of_lt hlt)) _

lemma Xs_zero {n : ℕ} : Xs (0 : Bits n) = 1 := by
  ext y z
  simp [Xs, Matrix.one_apply]

/-! ### Closure properties of third-order phase polynomials -/

lemma third_add {n : ℕ} (f g : Bits n → ZMod 8) (hf : IsThirdOrderPP f) (hg : IsThirdOrderPP g) :
    IsThirdOrderPP (fun x => f x + g x) := by
  obtain ⟨d, a, b, c, hf⟩ := hf
  obtain ⟨d', a', b', c', hg⟩ := hg
  refine ⟨d + d', a + a', b + b', c + c', fun x => ?_⟩
  have k1 : ∑ i, (a + a') i * bitCast (x i) =
      ∑ i, a i * bitCast (x i) + ∑ i, a' i * bitCast (x i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply]
    ring
  have k2 : (2 : ZMod 8) * ∑ i, ∑ j, (if i < j then (((b + b') i j).val : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) =
      2 * ∑ i, ∑ j, (if i < j then ((b i j).val : ZMod 8) * bitCast (x i) * bitCast (x j) else 0) +
      2 * ∑ i, ∑ j, (if i < j then ((b' i j).val : ZMod 8) * bitCast (x i) * bitCast (x j)
        else 0) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Pi.add_apply]
      have := two_val_add (b i j) (b' i j)
      linear_combination bitCast (x i) * bitCast (x j) * this
    · ring
  have k3 : (4 : ZMod 8) * ∑ i, ∑ j, ∑ l, (if i < j ∧ j < l then (((c + c') i j l).val : ZMod 8) *
      bitCast (x i) * bitCast (x j) * bitCast (x l) else 0) =
      4 * ∑ i, ∑ j, ∑ l, (if i < j ∧ j < l then ((c i j l).val : ZMod 8) * bitCast (x i) *
        bitCast (x j) * bitCast (x l) else 0) +
      4 * ∑ i, ∑ j, ∑ l, (if i < j ∧ j < l then ((c' i j l).val : ZMod 8) * bitCast (x i) *
        bitCast (x j) * bitCast (x l) else 0) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · simp only [Pi.add_apply]
      have := four_val_add (c i j l) (c' i j l)
      linear_combination bitCast (x i) * bitCast (x j) * bitCast (x l) * this
    · ring
  show f x + g x = _
  rw [hf x, hg x, k1, k2, k3]
  ring

lemma third_of_cliff {n : ℕ} (f : Bits n → ZMod 8) (hf : IsCliffordPP f) : IsThirdOrderPP f := by
  obtain ⟨d₀, α, β, hf⟩ := hf
  refine ⟨d₀, fun i => 2 * ((α i).val : ZMod 8), fun i j => 2 * ((β i j).val : ZMod 4), 0,
    fun x => ?_⟩
  rw [hf x]
  have k1 : ∑ i, 2 * ((α i).val : ZMod 8) * bitCast (x i) =
      2 * ∑ i, ((α i).val : ZMod 8) * bitCast (x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have k2 : (2 : ZMod 8) * ∑ i, ∑ j, (if i < j then (((2 * ((β i j).val : ZMod 4))).val : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) =
      4 * ∑ i, ∑ j, (if i < j then ((β i j).val : ZMod 8) * bitCast (x i) * bitCast (x j)
        else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have h : ∀ t : ZMod 2, (2 : ZMod 8) * (((2 * ((t.val : ℕ) : ZMod 4)).val : ℕ) : ZMod 8) =
          4 * ((t.val : ℕ) : ZMod 8) := by decide
      have := h (β i j)
      linear_combination bitCast (x i) * bitCast (x j) * this
    · ring
  rw [k1, k2]
  simp

lemma third_const {n : ℕ} (c : ZMod 8) : IsThirdOrderPP (fun _ : Bits n => c) :=
  third_of_cliff _ (cliff_zero c)

lemma third_smul {n : ℕ} (k : ℕ) (f : Bits n → ZMod 8) (hf : IsThirdOrderPP f) :
    IsThirdOrderPP (fun x => (k : ZMod 8) * f x) := by
  induction k with
  | zero => simpa using third_const (n := n) 0
  | succ k ih =>
      have := third_add _ _ ih hf
      simpa [add_mul] using this

lemma third_shift {n : ℕ} (q : Bits n → ZMod 8) (hq : IsThirdOrderPP q) (x : Bits n) :
    IsThirdOrderPP (fun y => q (y + x)) := by
  have hq3 : IsPhasePolyK 3 q := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 q).mpr hq
  have hcomp := corollary_A_1 3 (by norm_num) q hq3 (1 : Matrix (Fin n) (Fin n) (ZMod 2)) x
  have h := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 _).mp hcomp
  simpa [Matrix.one_mulVec] using h

/-- The `ℤ₈` lift `2φ_{s,M}` of the phases of `D(s, M)`. -/
lemma phi2_phiSM {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (y : Bits n) :
    2 * ((phiSM s M y).val : ZMod 8) = 2 * ∑ a, ((s a).val : ZMod 8) * bitCast (y a) +
      4 * ∑ a, ∑ b, (if a < b then ((M a b).val : ZMod 8) * bitCast (y a) * bitCast (y b)
        else 0) := by
  rw [← phi2_apply]
  unfold phiSM
  rw [map_add, map_sum, two_mul (∑ a, ∑ b, _), map_add, map_sum]
  have e1 : ∀ a, phi2 (s a * bitCast (y a)) = 2 * ((s a).val : ZMod 8) * bitCast (y a) := by
    intro a
    rw [phi2_apply]
    generalize s a = u
    generalize y a = v
    revert u v
    decide
  have e2 : ∀ a, phi2 (∑ b, (if a < b then bitCast (M a b) * bitCast (y a) * bitCast (y b) else 0)) =
      ∑ b, (if a < b then 2 * (((M a b).val : ZMod 8) * bitCast (y a) * bitCast (y b)) else 0) := by
    intro a
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [phi2_apply]
      generalize M a b = u
      generalize y a = v
      generalize y b = w
      revert u v w
      decide
    · simp
  have e3 : ∀ a, (∑ b, (if a < b then 2 * (((M a b).val : ZMod 8) * bitCast (y a) * bitCast (y b))
      else 0)) = 2 * ∑ b, (if a < b then ((M a b).val : ZMod 8) * bitCast (y a) * bitCast (y b)
      else 0) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  have h1 : ∑ a, 2 * ((s a).val : ZMod 8) * bitCast (y a) =
      2 * ∑ a, ((s a).val : ZMod 8) * bitCast (y a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  simp only [e1, e2, e3]
  rw [← Finset.mul_sum, h1]
  ring

lemma cliff_phiSM {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsCliffordPP (fun y => 2 * ((phiSM s M y).val : ZMod 8)) :=
  ⟨0, s, M, fun y => by
    show 2 * ((phiSM s M y).val : ZMod 8) = _
    rw [phi2_phiSM, zero_add]⟩


/-! ### Phase-polynomial states -/

open Classical in
lemma pp_apply {n : ℕ} (T : Set (Bits n)) (p : Bits n → ZMod 8) (θ : ℝ) (y : Bits n) :
    (Complex.exp (θ * Complex.I) • ppVec T p) y = if y ∈ T then
      Complex.exp (θ * Complex.I) * ((Real.sqrt (T.ncard : ℝ))⁻¹ : ℂ) * w8 (p y) else 0 := by
  rw [Pi.smul_apply, smul_eq_mul, ppVec]
  by_cases hy : y ∈ T
  · rw [Set.indicator_of_mem hy, if_pos hy, mul_assoc]
  · rw [Set.indicator_of_notMem hy, if_neg hy, mul_zero]

lemma vnorm_pp {n : ℕ} (T : Set (Bits n)) (hT : T.Nonempty) (p : Bits n → ZMod 8) (θ : ℝ) :
    vnorm (Complex.exp (θ * Complex.I) • ppVec T p) = 1 := by
  rw [vnorm_smul, Complex.norm_exp_ofReal_mul_I, vnorm_ppVec _ hT, one_mul]

lemma normalize_pos_smul {n : ℕ} (lam : ℝ) (hlam : 0 < lam) (v : Bits n → ℂ) (hv : vnorm v = 1) :
    DCPSim.normalize ((lam : ℂ) • v) = v := by
  rw [DCPSim.normalize, vnorm_smul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg hlam.le,
    smul_smul, inv_mul_cancel₀ (by exact_mod_cast hlam.ne'), one_smul]

lemma pauliProj_X_apply {n : ℕ} (m : Bits n) (μ : ZMod 2) (φ : Bits n → ℂ) (y : Bits n) :
    (pauliProj (Xs m) μ).mulVec φ y = (1 / 2 : ℂ) * (φ y + (-1 : ℂ) ^ μ.val * φ (y + m)) := by
  rw [pauliProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [Xs_mulVec]

lemma dot_add {n : ℕ} (z x y : Bits n) : dot z (x + y) = dot z x + dot z y := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_add]

lemma dot_smul {n : ℕ} (u : Bits n) (c : ZMod 2) (v : Bits n) : dot u (c • v) = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma dot_sub {n : ℕ} (u a b : Bits n) : dot u (a - b) = dot u a - dot u b := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- The level set `{y : f y = μ}` of an affine Boolean function, as an affine subspace. -/
def levelSet {n : ℕ} (u : Bits n) (c μ : ZMod 2) : AffineSubspace (ZMod 2) (Bits n) where
  carrier := {y | c + dot u y = μ}
  smul_vsub_vadd_mem' := by
    intro a p1 p2 p3 h1 h2 h3
    simp only [Set.mem_setOf_eq] at h1 h2 h3 ⊢
    rw [vsub_eq_sub, vadd_eq_add, dot_add, dot_smul, dot_sub]
    linear_combination a * h1 - a * h2 + h3

lemma mem_levelSet {n : ℕ} (u : Bits n) (c μ : ZMod 2) (y : Bits n) :
    y ∈ levelSet u c μ ↔ c + dot u y = μ := Iff.rfl

lemma mem_T_add {n : ℕ} (T : AffineSubspace (ZMod 2) (Bits n)) (m : Bits n) (hm : m ∈ T.direction)
    (y : Bits n) : y + m ∈ T ↔ y ∈ T := by
  constructor
  · intro h
    have := AffineSubspace.vadd_mem_of_mem_direction hm h
    rwa [vadd_eq_add, show m + (y + m) = y by rw [add_comm, add_assoc, add_self_bits, add_zero]]
      at this
  · intro h
    have := AffineSubspace.vadd_mem_of_mem_direction hm h
    rwa [vadd_eq_add, add_comm] at this

lemma cliff_two_affine {n : ℕ} (h : Bits n → ZMod 2) (hh : IsAffineF2 h) :
    IsCliffordPP (fun y => 2 * bitCast (h y)) := by
  obtain ⟨c, u, hcu⟩ := hh
  have e : (fun y => (2 : ZMod 8) * bitCast (h y)) =
      fun y => 2 * bitCast c + (((((1 : ZMod 8) + 6 * bitCast c).val : ℕ) : ZMod 8)) *
        (2 * bitCast (dot u y)) := by
    funext y
    rw [hcu y]
    generalize dot u y = t
    clear hcu
    revert c t
    decide
  rw [e]
  exact cliff_add _ _ (cliff_zero _) (cliff_smul _ _ (cliff_parity u))

/-- The action of a normal form on a phase-polynomial state. -/
lemma nf_pp {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (x : Bits n) (T : AffineSubspace (ZMod 2) (Bits n)) (x₀ : Bits n)
    (hx₀ : x₀ ∈ T) (p : Bits n → ZMod 8) (θ : ℝ) :
    (nfOp k s M x).mulVec (Complex.exp (θ * Complex.I) • ppVec (T : Set (Bits n)) p) =
      Complex.exp (θ * Complex.I) • ppVec ((AffineSubspace.mk' (x₀ + x) T.direction :
        AffineSubspace (ZMod 2) (Bits n)) : Set (Bits n))
        (fun y => k + 2 * ((phiSM s M y).val : ZMod 8) + p (y + x)) := by
  set T' : AffineSubspace (ZMod 2) (Bits n) := AffineSubspace.mk' (x₀ + x) T.direction with hT'
  have hmem : ∀ y, y ∈ T' ↔ y + x ∈ T := by
    intro y
    rw [hT', AffineSubspace.mem_mk', vsub_eq_sub,
      ← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ (y + x), vsub_eq_sub]
    have : y - (x₀ + x) = y + x - x₀ := by
      have hx : -x = x := neg_eq_of_add_eq_zero_left (add_self_bits x)
      rw [sub_add_eq_sub_sub, sub_eq_add_neg (y - x₀) x, hx]
      abel
    rw [this]
  have himg : (T' : Set (Bits n)) = (fun z => z + x) '' (T : Set (Bits n)) := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_image]
    rw [hmem]
    constructor
    · intro h
      exact ⟨y + x, h, by rw [add_assoc, add_self_bits, add_zero]⟩
    · rintro ⟨z, hz, rfl⟩
      rwa [add_assoc, add_self_bits, add_zero]
  have hcard : (T' : Set (Bits n)).ncard = (T : Set (Bits n)).ncard := by
    rw [himg]
    exact Set.ncard_image_of_injective _ (add_left_injective x)
  funext y
  rw [nfOp_mulVec k s M hM, pp_apply, pp_apply, hcard]
  by_cases hy : y + x ∈ T
  · rw [if_pos (show y + x ∈ (T : Set (Bits n)) from hy),
      if_pos (show y ∈ (T' : Set (Bits n)) from (hmem y).mpr hy), w8_add, w8_add,
      I_pow_eq_w8]
    ring
  · rw [if_neg (show y + x ∉ (T : Set (Bits n)) from hy),
      if_neg (show y ∉ (T' : Set (Bits n)) from fun h => hy ((hmem y).mp h))]
    ring


lemma ω8_eq : ω8 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  unfold ω8
  have : (Real.pi / 4 * Complex.I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  ring

lemma half_identity (μ t : ZMod 2) :
    (1 / 2 : ℂ) * (1 + (-1 : ℂ) ^ μ.val * w8 (2 + 4 * bitCast t)) =
      ((Real.sqrt 2)⁻¹ : ℂ) * w8 (1 - 2 * bitCast (μ + t)) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hI2 : ω8 ^ 2 = Complex.I := ω8_sq
  have w1 : w8 1 = ω8 := by
    show ω8 ^ (1 : ZMod 8).val = ω8
    rw [show (1 : ZMod 8).val = 1 from rfl, pow_one]
  have w2 : w8 2 = Complex.I := by
    rw [show (2 : ZMod 8) = 2 * ((1 : ℕ) : ZMod 8) by norm_num, ← I_pow_eq_w8, pow_one]
  have w6 : w8 6 = -Complex.I := by
    rw [show (6 : ZMod 8) = 2 * ((3 : ℕ) : ZMod 8) by decide, ← I_pow_eq_w8]
    rw [pow_succ, Complex.I_sq]
    ring
  have w7 : w8 7 = ω8 * (-Complex.I) := by
    rw [show (7 : ZMod 8) = 1 + 6 by decide, w8_add, w1, w6]
  rcases zmod2_cases μ with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl
  · rw [show (2 : ZMod 8) + 4 * bitCast (0 : ZMod 2) = 2 by decide,
      show (1 : ZMod 8) - 2 * bitCast ((0 : ZMod 2) + 0) = 1 by decide, w2, w1, ω8_eq]
    simp only [ZMod.val_zero, pow_zero, one_mul]
    push_cast
    field_simp
    try linear_combination Complex.I_sq
  · rw [show (2 : ZMod 8) + 4 * bitCast (1 : ZMod 2) = 6 by decide,
      show (1 : ZMod 8) - 2 * bitCast ((0 : ZMod 2) + 1) = 7 by decide, w6, w7, ω8_eq]
    simp only [ZMod.val_zero, pow_zero, one_mul]
    push_cast
    field_simp
    try linear_combination Complex.I_sq
  · rw [show (2 : ZMod 8) + 4 * bitCast (0 : ZMod 2) = 2 by decide,
      show (1 : ZMod 8) - 2 * bitCast ((1 : ZMod 2) + 0) = 7 by decide, w2, w7, ω8_eq]
    simp only [show (1 : ZMod 2).val = 1 from rfl, pow_one]
    push_cast
    field_simp
    try linear_combination Complex.I_sq
  · rw [show (2 : ZMod 8) + 4 * bitCast (1 : ZMod 2) = 6 by decide,
      show (1 : ZMod 8) - 2 * bitCast ((1 : ZMod 2) + 1) = 1 by decide, w6, w1, ω8_eq]
    simp only [show (1 : ZMod 2).val = 1 from rfl, pow_one]
    push_cast
    field_simp
    try linear_combination Complex.I_sq


open Classical in
/-- An `X(m)` measurement in case (2a): the outcome `μ` cuts the support along `f = μ`. -/
lemma meas_2a {n : ℕ} (T : AffineSubspace (ZMod 2) (Bits n)) (p : Bits n → ZMod 8)
    (hp : IsThirdOrderPP p) (θ : ℝ) (m : Bits n) (hm : m ∈ T.direction) (u : Bits n) (c : ZMod 2)
    (hΔ : ∀ y ∈ T, p (y + m) = p y + 4 * bitCast (c + dot u y)) :
    (∀ μ : ZMod 2, (pauliProj (Xs m) μ).mulVec
        (Complex.exp (θ * Complex.I) • ppVec (T : Set (Bits n)) p) =
      fun y => if c + dot u y = μ then
        (Complex.exp (θ * Complex.I) • ppVec (T : Set (Bits n)) p) y else 0) ∧
    MeasCompatible (Xs m) (Complex.exp (θ * Complex.I) • ppVec (T : Set (Bits n)) p) := by
  set φ := Complex.exp (θ * Complex.I) • ppVec (T : Set (Bits n)) p with hφ
  have hφout : ∀ y, y ∉ T → φ y = 0 := by
    intro y hy
    rw [hφ, pp_apply, if_neg (show y ∉ (T : Set (Bits n)) from hy)]
  have hφm : ∀ y ∈ T, φ (y + m) = (-1 : ℂ) ^ (c + dot u y).val * φ y := by
    intro y hy
    have hym : y + m ∈ T := (mem_T_add T m hm y).mpr hy
    rw [hφ, pp_apply, pp_apply, if_pos (show y + m ∈ (T : Set (Bits n)) from hym),
      if_pos (show y ∈ (T : Set (Bits n)) from hy), hΔ y hy, w8_add, w8_four_bitCast]
    ring
  have hproj : ∀ μ : ZMod 2, (pauliProj (Xs m) μ).mulVec φ =
      fun y => if c + dot u y = μ then φ y else 0 := by
    intro μ
    funext y
    rw [pauliProj_X_apply]
    by_cases hy : y ∈ T
    · rw [hφm y hy]
      generalize c + dot u y = t
      rcases zmod2_cases μ with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
        simp [show (1 : ZMod 2).val = 1 from rfl] <;> ring
    · have hym : y + m ∉ T := fun h => hy ((mem_T_add T m hm y).mp h)
      rw [hφout y hy, hφout (y + m) hym]
      simp
  refine ⟨hproj, ?_⟩
  intro μ hμ
  set T' : AffineSubspace (ZMod 2) (Bits n) := T ⊓ levelSet u c μ with hT'
  have hmemT' : ∀ y, y ∈ (T' : Set (Bits n)) ↔ y ∈ T ∧ c + dot u y = μ := by
    intro y
    rw [hT', SetLike.mem_coe, AffineSubspace.mem_inf_iff]
    exact Iff.rfl
  have hne : (T' : Set (Bits n)).Nonempty := by
    by_contra hcon
    apply hμ
    rw [hproj μ]
    funext y
    rw [Pi.zero_apply]
    split_ifs with h
    · by_cases hy : y ∈ T
      · exact absurd ⟨y, (hmemT' y).mpr ⟨hy, h⟩⟩ hcon
      · exact hφout y hy
    · rfl
  have hNT' : (0 : ℝ) < ((T' : Set (Bits n)).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne)
  have hNT : (0 : ℝ) < ((T : Set (Bits n)).ncard : ℝ) := by
    obtain ⟨y, hy⟩ := hne
    have hyT : y ∈ (T : Set (Bits n)) := ((hmemT' y).mp hy).1
    exact Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hyT⟩)
  have hsT : 0 < Real.sqrt ((T : Set (Bits n)).ncard : ℝ) := Real.sqrt_pos.mpr hNT
  have hsT' : 0 < Real.sqrt ((T' : Set (Bits n)).ncard : ℝ) := Real.sqrt_pos.mpr hNT'
  set lam : ℝ := (Real.sqrt ((T : Set (Bits n)).ncard : ℝ))⁻¹ *
    Real.sqrt ((T' : Set (Bits n)).ncard : ℝ) with hlam
  have hlampos : 0 < lam := mul_pos (inv_pos.mpr hsT) hsT'
  have hrep : (pauliProj (Xs m) μ).mulVec φ =
      (lam : ℂ) • (Complex.exp (θ * Complex.I) • ppVec (T' : Set (Bits n)) p) := by
    rw [hproj μ]
    funext y
    rw [Pi.smul_apply, smul_eq_mul, pp_apply]
    by_cases h : y ∈ T ∧ c + dot u y = μ
    · rw [if_pos h.2, if_pos ((hmemT' y).mpr h), hφ, pp_apply,
        if_pos (show y ∈ (T : Set (Bits n)) from h.1), hlam]
      have h1 : ((Real.sqrt ((T' : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hsT'.ne'
      have h2 : ((Real.sqrt ((T : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hsT.ne'
      push_cast
      field_simp
    · rw [if_neg (fun h' => h ((hmemT' y).mp h')), mul_zero]
      by_cases h2 : c + dot u y = μ
      · rw [if_pos h2]
        exact hφout y (fun hy => h ⟨hy, h2⟩)
      · rw [if_neg h2]
  refine ⟨T', p, hne, hp, θ, ?_⟩
  rw [postState, hrep, normalize_pos_smul lam hlampos _ (vnorm_pp _ hne p θ)]

open Classical in
/-- An `X(m)` measurement in case (2b): both outcomes keep the support and twist the phases. -/
lemma meas_2b {n : ℕ} (T : AffineSubspace (ZMod 2) (Bits n)) (p : Bits n → ZMod 8)
    (hp : IsThirdOrderPP p) (θ : ℝ) (m : Bits n) (hm : m ∈ T.direction) (u : Bits n) (c : ZMod 2)
    (hΔ : ∀ y ∈ T, p (y + m) = p y + 2 + 4 * bitCast (c + dot u y)) :
    (∀ μ : ZMod 2, (pauliProj (Xs m) μ).mulVec
        (Complex.exp (θ * Complex.I) • ppVec (T : Set (Bits n)) p) =
      fun y => ((Real.sqrt 2)⁻¹ : ℂ) * w8 (1 - 2 * bitCast (μ + (c + dot u y))) *
        (Complex.exp (θ * Complex.I) • ppVec (T : Set (Bits n)) p) y) ∧
    MeasCompatible (Xs m) (Complex.exp (θ * Complex.I) • ppVec (T : Set (Bits n)) p) := by
  set φ := Complex.exp (θ * Complex.I) • ppVec (T : Set (Bits n)) p with hφ
  have hφout : ∀ y, y ∉ T → φ y = 0 := by
    intro y hy
    rw [hφ, pp_apply, if_neg (show y ∉ (T : Set (Bits n)) from hy)]
  have hφm : ∀ y ∈ T, φ (y + m) = w8 (2 + 4 * bitCast (c + dot u y)) * φ y := by
    intro y hy
    have hym : y + m ∈ T := (mem_T_add T m hm y).mpr hy
    rw [hφ, pp_apply, pp_apply, if_pos (show y + m ∈ (T : Set (Bits n)) from hym),
      if_pos (show y ∈ (T : Set (Bits n)) from hy), hΔ y hy, add_assoc, w8_add]
    ring
  have hproj : ∀ μ : ZMod 2, (pauliProj (Xs m) μ).mulVec φ =
      fun y => ((Real.sqrt 2)⁻¹ : ℂ) * w8 (1 - 2 * bitCast (μ + (c + dot u y))) * φ y := by
    intro μ
    funext y
    rw [pauliProj_X_apply]
    by_cases hy : y ∈ T
    · rw [hφm y hy, ← half_identity]
      ring
    · have hym : y + m ∉ T := fun h => hy ((mem_T_add T m hm y).mp h)
      rw [hφout y hy, hφout (y + m) hym]
      simp
  refine ⟨hproj, ?_⟩
  intro μ _
  have hne : (T : Set (Bits n)).Nonempty := by
    by_contra hcon
    rename_i hμ
    apply hμ
    rw [hproj μ]
    funext y
    rw [Pi.zero_apply, hφout y (fun hy => hcon ⟨y, hy⟩), mul_zero]
  set p' : Bits n → ZMod 8 := fun y => p y + (1 + ((3 : ℕ) : ZMod 8) *
    (2 * bitCast (μ + (c + dot u y)))) with hp'
  have hp'3 : IsThirdOrderPP p' := by
    refine third_add _ _ hp (third_add _ _ (third_const 1) (third_smul 3 _ (third_of_cliff _ ?_)))
    exact cliff_two_affine _ ⟨μ + c, u, fun y => by ring⟩
  have hs2 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hrep : (pauliProj (Xs m) μ).mulVec φ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Complex.exp (θ * Complex.I) • ppVec (T : Set (Bits n)) p') := by
    rw [hproj μ]
    funext y
    rw [Pi.smul_apply, smul_eq_mul, pp_apply, hφ, pp_apply]
    by_cases hy : y ∈ (T : Set (Bits n))
    · rw [if_pos hy, if_pos hy, hp']
      have e : (1 : ZMod 8) - 2 * bitCast (μ + (c + dot u y)) =
          1 + ((3 : ℕ) : ZMod 8) * (2 * bitCast (μ + (c + dot u y))) := by
        generalize bitCast (μ + (c + dot u y)) = t
        revert t
        decide
      rw [w8_add (p y), ← e]
      push_cast
      ring
    · rw [if_neg hy, if_neg hy]
      ring
  refine ⟨T, p', hne, hp'3, θ, ?_⟩
  rw [postState, hrep, normalize_pos_smul _ hs2 _ (vnorm_pp _ hne p' θ)]


lemma two_dot_eq {n : ℕ} (u x : Bits n) : (2 : ZMod 8) * bitCast (dot u x) =
    0 + 2 * ∑ i, (((bitCast (u i) : ZMod 4)).val : ZMod 8) * bitCast (x i) +
      4 * ∑ i, ∑ j, (if i < j then (((u i * u j).val : ℕ) : ZMod 8) * bitCast (x i) *
        bitCast (x j) else 0) := by
  show 2 * bitCast (∑ i, u i * x i) = _
  rw [two_bitCast_sum]
  have e1 : ∀ i, (2 : ZMod 8) * bitCast (u i * x i) =
      2 * (((bitCast (u i) : ZMod 4).val : ℕ) : ZMod 8) * bitCast (x i) := by
    intro i
    generalize u i = a
    generalize x i = b
    revert a b
    decide
  have e2 := sum_ne_eq (fun i j => (bitCast (u i * x i) : ZMod 8) * bitCast (u j * x j))
    (fun i j => mul_comm _ _)
  rw [e2]
  have e3 : ∀ i j, (4 : ZMod 8) * (bitCast (u i * x i) * bitCast (u j * x j)) =
      4 * ((((u i * u j).val : ℕ) : ZMod 8) * bitCast (x i) * bitCast (x j)) := by
    intro i j
    generalize u i = a
    generalize u j = b
    generalize x i = c
    generalize x j = e
    revert a b c e
    decide
  rw [Finset.mul_sum (s := Finset.univ) (a := (2 : ZMod 8)) (f := fun i =>
      ((bitCast (u i) : ZMod 4).val : ZMod 8) * bitCast (x i))]
  simp only [e1]
  have e4 : (2 : ZMod 8) * (2 * ∑ i, ∑ j, (if i < j then (bitCast (u i * x i) : ZMod 8) *
      bitCast (u j * x j) else 0)) = 4 * ∑ i, ∑ j, (if i < j then (((u i * u j).val : ℕ) : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0) := by
    rw [← mul_assoc, show (2 : ZMod 8) * 2 = 4 by norm_num, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact e3 i j
    · ring
  rw [e4]
  have e5 : (4 : ZMod 8) = -4 := by decide
  conv_lhs => rw [show ∀ a b : ZMod 8, a - b = a + (-1) * b from fun a b => by ring]
  rw [show (-1 : ZMod 8) * (4 * ∑ i, ∑ j, (if i < j then (((u i * u j).val : ℕ) : ZMod 8) *
      bitCast (x i) * bitCast (x j) else 0)) = 4 * ∑ i, ∑ j, (if i < j then
      (((u i * u j).val : ℕ) : ZMod 8) * bitCast (x i) * bitCast (x j) else 0) by
    rw [← mul_assoc, show (-1 : ZMod 8) * 4 = 4 by decide]]
  ring

/-- The diagonal gate `diag(ω₈^{1 - 2[t₀ ⊕ ⟨u, y⟩]})` is a DCP operator. -/
lemma diag_dcp {n : ℕ} (u : Bits n) (t₀ : ZMod 2) :
    IsDCP (Matrix.diagonal (fun y => w8 (1 - 2 * bitCast (t₀ + dot u y)))) := by
  set s₀ : Fin n → ZMod 4 := fun a => bitCast (u a) with hs₀
  set M₀ : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun a b => if a = b then 0 else u a * u b
    with hM₀def
  have hM₀ : IsSymZD M₀ := by
    refine ⟨?_, fun i => by simp [hM₀def]⟩
    ext a b
    simp only [hM₀def, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : a = b
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), mul_comm]
  have hsum : ∀ y : Bits n, ∑ a, ∑ b, (if a < b then ((M₀ a b).val : ZMod 8) * bitCast (y a) *
      bitCast (y b) else 0) = ∑ a, ∑ b, (if a < b then (((u a * u b).val : ℕ) : ZMod 8) *
      bitCast (y a) * bitCast (y b) else 0) := by
    intro y
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · simp only [hM₀def, Matrix.of_apply, if_neg (ne_of_lt h)]
    · rfl
  have key : ∀ y, 2 * bitCast (dot u y) = 2 * ((phiSM s₀ M₀ y).val : ZMod 8) := by
    intro y
    rw [two_dot_eq, phi2_phiSM, zero_add, hsum]
  have keyneg : ∀ y, -(2 * bitCast (dot u y)) = 2 * ((phiSM (-s₀) M₀ y).val : ZMod 8) := by
    intro y
    rw [two_dot_eq, phi2_phiSM, zero_add, hsum]
    have hneg : ∀ a : ZMod 4, (2 : ZMod 8) * (((-a).val : ℕ) : ZMod 8) =
        -(2 * ((a.val : ℕ) : ZMod 8)) := by decide
    have e1 : (2 : ZMod 8) * ∑ a, (((-s₀) a).val : ZMod 8) * bitCast (y a) =
        -(2 * ∑ a, ((s₀ a).val : ZMod 8) * bitCast (y a)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.neg_apply]
      have := hneg (s₀ a)
      linear_combination bitCast (y a) * this
    rw [e1]
    simp only [hs₀]
    have h8 : ∀ z : ZMod 8, 4 * z = -(4 * z) := by decide
    have h8' := h8 (∑ a, ∑ b, (if a < b then (((u a * u b).val : ℕ) : ZMod 8) * bitCast (y a) *
      bitCast (y b) else 0))
    linear_combination (-1 : ZMod 8) * h8'
  have hent : ∀ (k : ZMod 8) (s : Fin n → ZMod 4) (y z : Bits n),
      (w8 k • Dsm s M₀) y z = if y = z then w8 (k + 2 * ((phiSM s M₀ y).val : ZMod 8)) else 0 := by
    intro k s y z
    rw [Matrix.smul_apply, smul_eq_mul, ← mulVec_ket_apply (Dsm s M₀) z y, Dsm_mulVec s M₀ hM₀, ket,
      Pi.single_apply]
    split_ifs
    · rw [mul_one, w8_add, I_pow_eq_w8]
    · simp
  rcases zmod2_cases t₀ with rfl | rfl
  · have e : Matrix.diagonal (fun y => w8 (1 - 2 * bitCast ((0 : ZMod 2) + dot u y))) =
        w8 1 • Dsm (-s₀) M₀ := by
      ext y z
      rw [hent, Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        rw [← keyneg, zero_add]
        ring_nf
      · rfl
    rw [e]
    exact isDCP_w8_smul _ (isDCP_Dsm _ _)
  · have e : Matrix.diagonal (fun y => w8 (1 - 2 * bitCast ((1 : ZMod 2) + dot u y))) =
        w8 (-1) • Dsm s₀ M₀ := by
      ext y z
      rw [hent, Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        rw [← key]
        congr 1
        generalize dot u y = t
        revert t
        decide
      · rfl
    rw [e]
    exact isDCP_w8_smul _ (isDCP_Dsm _ _)


lemma dot_zero_left {n : ℕ} (y : Bits n) : dot 0 y = 0 := by
  unfold dot
  simp

end P2M_thm5

open P2M_thm5

open Classical in
/-- arXiv:2610.06811v1, Theorem 5, p. 16 (deterministic measurements under noise). Let `ψ` be a
3PP state with `X(m)ψ = (−1)^{c₀}ψ`. Then measuring `X(m)` on `ψ` is a compatible case (2a);
for every DCP error `E`, measuring `X(m)` on `Eψ` is a compatible case (1), (2a) or (2b); and for
every outcome `(−1)^s` of nonzero probability the resulting state is proportional to
`E_s Π_{B_s} ψ` (6.2) with `E_s` DCP and `B_s ⊆ supp ψ` affine. -/
theorem solution {n : ℕ} (ψ : Bits n → ℂ) (h3 : Is3PP ψ) (m : Bits n) (c₀ : ZMod 2)
    (hdet : (Xs m).mulVec ψ = ((-1 : ℂ) ^ c₀.val) • ψ) :
    (MeasCompatible (Xs m) ψ ∧ XCase2a ψ m) ∧
    (∀ E : Mat n, IsDCP E →
      MeasCompatible (Xs m) (E.mulVec ψ) ∧
        (XCase1 (E.mulVec ψ) m ∨ XCase2a (E.mulVec ψ) m ∨ XCase2b (E.mulVec ψ) m)) ∧
    (∀ E : Mat n, IsDCP E → ∀ s : ZMod 2, (pauliProj (Xs m) s).mulVec (E.mulVec ψ) ≠ 0 →
      ∃ (Es : Mat n) (B : AffineSubspace (ZMod 2) (Bits n)) (c : ℂ), IsDCP Es ∧
        (B : Set (Bits n)) ⊆ supp ψ ∧
        (pauliProj (Xs m) s).mulVec (E.mulVec ψ) =
          c • Es.mulVec ((projSet (B : Set (Bits n))).mulVec ψ)) 
:= by
  obtain ⟨S, q, hne, hq, θ, hψ⟩ := h3
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀S : x₀ ∈ S := hx₀
  set K : ℂ := Complex.exp (θ * Complex.I) * ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ))⁻¹ : ℂ)
    with hKdef
  have hψval : ∀ y, ψ y = if y ∈ (S : Set (Bits n)) then K * w8 (q y) else 0 := by
    intro y
    rw [hψ, pp_apply]
  have hK : K ≠ 0 := by
    have hN : (0 : ℝ) < ((S : Set (Bits n)).ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, hx₀⟩)
    have hs : ((Real.sqrt ((S : Set (Bits n)).ncard : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hN).ne'
    rw [hKdef]
    exact mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero hs)
  have hψne : ∀ y ∈ S, ψ y ≠ 0 := by
    intro y hy
    rw [hψval y, if_pos (show y ∈ (S : Set (Bits n)) from hy)]
    exact mul_ne_zero hK (w8_ne_zero _)
  have hψout : ∀ y, y ∉ S → ψ y = 0 := by
    intro y hy
    rw [hψval y, if_neg (show y ∉ (S : Set (Bits n)) from hy)]
  have hdet' : ∀ y, ψ (y + m) = (-1 : ℂ) ^ c₀.val * ψ y := by
    intro y
    have := congrFun hdet y
    rwa [Xs_mulVec, Pi.smul_apply, smul_eq_mul] at this
  have hSm : ∀ y ∈ S, y + m ∈ S := by
    intro y hy
    by_contra hym
    have h1 := hdet' y
    rw [hψout _ hym] at h1
    have h2 : (-1 : ℂ) ^ c₀.val * ψ y ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hψne y hy)
    exact h2 h1.symm
  have hmV : m ∈ S.direction := by
    have := AffineSubspace.vsub_mem_direction (hSm x₀ hx₀S) hx₀S
    rwa [vsub_eq_sub, add_sub_cancel_left] at this
  have hΔ : ∀ y ∈ S, q (y + m) = q y + 4 * bitCast (c₀ + dot 0 y) := by
    intro y hy
    have h1 := hdet' y
    rw [hψval (y + m), if_pos (show y + m ∈ (S : Set (Bits n)) from hSm y hy), hψval y,
      if_pos (show y ∈ (S : Set (Bits n)) from hy)] at h1
    apply w8_inj
    rw [w8_add, dot_zero_left, add_zero, w8_four_bitCast]
    apply mul_left_cancel₀ hK
    linear_combination h1
  -- the measurement on a DCP image of `ψ`
  have hmain : ∀ E : Mat n, IsDCP E →
      MeasCompatible (Xs m) (E.mulVec ψ) ∧
        (XCase1 (E.mulVec ψ) m ∨ XCase2a (E.mulVec ψ) m ∨ XCase2b (E.mulVec ψ) m) ∧
      (∀ s : ZMod 2, (pauliProj (Xs m) s).mulVec (E.mulVec ψ) ≠ 0 →
        ∃ (Es : Mat n) (B : AffineSubspace (ZMod 2) (Bits n)) (c : ℂ), IsDCP Es ∧
          (B : Set (Bits n)) ⊆ supp ψ ∧
          (pauliProj (Xs m) s).mulVec (E.mulVec ψ) =
            c • Es.mulVec ((projSet (B : Set (Bits n))).mulVec ψ)) := by
    intro E hE
    obtain ⟨k₁, s₁, M₁, hM₁, hEnf⟩ := piX_spec E hE
    set x₁ := piX E with hx₁
    set S' : AffineSubspace (ZMod 2) (Bits n) := AffineSubspace.mk' (x₀ + x₁) S.direction with hS'
    set q' : Bits n → ZMod 8 := fun y => k₁ + 2 * ((phiSM s₁ M₁ y).val : ZMod 8) + q (y + x₁)
      with hq'
    have hEψ : E.mulVec ψ = Complex.exp (θ * Complex.I) • ppVec (S' : Set (Bits n)) q' := by
      rw [hEnf, hψ]
      exact nf_pp k₁ s₁ M₁ hM₁ x₁ S x₀ hx₀S q θ
    have hS'ne : (S' : Set (Bits n)).Nonempty := ⟨x₀ + x₁, AffineSubspace.self_mem_mk' _ _⟩
    have hmS' : m ∈ S'.direction := by
      rw [hS', AffineSubspace.direction_mk']
      exact hmV
    have hmemS' : ∀ y, y ∈ S' ↔ y + x₁ ∈ S := by
      intro y
      rw [hS', AffineSubspace.mem_mk', vsub_eq_sub,
        ← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀S (y + x₁), vsub_eq_sub]
      have : y - (x₀ + x₁) = y + x₁ - x₀ := by
        have hx : -x₁ = x₁ := neg_eq_of_add_eq_zero_left (add_self_bits x₁)
        rw [sub_add_eq_sub_sub, sub_eq_add_neg (y - x₀) x₁, hx]
        abel
      rw [this]
    have hq'3 : IsThirdOrderPP q' :=
      third_add _ _ (third_add _ _ (third_const k₁) (third_of_cliff _ (cliff_phiSM s₁ M₁)))
        (third_shift q hq x₁)
    obtain ⟨r, ℓ, ⟨w, hw⟩, hder⟩ := theorem_A_4 _ (cliff_phiSM s₁ M₁) m
    have hΔ' : ∀ y ∈ S', q' (y + m) = q' y + 2 * (r.val : ZMod 8) + 4 * bitCast (c₀ + dot w y) := by
      intro y hy
      have hyx : y + x₁ ∈ S := (hmemS' y).mp hy
      have h1 := hder y
      have h2 := hΔ (y + x₁) hyx
      rw [hw y] at h1
      unfold dderiv at h1
      simp only [hq']
      rw [show y + m + x₁ = y + x₁ + m by abel, h2, dot_zero_left, add_zero, bitCast_add_four]
      linear_combination h1
    have hrcase : (∃ e : ZMod 2, 2 * (r.val : ZMod 8) = 4 * bitCast e) ∨
        (∃ e : ZMod 2, 2 * (r.val : ZMod 8) = 2 + 4 * bitCast e) :=
      (show ∀ r : ZMod 4, (∃ e : ZMod 2, 2 * (r.val : ZMod 8) = 4 * bitCast e) ∨
        (∃ e : ZMod 2, 2 * (r.val : ZMod 8) = 2 + 4 * bitCast e) by decide) r
    have hrep : IsPPRep (E.mulVec ψ) S' q' := ⟨hS'ne, hq'3, θ, hEψ⟩
    rcases hrcase with ⟨e, he⟩ | ⟨e, he⟩
    · -- case (2a)
      have hΔa : ∀ y ∈ S', q' (y + m) = q' y + 4 * bitCast ((e + c₀) + dot w y) := by
        intro y hy
        rw [hΔ' y hy, he, add_assoc (e : ZMod 2), bitCast_add_four, bitCast_add_four,
          bitCast_add_four]
        ring
      obtain ⟨hproj, hcompat⟩ := meas_2a S' q' hq'3 θ m hmS' w (e + c₀) hΔa
      refine ⟨by rw [hEψ]; exact hcompat, Or.inr (Or.inl ⟨S', q', hrep, hmS',
        fun y => (e + c₀) + dot w y, ⟨e + c₀, w, fun _ => rfl⟩, fun y hy => ?_⟩), ?_⟩
      · unfold dderiv
        rw [hΔa y hy]
        ring
      · intro s _
        refine ⟨E, S ⊓ levelSet w ((e + c₀) + dot w x₁) s, 1, hE, ?_, ?_⟩
        · intro z hz
          rw [SetLike.mem_coe, AffineSubspace.mem_inf_iff] at hz
          exact hψne z hz.1
        · rw [one_smul, hEψ, hproj s, ← hEψ]
          funext y
          rw [hEnf, nfOp_mulVec k₁ s₁ M₁ hM₁, nfOp_mulVec k₁ s₁ M₁ hM₁, projSet,
            Matrix.mulVec_diagonal]
          by_cases hyx : y + x₁ ∈ S
          · have hiff : y + x₁ ∈ ((S ⊓ levelSet w ((e + c₀) + dot w x₁) s :
                AffineSubspace (ZMod 2) (Bits n)) : Set (Bits n)) ↔ (e + c₀) + dot w y = s := by
              rw [SetLike.mem_coe, AffineSubspace.mem_inf_iff, mem_levelSet, dot_add]
              constructor
              · rintro ⟨_, h⟩
                rw [← h]
                linear_combination (-1 : ZMod 2) * zmod2_add_self (dot w x₁)
              · intro h
                refine ⟨hyx, ?_⟩
                rw [← h]
                linear_combination zmod2_add_self (dot w x₁)
            by_cases hfs : (e + c₀) + dot w y = s
            · rw [if_pos hfs, Set.indicator_of_mem (hiff.mpr hfs), Pi.one_apply, one_mul]
            · rw [if_neg hfs, Set.indicator_of_notMem (fun h => hfs (hiff.mp h)), zero_mul,
                mul_zero, mul_zero]
          · rw [hψout _ hyx]
            split_ifs <;> simp
    · -- case (2b)
      have hΔb : ∀ y ∈ S', q' (y + m) = q' y + 2 + 4 * bitCast ((e + c₀) + dot w y) := by
        intro y hy
        rw [hΔ' y hy, he, add_assoc (e : ZMod 2), bitCast_add_four, bitCast_add_four,
          bitCast_add_four]
        ring
      obtain ⟨hproj, hcompat⟩ := meas_2b S' q' hq'3 θ m hmS' w (e + c₀) hΔb
      refine ⟨by rw [hEψ]; exact hcompat, Or.inr (Or.inr ⟨S', q', hrep, hmS',
        fun y => (e + c₀) + dot w y, ⟨fun y => 2 * bitCast ((e + c₀) + dot w y),
          third_of_cliff _ (cliff_two_affine _ ⟨e + c₀, w, fun _ => rfl⟩), fun _ _ => rfl⟩,
        fun y hy => ?_⟩), ?_⟩
      · unfold dderiv
        rw [hΔb y hy]
        ring
      · intro s _
        refine ⟨Matrix.diagonal (fun y => w8 (1 - 2 * bitCast ((s + (e + c₀)) + dot w y))) * E,
          S, ((Real.sqrt 2)⁻¹ : ℂ), isDCP_mul (diag_dcp w _) hE, ?_, ?_⟩
        · intro z hz
          exact hψne z hz
        · have hproj1 : (projSet (S : Set (Bits n))).mulVec ψ = ψ := by
            funext z
            rw [projSet, Matrix.mulVec_diagonal]
            by_cases hz : z ∈ (S : Set (Bits n))
            · rw [Set.indicator_of_mem hz, Pi.one_apply, one_mul]
            · rw [Set.indicator_of_notMem hz, zero_mul, hψout z hz]
          rw [hproj1, hEψ, hproj s, ← hEψ, ← Matrix.mulVec_mulVec]
          funext y
          rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, add_assoc s]
          ring
  refine ⟨⟨?_, ⟨S, q, ⟨⟨x₀, hx₀⟩, hq, θ, hψ⟩, hmV, fun y => c₀ + dot 0 y, ⟨c₀, 0, fun _ => rfl⟩,
    fun y hy => ?_⟩⟩, fun E hE => ⟨(hmain E hE).1, (hmain E hE).2.1⟩,
    fun E hE => (hmain E hE).2.2⟩
  · rw [hψ]
    exact (meas_2a S q hq θ m hmV 0 c₀ hΔ).2
  · unfold dderiv
    rw [hΔ y hy]
    ring

