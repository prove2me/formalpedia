-- Prove2me | solution 1 for CityGSW.eval_correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:33:45.405224+00:00
-- url     : https://prove2.me/submissions/b868f470-5dd8-47db-afdc-2ac992b6ae24

import Mathlib
import Definitions.hex_1b.hex_5d.Def_CityGSW

namespace CityGSW

open Matrix

/-! ### centred absolute value -/

lemma g_absZ_zero {k : ℕ} : absZ (0 : Zq k) = 0 := by simp [absZ]

lemma g_absZ_neg {k : ℕ} (a : Zq k) : absZ (-a) = absZ a := by
  unfold absZ; exact ZMod.natAbs_valMinAbs_neg a

lemma g_absZ_le_of_cast {k : ℕ} (a : Zq k) (y : ℤ) (h : a = (y : Zq k)) :
    absZ a ≤ y.natAbs := by
  unfold absZ
  refine ZMod.natAbs_min_of_le_div_two (2 ^ k) a.valMinAbs y ?_ (ZMod.natAbs_valMinAbs_le a)
  rw [ZMod.coe_valMinAbs]; exact h

lemma g_absZ_add_le {k : ℕ} (a b : Zq k) : absZ (a + b) ≤ absZ a + absZ b := by
  refine (g_absZ_le_of_cast (a + b) (a.valMinAbs + b.valMinAbs) ?_).trans (Int.natAbs_add_le _ _)
  push_cast; simp

lemma g_absZ_mul_le {k : ℕ} (a b : Zq k) : absZ (a * b) ≤ absZ a * absZ b := by
  refine (g_absZ_le_of_cast (a * b) (a.valMinAbs * b.valMinAbs) ?_).trans
    (le_of_eq (Int.natAbs_mul _ _))
  push_cast; simp

lemma g_absZ_one_le {k : ℕ} : absZ (1 : Zq k) ≤ 1 := by
  simpa using g_absZ_le_of_cast (1 : Zq k) 1 (by simp)

lemma g_absZ_bitq_le {k : ℕ} (b : Bool) : absZ (bitq k b) ≤ 1 := by
  cases b
  · simp [bitq, g_absZ_zero]
  · simpa [bitq] using g_absZ_one_le (k := k)

lemma g_absZ_sum_le {k : ℕ} {α : Type*} (s : Finset α) (f : α → Zq k) :
    absZ (∑ x ∈ s, f x) ≤ ∑ x ∈ s, absZ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [g_absZ_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (g_absZ_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- a vector with entries bounded by `B` times a `0/1` matrix column. -/
lemma g_absZ_dot_le {k : ℕ} {α : Type*} [Fintype α] (e : α → Zq k) (r : α → Zq k) (B : ℕ)
    (he : ∀ x, absZ (e x) ≤ B) (hr : ∀ x, r x = 0 ∨ r x = 1) :
    absZ (∑ x, e x * r x) ≤ Fintype.card α * B := by
  refine (g_absZ_sum_le _ _).trans ?_
  rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun x _ => ?_)
  rcases hr x with h | h
  · simp [h, g_absZ_zero]
  · simpa [h] using he x

/-! ### gadget -/

lemma g_bits_sum (m : ℕ) : ∀ k : ℕ,
    ∑ j ∈ Finset.range k, 2 ^ j * (if m.testBit j then 1 else 0) = m % 2 ^ k
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [Finset.sum_range_succ, g_bits_sum m k, Nat.mod_pow_succ,
      Nat.testBit_eq_decide_div_mod_eq]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

lemma g_G_mul_Ginv {ι κ : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (C : Matrix ι κ (Zq k)) :
    G ι k * Ginv C = C := by
  ext i c
  simp only [Matrix.mul_apply, G, Ginv, Fintype.sum_prod_type, ite_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  have h1 : ∀ j : Fin k, (2 : Zq k) ^ (j : ℕ) * (if (C i c).val.testBit j then (1 : Zq k) else 0)
      = ((2 ^ (j : ℕ) * (if (C i c).val.testBit j then 1 else 0) : ℕ) : Zq k) := by
    intro j
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun j => 2 ^ j * (if (C i c).val.testBit j then 1 else 0)) k,
    g_bits_sum, Nat.mod_eq_of_lt (ZMod.val_lt (C i c)), ZMod.natCast_zmod_val]

lemma g_Ginv_bit {ι κ : Type} {k : ℕ} (C : Matrix ι κ (Zq k)) (p : ι × Fin k) (c : κ) :
    Ginv C p c = 0 ∨ Ginv C p c = 1 := by
  unfold Ginv; split_ifs <;> simp

theorem g_mul_error {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k)
    (C₁ C₂ : CT ι k) (μ₁ μ₂ : Zq k) :
    err t (mul C₁ C₂) (μ₁ * μ₂) = err t C₁ μ₁ ᵥ* Ginv C₂ + μ₁ • err t C₂ μ₂ := by
  unfold err mul
  have h : (t ᵥ* G ι k) ᵥ* Ginv C₂ = t ᵥ* C₂ := by
    rw [Matrix.vecMul_vecMul, g_G_mul_Ginv]
  rw [Matrix.sub_vecMul, Matrix.smul_vecMul, h, Matrix.vecMul_vecMul, smul_sub, smul_smul]
  abel

theorem g_mul_noise {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k)
    (C₁ C₂ : CT ι k) (μ₁ μ₂ : Zq k) (B₁ B₂ : ℕ)
    (h₁ : Noisy t C₁ μ₁ B₁) (h₂ : Noisy t C₂ μ₂ B₂) :
    Noisy t (mul C₁ C₂) (μ₁ * μ₂) (Fintype.card ι * k * B₁ + absZ μ₁ * B₂) := by
  intro p
  rw [g_mul_error]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (g_absZ_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · have := g_absZ_dot_le (err t C₁ μ₁) (fun x => Ginv C₂ x p) B₁ h₁ (fun x => g_Ginv_bit C₂ x p)
    simpa [Matrix.vecMul, dotProduct, Fintype.card_prod] using this
  · exact (g_absZ_mul_le _ _).trans (Nat.mul_le_mul_left _ (h₂ p))

theorem g_fresh_noise {ι : Type} [Fintype ι] [DecidableEq ι] {k m : ℕ} (t : ι → Zq k)
    (A : Matrix ι (Fin m) (Zq k)) (B : ℕ) (hA : ∀ j, absZ ((t ᵥ* A) j) ≤ B)
    (μ : Zq k) (R : Matrix (Fin m) (ι × Fin k) Bool) :
    Noisy t (enc A μ R) μ (m * B) := by
  intro p
  have h : err t (enc A μ R) μ = (t ᵥ* A) ᵥ* bmat k R := by
    unfold err enc
    rw [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_vecMul]; abel
  rw [h]
  have := g_absZ_dot_le (t ᵥ* A) (fun x => bmat k R x p) B hA
    (fun x => by cases hR : R x p <;> simp [bmat, bitq, hR])
  simpa [Matrix.vecMul, dotProduct] using this

end CityGSW

namespace CityGSW

open Matrix

lemma g_err_G_one {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k) :
    err t (G ι k) 1 = 0 := by
  unfold err; simp

lemma g_err_nand {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k)
    (C₁ C₂ : CT ι k) (μ : Zq k) :
    err t (nand C₁ C₂) (1 - μ) = - err t (mul C₁ C₂) μ := by
  unfold err nand
  rw [Matrix.vecMul_sub, sub_smul, one_smul]; abel

lemma g_bitq_nand {k : ℕ} (a b : Bool) : bitq k (!(a && b)) = 1 - bitq k a * bitq k b := by
  cases a <;> cases b <;> simp [bitq]

lemma g_bitq_and {k : ℕ} (a b : Bool) : bitq k (a && b) = bitq k a * bitq k b := by
  cases a <;> cases b <;> simp [bitq]

lemma g_noisy_mono {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {t : ι → Zq k} {C : CT ι k}
    {μ : Zq k} {B B' : ℕ} (h : Noisy t C μ B) (hB : B ≤ B') : Noisy t C μ B' :=
  fun p => (h p).trans hB

theorem g_circuit_noise {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {V : Type}
    (t : ι → Zq k) (c : Circ V) (x : V → Bool) (cts : V → CT ι k) (B : ℕ)
    (h : ∀ v, Noisy t (cts v) (bitq k (x v)) B) :
    Noisy t (c.evalCT cts) (bitq k (c.eval x)) ((Fintype.card ι * k + 1) ^ c.depth * B) := by
  induction c with
  | input v => simpa [Circ.evalCT, Circ.eval, Circ.depth] using h v
  | nand a b iha ihb =>
    set N := Fintype.card ι * k with hN
    set X := (N + 1) ^ (max a.depth b.depth) * B with hX
    have ha : Noisy t (a.evalCT cts) (bitq k (a.eval x)) X :=
      g_noisy_mono iha (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    have hb : Noisy t (b.evalCT cts) (bitq k (b.eval x)) X :=
      g_noisy_mono ihb (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
    have hm := g_mul_noise t _ _ _ _ X X ha hb
    intro p
    simp only [Circ.evalCT, Circ.eval, Circ.depth]
    rw [g_bitq_nand, g_err_nand, Pi.neg_apply, g_absZ_neg]
    refine (hm p).trans ?_
    have h1 : absZ (bitq k (a.eval x)) * X ≤ 1 * X := Nat.mul_le_mul_right _ (g_absZ_bitq_le _)
    calc N * X + absZ (bitq k (a.eval x)) * X ≤ N * X + 1 * X := Nat.add_le_add_left h1 _
      _ = (N + 1) ^ (max a.depth b.depth + 1) * B := by rw [hX, pow_succ]; ring

theorem g_chain_noise {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k)
    (L : List (CT ι k × Bool)) (B : ℕ) (h : ∀ p ∈ L, Noisy t p.1 (bitq k p.2) B) :
    Noisy t (chain (L.map Prod.fst)) (bitq k (L.all Prod.snd))
      (L.length * (Fintype.card ι * k * B)) := by
  induction L with
  | nil =>
    intro p
    simp [chain, bitq, g_err_G_one, g_absZ_zero]
  | cons a L ih =>
    have ih' := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have ha := h a List.mem_cons_self
    have hm := g_mul_noise t _ _ _ _ _ _ ha ih'
    intro p
    simp only [List.map_cons, chain, List.all_cons, List.length_cons]
    rw [g_bitq_and]
    refine (hm p).trans ?_
    have h1 : absZ (bitq k a.2) * (L.length * (Fintype.card ι * k * B))
        ≤ 1 * (L.length * (Fintype.card ι * k * B)) :=
      Nat.mul_le_mul_right _ (g_absZ_bitq_le _)
    calc _ ≤ Fintype.card ι * k * B + 1 * (L.length * (Fintype.card ι * k * B)) :=
          Nat.add_le_add_left h1 _
      _ = _ := by ring

end CityGSW

namespace CityGSW

open Matrix

lemma g_isHigh_aux (k : ℕ) (hk : 0 < k) (v : ℤ) (B : ℕ) (hv : v.natAbs ≤ B) (hB : 4 * B < 2 ^ k)
    (b : Bool) :
    isHigh k (((v + (if b then 2 ^ (k - 1) else 0) : ℤ)) : Zq k) = b := by
  have hQ : (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hQz : ((2 ^ k : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (k - 1) := by rw [hQ]; push_cast; ring
  have hval : ∀ z : ℤ, ((((z : ℤ) : Zq k)).val : ℤ) = z % ((2 ^ k : ℕ) : ℤ) :=
    fun z => ZMod.val_intCast z
  unfold isHigh
  cases b
  · simp only [Bool.false_eq_true, if_false, add_zero, decide_eq_false_iff_not]
    have h1 := hval v
    generalize (((v : ℤ) : Zq k)).val = y at h1 ⊢
    clear hval
    generalize (2 : ℕ) ^ k = Q at *
    generalize (2 : ℤ) ^ (k - 1) = H at *
    rcases lt_or_ge v 0 with hneg | hpos
    · have h2 : v % (Q : ℤ) = v + Q := by
        rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · have h2 : v % (Q : ℤ) = v := Int.emod_eq_of_lt hpos (by omega)
      omega
  · simp only [if_true, decide_eq_true_eq]
    have h1 := hval (v + 2 ^ (k - 1))
    generalize (((v + 2 ^ (k - 1) : ℤ) : Zq k)).val = y at h1 ⊢
    clear hval
    generalize (2 : ℕ) ^ k = Q at *
    generalize (2 : ℤ) ^ (k - 1) = H at *
    have h2 : (v + H) % (Q : ℤ) = v + H := Int.emod_eq_of_lt (by omega) (by omega)
    omega

theorem g_dec_correct {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (t : ι → Zq k) (i₀ : ι) (ht : t i₀ = 1) (C : CT ι k) (b : Bool) (B : ℕ)
    (h : Noisy t C (bitq k b) B) (hB : 4 * B < 2 ^ k) :
    decBit hk t i₀ C = b := by
  set p : ι × Fin k := (i₀, ⟨k - 1, by omega⟩) with hp
  have hG : (t ᵥ* G ι k) p = 2 ^ (k - 1) := by
    simp [Matrix.vecMul, dotProduct, G, hp, ht]
  have hx : (t ᵥ* C) p = err t C (bitq k b) p + bitq k b * 2 ^ (k - 1) := by
    simp only [err, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hG]; ring
  have hv : (err t C (bitq k b) p).valMinAbs.natAbs ≤ B := h p
  have hev : err t C (bitq k b) p = (((err t C (bitq k b) p).valMinAbs : ℤ) : Zq k) :=
    (ZMod.coe_valMinAbs _).symm
  show isHigh k ((t ᵥ* C) p) = b
  have key := g_isHigh_aux k hk _ B hv hB b
  have h3 : err t C (bitq k b) p + bitq k b * 2 ^ (k - 1)
      = (((err t C (bitq k b) p).valMinAbs + (if b then 2 ^ (k - 1) else 0) : ℤ) : Zq k) := by
    rw [Int.cast_add, ← hev]
    congr 1
    cases b <;> simp [bitq]
  rw [hx, h3]; exact key

lemma g_sk_pk {n m k : ℕ} (M : Matrix (Fin m) (Fin n) (Zq k)) (s : Fin n → Zq k)
    (e : Fin m → Zq k) : skVec s ᵥ* pkMat M (M *ᵥ s + e) = e := by
  ext j
  simp only [Matrix.vecMul, dotProduct, skVec, pkMat, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.transpose_apply,
    Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, one_mul, Pi.neg_apply,
    Pi.add_apply, Matrix.mulVec, neg_mul, Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (s i) (M j i))]
  ring

theorem g_eval_correct {k n m : ℕ} (hk : 0 < k) {V : Type}
    (M : Matrix (Fin m) (Fin n) (Zq k)) (s : Fin n → Zq k) (e : Fin m → Zq k) (B : ℕ)
    (he : ∀ j, absZ (e j) ≤ B) (c : Circ V) (x : V → Bool) (R : V → EC k n m)
    (hq : 4 * (((n + 1) * k + 1) ^ c.depth * (m * B)) < 2 ^ k) :
    decBit hk (skVec s) (Sum.inr ())
        (c.evalCT fun v => enc (pkMat M (M *ᵥ s + e)) (bitq k (x v)) (R v)) = c.eval x := by
  have h1 : ∀ v, Noisy (skVec s) (enc (pkMat M (M *ᵥ s + e)) (bitq k (x v)) (R v))
      (bitq k (x v)) (m * B) := fun v =>
    g_fresh_noise (skVec s) _ B (by rw [g_sk_pk]; exact he) _ _
  have h2 := g_circuit_noise (skVec s) c x _ (m * B) h1
  have hc : Fintype.card (Row n) = n + 1 := by simp [Row]
  rw [hc] at h2
  exact g_dec_correct hk (skVec s) (Sum.inr ()) rfl _ _ _ h2 hq

end CityGSW

open CityGSW Matrix in
theorem solution {k n m : ℕ} (hk : 0 < k) {V : Type}
    (M : Matrix (Fin m) (Fin n) (Zq k)) (s : Fin n → Zq k) (e : Fin m → Zq k) (B : ℕ)
    (he : ∀ j, absZ (e j) ≤ B) (c : Circ V) (x : V → Bool) (R : V → EC k n m)
    (hq : 4 * (((n + 1) * k + 1) ^ c.depth * (m * B)) < 2 ^ k) :
    decBit hk (skVec s) (Sum.inr ())
        (c.evalCT fun v => enc (pkMat M (M *ᵥ s + e)) (bitq k (x v)) (R v)) = c.eval x :=
  CityGSW.g_eval_correct hk M s e B he c x R hq
