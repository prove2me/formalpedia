-- Prove2me | solution 1 for ExplicitSuperadd.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:50:35.169524+00:00
-- url     : https://prove2.me/submissions/4a9d9634-2a87-41a9-bfd0-61ce018b1a60

import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open ExplicitSuperadd
open Matrix

namespace L5

variable {Q : ℕ} [NeZero Q]

def phi (G : Matrix (Fin 2) (Fin 2) ℤ) (y : ZMod Q × ZMod Q) : ZMod Q × ZMod Q :=
  ((G 0 0 : ZMod Q) * y.1 + (G 0 1 : ZMod Q) * y.2, (G 1 0 : ZMod Q) * y.1 + (G 1 1 : ZMod Q) * y.2)

lemma phi_mul (G H : Matrix (Fin 2) (Fin 2) ℤ) (y : ZMod Q × ZMod Q) :
    phi (G * H) y = phi G (phi H y) := by
  simp only [phi, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  ext <;> simp <;> ring

lemma phi_one (y : ZMod Q × ZMod Q) : phi (1 : Matrix (Fin 2) (Fin 2) ℤ) y = y := by
  simp [phi, Matrix.one_apply]

def P (G : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ :=
  fun x y => if x = phi G y then 1 else 0

lemma P_mul (G H : Matrix (Fin 2) (Fin 2) ℤ) : (P G : Matrix (ZMod Q × ZMod Q) _ ℂ) * P H = P (G * H) := by
  ext x z
  simp only [Matrix.mul_apply, P, phi_mul]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (phi H z)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma P_one : (P (1 : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (ZMod Q × ZMod Q) _ ℂ) = 1 := by
  ext x y
  simp [P, phi_one, Matrix.one_apply]

def Bm (d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2 * d; 0, 1]
def Am (e : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 2 * e, 1]

lemma Bm_mul (a b : ℤ) : Bm a * Bm b = Bm (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Am_mul (a b : ℤ) : Am a * Am b = Am (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Bm_zero : Bm 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bm]

lemma Am_zero : Am 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Am]

lemma Bm_pow (n : ℕ) (a : ℤ) : Bm a ^ n = Bm (n * a) := by
  induction n with
  | zero => simp [Bm_zero]
  | succ n ih => rw [pow_succ, ih, Bm_mul]; congr 1; push_cast; ring

lemma addBA_eq : addBA Q = P (Bm 1) := by
  ext x y
  simp only [addBA, P, phi, Bm]
  simp

lemma addAB_eq : addAB Q = P (Am 1) := by
  ext x y
  simp only [addAB, P, phi, Am]
  simp [add_comm]

lemma addBAInv_eq : addBAInv Q = P (Bm (-1)) := by
  ext x y
  simp only [addBAInv, P, phi, Bm]
  simp [sub_eq_add_neg]

lemma P_pow (G : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) :
    (P G : Matrix (ZMod Q × ZMod Q) _ ℂ) ^ n = P (G ^ n) := by
  induction n with
  | zero => simp [P_one]
  | succ n ih => rw [pow_succ, ih, P_mul, pow_succ]

def Tm (w e : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := Bm w * Am e * Bm (-w)

lemma Tadd_eq (M : ℕ) (i : Fin M) : Tadd Q M i = P (Tm i 1) := by
  rw [Tadd, addBA_eq, addAB_eq, addBAInv_eq, P_pow, P_pow, P_mul, P_mul, Bm_pow, Bm_pow, Tm]
  congr 2 <;> congr 1 <;> ring

lemma Tm_mul_inv (w : ℤ) : Tm w 1 * Tm w (-1) = 1 := by
  simp only [Tm]
  rw [show Bm w * Am 1 * Bm (-w) * (Bm w * Am (-1) * Bm (-w)) =
    Bm w * Am 1 * (Bm (-w) * Bm w) * Am (-1) * Bm (-w) by simp only [Matrix.mul_assoc]]
  rw [Bm_mul, neg_add_cancel, Bm_zero, Matrix.mul_one, Matrix.mul_assoc (Bm w), Am_mul,
    add_neg_cancel, Am_zero, Matrix.mul_one, Bm_mul, add_neg_cancel, Bm_zero]

lemma Tadd_zpow (M : ℕ) (i : Fin M) (ε : ℤˣ) :
    Tadd Q M i ^ ((ε : ℤ)) = P (Tm i (ε : ℤ)) := by
  rcases Int.units_eq_one_or ε with h | h
  · subst h; simp [Tadd_eq]
  · subst h
    rw [Units.val_neg, Units.val_one, Matrix.zpow_neg_one, Tadd_eq]
    apply Matrix.inv_eq_right_inv
    rw [P_mul, Tm_mul_inv, P_one]

lemma wordProd_eq (M : ℕ) : ∀ (m : ℕ) (w : Fin m → Fin M) (ε : Fin m → ℤˣ),
    wordProd (Q := Q) w ε = P (List.ofFn (fun j => Tm (w j) (ε j : ℤ))).prod := by
  intro m
  induction m with
  | zero => intro w ε; simp [wordProd, P_one]
  | succ m ih =>
    intro w ε
    rw [wordProd, List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← P_mul,
      Tadd_zpow]
    congr 1
    exact ih (fun j => w j.succ) (fun j => ε j.succ)

lemma trace_P (G : Matrix (Fin 2) (Fin 2) ℤ) :
    (P G : Matrix (ZMod Q × ZMod Q) _ ℂ).trace =
      ((Finset.univ.filter (fun y : ZMod Q × ZMod Q => y = phi G y)).card : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, P]
  rw [Finset.sum_boole]

lemma trace_conj (G : Matrix (Fin 2) (Fin 2) ℤ) (s : ℤ) :
    (P G : Matrix (ZMod Q × ZMod Q) _ ℂ).trace = (P (Bm (-s) * G * Bm s) : Matrix (ZMod Q × ZMod Q) _ ℂ).trace := by
  rw [← P_mul, ← P_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, P_mul (Bm s), Bm_mul,
    add_neg_cancel, Bm_zero, P_one, Matrix.one_mul]

lemma P_ne_one_conj (G : Matrix (Fin 2) (Fin 2) ℤ) (s : ℤ)
    (h : (P G : Matrix (ZMod Q × ZMod Q) _ ℂ) ≠ 1) :
    (P (Bm (-s) * G * Bm s) : Matrix (ZMod Q × ZMod Q) _ ℂ) ≠ 1 := by
  intro h'
  apply h
  have e : (P G : Matrix (ZMod Q × ZMod Q) _ ℂ) =
      P (Bm s) * P (Bm (-s) * G * Bm s) * P (Bm (-s)) := by
    rw [P_mul, P_mul]
    congr 1
    rw [show Bm s * (Bm (-s) * G * Bm s) * Bm (-s) = (Bm s * Bm (-s)) * G * (Bm s * Bm (-s)) by
      simp only [Matrix.mul_assoc], Bm_mul, add_neg_cancel, Bm_zero, Matrix.one_mul, Matrix.mul_one]
  rw [e, h', Matrix.mul_one, P_mul, Bm_mul, add_neg_cancel, Bm_zero, P_one]

lemma exists_entry (G : Matrix (Fin 2) (Fin 2) ℤ) (h : (P G : Matrix (ZMod Q × ZMod Q) _ ℂ) ≠ 1) :
    ∃ r c : Fin 2, (((G - 1) r c : ℤ) : ZMod Q) ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  have hphi : ∀ y : ZMod Q × ZMod Q, phi G y = y := by
    intro y
    have h00 := hc 0 0
    have h01 := hc 0 1
    have h10 := hc 1 0
    have h11 := hc 1 1
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero, Int.cast_sub, Int.cast_one] at h00 h01 h10 h11
    have e00 : ((G 0 0 : ℤ) : ZMod Q) = 1 := by linear_combination h00
    have e11 : ((G 1 1 : ℤ) : ZMod Q) = 1 := by linear_combination h11
    simp only [phi, e00, e11, h01, h10]
    ext <;> simp
  ext x y
  simp only [P, hphi, Matrix.one_apply]

/-- Max row-sum norm of an integer `2 × 2` matrix. -/
def nu (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := max (|X 0 0| + |X 0 1|) (|X 1 0| + |X 1 1|)

lemma nu_nonneg (X : Matrix (Fin 2) (Fin 2) ℤ) : 0 ≤ nu X := by
  unfold nu; exact le_max_of_le_left (by positivity)

lemma nu_mul (X Y : Matrix (Fin 2) (Fin 2) ℤ) : nu (X * Y) ≤ nu X * nu Y := by
  have hY0 : |Y 0 0| + |Y 0 1| ≤ nu Y := le_max_left _ _
  have hY1 : |Y 1 0| + |Y 1 1| ≤ nu Y := le_max_right _ _
  have hX0 : |X 0 0| + |X 0 1| ≤ nu X := le_max_left _ _
  have hX1 : |X 1 0| + |X 1 1| ≤ nu X := le_max_right _ _
  have row : ∀ i : Fin 2, |(X * Y) i 0| + |(X * Y) i 1| ≤ (|X i 0| + |X i 1|) * nu Y := by
    intro i
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have a1 := abs_add_le (X i 0 * Y 0 0) (X i 1 * Y 1 0)
    have a2 := abs_add_le (X i 0 * Y 0 1) (X i 1 * Y 1 1)
    rw [abs_mul, abs_mul] at a1 a2
    have b1 : |X i 0| * (|Y 0 0| + |Y 0 1|) ≤ |X i 0| * nu Y :=
      mul_le_mul_of_nonneg_left hY0 (abs_nonneg _)
    have b2 : |X i 1| * (|Y 1 0| + |Y 1 1|) ≤ |X i 1| * nu Y :=
      mul_le_mul_of_nonneg_left hY1 (abs_nonneg _)
    nlinarith
  have hYn := nu_nonneg Y
  unfold nu
  apply max_le
  · calc |(X * Y) 0 0| + |(X * Y) 0 1| ≤ (|X 0 0| + |X 0 1|) * nu Y := row 0
      _ ≤ nu X * nu Y := mul_le_mul_of_nonneg_right hX0 hYn
  · calc |(X * Y) 1 0| + |(X * Y) 1 1| ≤ (|X 1 0| + |X 1 1|) * nu Y := row 1
      _ ≤ nu X * nu Y := mul_le_mul_of_nonneg_right hX1 hYn

lemma nu_AB (M : ℕ) (e d : ℤ) (he : e = 1 ∨ e = -1) (hd : |d| ≤ (M : ℤ) - 1) :
    nu (Am e * Bm d) ≤ 4 * (M : ℤ) - 1 := by
  have he' : |e| = 1 := by rcases he with h | h <;> simp [h]
  have hprod : Am e * Bm d = !![1, 2 * d; 2 * e, 4 * e * d + 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Bm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hprod]
  unfold nu
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  have h1 : |(2 : ℤ) * d| = 2 * |d| := by rw [abs_mul]; norm_num
  have h2 : |(2 : ℤ) * e| = 2 := by rw [abs_mul, he']; norm_num
  have h3 : |4 * e * d + 1| ≤ 4 * |d| + 1 := by
    calc |4 * e * d + 1| ≤ |4 * e * d| + |1| := abs_add_le _ _
      _ = 4 * |d| + 1 := by rw [abs_mul, abs_mul, he']; norm_num
  apply max_le
  · simp only [abs_one]; rw [h1]; linarith [abs_nonneg d]
  · rw [h2]; linarith

lemma tele_bound (M : ℕ) : ∀ (ℓ : List (ℤ × ℤ)) (p : ℤ × ℤ) (t : ℤ),
    (∀ q ∈ p :: ℓ, 0 ≤ q.1 ∧ q.1 < M ∧ (q.2 = 1 ∨ q.2 = -1)) → 0 ≤ t → t < M →
    nu (Bm (-p.1) * ((p :: ℓ).map (fun q => Tm q.1 q.2)).prod * Bm t) ≤
      (4 * (M : ℤ) - 1) ^ (ℓ.length + 1) := by
  intro ℓ
  induction ℓ with
  | nil =>
    intro p t hq ht0 htM
    obtain ⟨hp0, hpM, hpe⟩ := hq p (by simp)
    have e : Bm (-p.1) * ([p].map (fun q => Tm q.1 q.2)).prod * Bm t = Am p.2 * Bm (t - p.1) := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one, Tm]
      rw [show Bm (-p.1) * (Bm p.1 * Am p.2 * Bm (-p.1)) * Bm t =
        (Bm (-p.1) * Bm p.1) * Am p.2 * (Bm (-p.1) * Bm t) by simp only [Matrix.mul_assoc],
        Bm_mul, Bm_mul, neg_add_cancel, Bm_zero, Matrix.one_mul]
      congr 2; ring
    rw [e]
    simp only [List.length_nil, zero_add, pow_one]
    exact nu_AB M p.2 (t - p.1) hpe (by rw [abs_le]; constructor <;> linarith)
  | cons p' ℓ ih =>
    intro p t hq ht0 htM
    obtain ⟨hp0, hpM, hpe⟩ := hq p (by simp)
    obtain ⟨hp'0, hp'M, hp'e⟩ := hq p' (by simp)
    have hq' : ∀ q ∈ p' :: ℓ, 0 ≤ q.1 ∧ q.1 < M ∧ (q.2 = 1 ∨ q.2 = -1) :=
      fun q hq0 => hq q (List.mem_cons_of_mem _ hq0)
    have e : Bm (-p.1) * ((p :: p' :: ℓ).map (fun q => Tm q.1 q.2)).prod * Bm t =
        (Am p.2 * Bm (p'.1 - p.1)) *
          (Bm (-p'.1) * ((p' :: ℓ).map (fun q => Tm q.1 q.2)).prod * Bm t) := by
      rw [List.map_cons, List.prod_cons]
      simp only [Tm]
      rw [show Bm (-p.1) * (Bm p.1 * Am p.2 * Bm (-p.1) * (List.map (fun q => Bm q.1 * Am q.2 * Bm (-q.1))
          (p' :: ℓ)).prod) * Bm t =
          (Bm (-p.1) * Bm p.1) * Am p.2 * Bm (-p.1) * (List.map (fun q => Bm q.1 * Am q.2 * Bm (-q.1))
          (p' :: ℓ)).prod * Bm t by simp only [Matrix.mul_assoc]]
      rw [Bm_mul, neg_add_cancel, Bm_zero, Matrix.one_mul,
        show Bm (-p.1) = Bm (p'.1 - p.1) * Bm (-p'.1) by rw [Bm_mul]; congr 1; ring]
      simp only [Matrix.mul_assoc]
    rw [e]
    have h1 := nu_mul (Am p.2 * Bm (p'.1 - p.1))
      (Bm (-p'.1) * ((p' :: ℓ).map (fun q => Tm q.1 q.2)).prod * Bm t)
    have h2 := nu_AB M p.2 (p'.1 - p.1) hpe (by rw [abs_le]; constructor <;> linarith)
    have h3 := ih p' t hq' ht0 htM
    have h4 := nu_nonneg (Bm (-p'.1) * ((p' :: ℓ).map (fun q => Tm q.1 q.2)).prod * Bm t)
    have hM1 : (0 : ℤ) ≤ 4 * (M : ℤ) - 1 := by linarith
    calc _ ≤ nu (Am p.2 * Bm (p'.1 - p.1)) *
          nu (Bm (-p'.1) * ((p' :: ℓ).map (fun q => Tm q.1 q.2)).prod * Bm t) := h1
      _ ≤ (4 * (M : ℤ) - 1) * (4 * (M : ℤ) - 1) ^ (ℓ.length + 1) :=
          mul_le_mul h2 h3 h4 hM1
      _ = (4 * (M : ℤ) - 1) ^ ((p' :: ℓ).length + 1) := by
          rw [List.length_cons]; ring

lemma ker_card (e : ℤ) (he : (e : ZMod Q) ≠ 0) :
    (Finset.univ.filter (fun t : ZMod Q => (e : ZMod Q) * t = 0)).card ≤ e.natAbs := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hn0 : 0 < e.natAbs := Int.natAbs_pos.mpr he0
  have key : ∀ t : ZMod Q, (e : ZMod Q) * t = 0 → Q ∣ e.natAbs * t.val := by
    intro t ht
    have h1 : ((e * (t.val : ℤ) : ℤ) : ZMod Q) = 0 := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]; exact ht
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h2 : ((Q : ℤ)).natAbs ∣ (e * (t.val : ℤ)).natAbs := Int.natAbs_dvd_natAbs.mpr h1
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
    exact h2
  calc (Finset.univ.filter (fun t : ZMod Q => (e : ZMod Q) * t = 0)).card
      ≤ (Finset.range e.natAbs).card := by
        apply Finset.card_le_card_of_injOn (fun t => e.natAbs * t.val / Q)
        · intro t ht
          simp only [Finset.coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul hQ]
          exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t) hn0
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht₁ ht₂
          have d1 := key t₁ ht₁
          have d2 := key t₂ ht₂
          have h3 : e.natAbs * t₁.val = e.natAbs * t₂.val := by
            have := congrArg (· * Q) heq
            simp only at this
            rwa [Nat.div_mul_cancel d1, Nat.div_mul_cancel d2] at this
          exact ZMod.val_injective Q (Nat.eq_of_mul_eq_mul_left hn0 h3)
    _ = e.natAbs := Finset.card_range _

lemma coset_card (e : ℤ) (he : (e : ZMod Q) ≠ 0) (c : ZMod Q) :
    (Finset.univ.filter (fun t : ZMod Q => (e : ZMod Q) * t = c)).card ≤ e.natAbs := by
  by_cases hne : ∃ t₀ : ZMod Q, (e : ZMod Q) * t₀ = c
  · obtain ⟨t₀, ht₀⟩ := hne
    calc (Finset.univ.filter (fun t : ZMod Q => (e : ZMod Q) * t = c)).card
        ≤ (Finset.univ.filter (fun t : ZMod Q => (e : ZMod Q) * t = 0)).card := by
          apply Finset.card_le_card_of_injOn (fun t => t - t₀)
          · intro t ht
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
            rw [mul_sub, ht, ht₀, sub_self]
          · intro t₁ _ t₂ _ heq
            simpa using heq
      _ ≤ e.natAbs := ker_card e he
  · push_neg at hne
    have : Finset.univ.filter (fun t : ZMod Q => (e : ZMod Q) * t = c) = ∅ := by
      ext t; simp [hne t]
    rw [this]; simp

lemma fix_card (G : Matrix (Fin 2) (Fin 2) ℤ) (r c : Fin 2)
    (h : (((G - 1) r c : ℤ) : ZMod Q) ≠ 0) :
    (Finset.univ.filter (fun y : ZMod Q × ZMod Q => y = phi G y)).card ≤
      Q * ((G - 1) r c).natAbs := by
  set a := G - 1 with ha
  have hrow : ∀ y : ZMod Q × ZMod Q, y = phi G y →
      ((a r 0 : ℤ) : ZMod Q) * y.1 + ((a r 1 : ℤ) : ZMod Q) * y.2 = 0 := by
    intro y hy
    have h1 := congrArg Prod.fst hy
    have h2 := congrArg Prod.snd hy
    simp only [phi] at h1 h2
    have r0 : ((a 0 0 : ℤ) : ZMod Q) * y.1 + ((a 0 1 : ℤ) : ZMod Q) * y.2 = 0 := by
      simp only [ha, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Int.cast_sub, Int.cast_one, sub_zero,
        Int.cast_zero]
      linear_combination -h1
    have r1 : ((a 1 0 : ℤ) : ZMod Q) * y.1 + ((a 1 1 : ℤ) : ZMod Q) * y.2 = 0 := by
      simp only [ha, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Int.cast_sub, Int.cast_one, sub_zero,
        Int.cast_zero]
      linear_combination -h2
    fin_cases r
    · exact r0
    · exact r1
  have hsub : Finset.univ.filter (fun y : ZMod Q × ZMod Q => y = phi G y) ⊆
      Finset.univ.filter (fun y : ZMod Q × ZMod Q =>
        ((a r 0 : ℤ) : ZMod Q) * y.1 + ((a r 1 : ℤ) : ZMod Q) * y.2 = 0) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hrow y hy
  refine (Finset.card_le_card hsub).trans ?_
  fin_cases c
  · -- solve for the first coordinate
    have h0 : ((a r 0 : ℤ) : ZMod Q) ≠ 0 := h
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    calc ∑ y2 : ZMod Q, ∑ y1 : ZMod Q,
          (if ((a r 0 : ℤ) : ZMod Q) * y1 + ((a r 1 : ℤ) : ZMod Q) * y2 = 0 then 1 else 0)
        ≤ ∑ _y2 : ZMod Q, (a r 0).natAbs := by
          apply Finset.sum_le_sum
          intro y2 _
          rw [← Finset.card_filter]
          have := coset_card (a r 0) h0 (-(((a r 1 : ℤ) : ZMod Q) * y2))
          refine le_trans (Finset.card_le_card ?_) this
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          linear_combination ht
      _ = Q * (a r 0).natAbs := by simp [ZMod.card]
  · have h1 : ((a r 1 : ℤ) : ZMod Q) ≠ 0 := h
    rw [Finset.card_filter, Fintype.sum_prod_type]
    calc ∑ y1 : ZMod Q, ∑ y2 : ZMod Q,
          (if ((a r 0 : ℤ) : ZMod Q) * y1 + ((a r 1 : ℤ) : ZMod Q) * y2 = 0 then 1 else 0)
        ≤ ∑ _y1 : ZMod Q, (a r 1).natAbs := by
          apply Finset.sum_le_sum
          intro y1 _
          rw [← Finset.card_filter]
          have := coset_card (a r 1) h1 (-(((a r 0 : ℤ) : ZMod Q) * y1))
          refine le_trans (Finset.card_le_card ?_) this
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          linear_combination ht
      _ = Q * (a r 1).natAbs := by simp [ZMod.card]

lemma entry_le_nu (X : Matrix (Fin 2) (Fin 2) ℤ) (r c : Fin 2) :
    |(X - 1) r c| ≤ nu X + 1 := by
  have h1 : |X r c| ≤ nu X := by
    have hr : |X r c| ≤ |X r 0| + |X r 1| := by
      fin_cases c
      · simp
      · simp
    have hr2 : |X r 0| + |X r 1| ≤ nu X := by
      fin_cases r
      · exact le_max_left _ _
      · exact le_max_right _ _
    linarith
  have h2 : |(1 : Matrix (Fin 2) (Fin 2) ℤ) r c| ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [Matrix.sub_apply]
  calc |X r c - (1 : Matrix (Fin 2) (Fin 2) ℤ) r c| ≤ |X r c| + |(1 : Matrix (Fin 2) (Fin 2) ℤ) r c| :=
        abs_sub _ _
    _ ≤ nu X + 1 := by linarith

end L5

open L5 in
theorem solution (M q L m : ℕ) (hM : 2 ≤ M) (hq : 1 ≤ q) (hL : 1 ≤ L)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 4 * L) (w : Fin m → Fin M) (ε : Fin m → ℤˣ) :
    (wordProd (Q := 2 ^ q) w ε = 1 →
      (wordProd (Q := 2 ^ q) w ε).trace / (((2 ^ q : ℕ) : ℂ) ^ 2) = 1) ∧
    (wordProd (Q := 2 ^ q) w ε ≠ 1 →
      ((wordProd (Q := 2 ^ q) w ε).trace / (((2 ^ q : ℕ) : ℂ) ^ 2)).re ≤
        (BL M L : ℝ) / (2 ^ q : ℕ)) := by
  have hQ0 : ((2 ^ q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by norm_num : 0 < 2) q).ne'
  constructor
  · intro h
    rw [h, Matrix.trace_one, Fintype.card_prod, ZMod.card]
    push_cast
    field_simp
  · intro h
    rw [wordProd_eq] at h ⊢
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    set G := (List.ofFn (fun j => Tm ((w j : ℕ) : ℤ) ((ε j : ℤ)))).prod with hG
    set s : ℤ := ((w 0 : ℕ) : ℤ) with hs
    rw [trace_conj G s] at ⊢
    have hne := P_ne_one_conj G s h
    obtain ⟨r, c, hrc⟩ := exists_entry (Q := 2 ^ q) _ hne
    have hfix := fix_card (Q := 2 ^ q) _ r c hrc
    -- the entry bound
    have hnu : nu (Bm (-s) * G * Bm s) ≤ (4 * (M : ℤ) - 1) ^ (m' + 1) := by
      have e1 : G = (List.map (fun q : ℤ × ℤ => Tm q.1 q.2) ((((w 0 : ℕ) : ℤ), ((ε 0 : ℤ))) ::
          List.ofFn (fun j : Fin m' => (((w j.succ : ℕ) : ℤ), ((ε j.succ : ℤ)))))).prod := by
        rw [hG, List.ofFn_succ, List.map_cons, List.map_ofFn]
        rfl
      rw [e1]
      have := tele_bound M (List.ofFn (fun j : Fin m' => (((w j.succ : ℕ) : ℤ), ((ε j.succ : ℤ)))))
        (((w 0 : ℕ) : ℤ), ((ε 0 : ℤ))) s ?_ (by rw [hs]; positivity)
        (by rw [hs]; exact_mod_cast (w 0).2)
      · rw [List.length_ofFn] at this
        exact this
      · intro q hq
        simp only [List.mem_cons, List.mem_ofFn] at hq
        rcases hq with hq | ⟨j, hj⟩
        · subst hq
          exact ⟨by positivity, by show ((w 0 : ℕ) : ℤ) < (M : ℤ); exact_mod_cast (w 0).2,
            Int.units_eq_one_or (ε 0) |>.imp
            (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)⟩
        · subst hj
          exact ⟨by positivity, by show ((w j.succ : ℕ) : ℤ) < (M : ℤ); exact_mod_cast (w j.succ).2,
            Int.units_eq_one_or (ε j.succ) |>.imp
            (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)⟩
    have hM2 : (2 : ℤ) ≤ M := by exact_mod_cast hM
    have hM1 : (1 : ℤ) ≤ 4 * (M : ℤ) - 1 := by linarith
    have hpow : (4 * (M : ℤ) - 1) ^ (m' + 1) ≤ (4 * (M : ℤ) - 1) ^ (4 * L) :=
      pow_le_pow_right₀ hM1 hm2
    have hentry := entry_le_nu (Bm (-s) * G * Bm s) r c
    have hBL : (((BL M L : ℕ) : ℤ)) = (4 * (M : ℤ) - 1) ^ (4 * L) + 1 := by
      unfold BL
      push_cast
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    have habs : (((Bm (-s) * G * Bm s - 1) r c).natAbs : ℤ) ≤ ((BL M L : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, hBL]; linarith
    have habsN : ((Bm (-s) * G * Bm s - 1) r c).natAbs ≤ BL M L := by exact_mod_cast habs
    have hcount : (Finset.univ.filter (fun y : ZMod (2 ^ q) × ZMod (2 ^ q) =>
        y = phi (Bm (-s) * G * Bm s) y)).card ≤ 2 ^ q * BL M L :=
      hfix.trans (Nat.mul_le_mul_left _ habsN)
    rw [trace_P]
    have hre : (((Finset.univ.filter (fun y : ZMod (2 ^ q) × ZMod (2 ^ q) =>
        y = phi (Bm (-s) * G * Bm s) y)).card : ℂ) / ((2 ^ q : ℕ) : ℂ) ^ 2).re =
        ((Finset.univ.filter (fun y : ZMod (2 ^ q) × ZMod (2 ^ q) =>
        y = phi (Bm (-s) * G * Bm s) y)).card : ℝ) / ((2 ^ q : ℕ) : ℝ) ^ 2 := by
      rw [show ((2 ^ q : ℕ) : ℂ) ^ 2 = ((((2 ^ q : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        show (((Finset.univ.filter (fun y : ZMod (2 ^ q) × ZMod (2 ^ q) =>
        y = phi (Bm (-s) * G * Bm s) y)).card : ℂ)) = ((((Finset.univ.filter
        (fun y : ZMod (2 ^ q) × ZMod (2 ^ q) => y = phi (Bm (-s) * G * Bm s) y)).card : ℝ)) : ℂ) by
        push_cast; rfl, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre]
    have hQpos : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hQpos]
    have hc : ((Finset.univ.filter (fun y : ZMod (2 ^ q) × ZMod (2 ^ q) =>
        y = phi (Bm (-s) * G * Bm s) y)).card : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) * (BL M L : ℝ) := by
      exact_mod_cast hcount
    calc ((Finset.univ.filter (fun y : ZMod (2 ^ q) × ZMod (2 ^ q) =>
          y = phi (Bm (-s) * G * Bm s) y)).card : ℝ) * ((2 ^ q : ℕ) : ℝ)
        ≤ ((2 ^ q : ℕ) : ℝ) * (BL M L : ℝ) * ((2 ^ q : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hc hQpos.le
      _ = (BL M L : ℝ) * ((2 ^ q : ℕ) : ℝ) ^ 2 := by ring
