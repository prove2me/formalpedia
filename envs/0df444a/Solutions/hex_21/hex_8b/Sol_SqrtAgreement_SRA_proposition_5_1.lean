-- Prove2me | solution 1 for SqrtAgreement.SRA.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T16:14:25.451729+00:00
-- url     : https://prove2.me/submissions/d6790305-0192-489c-9e6b-61960159c116

import Mathlib
import Definitions.hex_b2.hex_dc.Def_SqrtAgreement_SRA_Model

open Finset SqrtAgreement.SRA

namespace SRA51

/-- `√(A² − B) ≤ A − κλC + κλ²A/2` whenever `B ≥ κC²`. -/
lemma key_real (s A B C κ l : ℝ) (hs : 0 ≤ s) (hA : 0 ≤ A) (hsq : s ^ 2 ≤ A ^ 2 - B)
    (hB : κ * C ^ 2 ≤ B) (hκ : 0 ≤ κ) :
    s ≤ A - κ * l * C + κ * l ^ 2 * A / 2 := by
  rcases hA.eq_or_lt with h0 | hpos
  · subst h0
    have h1 : κ * C ^ 2 = 0 := by nlinarith [sq_nonneg s, mul_nonneg hκ (sq_nonneg C)]
    have h2 : κ * C = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · simp [h]
      · simp [pow_eq_zero_iff (two_ne_zero) |>.mp h]
    have hs0 : s = 0 := by nlinarith [sq_nonneg s]
    have : κ * l * C = l * (κ * C) := by ring
    rw [this, h2, hs0]; simp
  · set R := A - κ * l * C + κ * l ^ 2 * A / 2 with hR
    have hAR : A * R = A ^ 2 - κ * C ^ 2 / 2 + κ * (C - l * A) ^ 2 / 2 := by rw [hR]; ring
    have hAR1 : A ^ 2 - κ * C ^ 2 / 2 ≤ A * R := by
      rw [hAR]; nlinarith [mul_nonneg hκ (sq_nonneg (C - l * A))]
    have hx : κ * C ^ 2 ≤ A ^ 2 := by nlinarith [sq_nonneg s]
    have hpos1 : 0 ≤ A ^ 2 - κ * C ^ 2 / 2 := by nlinarith [mul_nonneg hκ (sq_nonneg C)]
    have hsq2 : (A * s) ^ 2 ≤ (A * R) ^ 2 := by
      have e1 : (A * s) ^ 2 ≤ A ^ 2 * (A ^ 2 - κ * C ^ 2) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg A)
      have e2 : A ^ 2 * (A ^ 2 - κ * C ^ 2) ≤ (A ^ 2 - κ * C ^ 2 / 2) ^ 2 := by
        nlinarith [sq_nonneg (κ * C ^ 2)]
      have e3 : (A ^ 2 - κ * C ^ 2 / 2) ^ 2 ≤ (A * R) ^ 2 :=
        pow_le_pow_left₀ hpos1 hAR1 2
      linarith
    have hARnn : 0 ≤ A * R := le_trans hpos1 hAR1
    have h3 : A * s ≤ A * R :=
      (pow_le_pow_iff_left₀ (mul_nonneg hA hs) hARnn two_ne_zero).mp hsq2
    exact le_of_mul_le_mul_left h3 hpos

variable {m k : ℕ}

lemma pair_le (G : GenModel m k) (hG : G.Valid) (a b : Fin k) :
    ∑ x, G.PX x * G.p x a * G.p x b ≤ Real.sqrt (G.agree a) * Real.sqrt (G.agree b) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (G.PX x) * G.p x a) (fun x => Real.sqrt (G.PX x) * G.p x b)
  have e1 : ∀ x, Real.sqrt (G.PX x) * G.p x a * (Real.sqrt (G.PX x) * G.p x b) =
      G.PX x * G.p x a * G.p x b := fun x => by
    have := Real.mul_self_sqrt (hG.1 x); linear_combination G.p x a * G.p x b * this
  have e2 : ∀ (c : Fin k) x, (Real.sqrt (G.PX x) * G.p x c) ^ 2 = G.PX x * G.p x c ^ 2 :=
    fun c x => by rw [mul_pow, Real.sq_sqrt (hG.1 x)]
  simp only [e1, e2] at hcs
  have hag : 0 ≤ G.agree a := Finset.sum_nonneg fun x _ => mul_nonneg (hG.1 x) (sq_nonneg _)
  rw [← Real.sqrt_mul hag]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)

lemma csGap_nonneg (G : GenModel m k) (hG : G.Valid) (a b : Fin k) : 0 ≤ G.csGap a b := by
  have hag : 0 ≤ G.agree a := Finset.sum_nonneg fun x _ => mul_nonneg (hG.1 x) (sq_nonneg _)
  have := pair_le G hG a b
  unfold GenModel.csGap
  rw [Real.sqrt_mul hag]
  linarith

lemma delta_nonneg (G : GenModel m k) (hG : G.Valid) : 0 ≤ G.delta := by
  unfold GenModel.delta
  split_ifs with h
  · exact Finset.le_inf' _ _ (fun yy _ => csGap_nonneg G hG yy.1 yy.2)
  · exact le_rfl

lemma pair_delta (G : GenModel m k) (hG : G.Valid) (a b : Fin k) (hab : a ≠ b) :
    ∑ x, G.PX x * G.p x a * G.p x b ≤
      Real.sqrt (G.agree a) * Real.sqrt (G.agree b) - G.delta := by
  have hne : ((Finset.univ : Finset (Fin k)).offDiag).Nonempty :=
    ⟨(a, b), by simp [hab]⟩
  have h1 : G.delta ≤ G.csGap a b := by
    unfold GenModel.delta
    rw [dif_pos hne]
    exact Finset.inf'_le (fun yy : Fin k × Fin k => G.csGap yy.1 yy.2) (b := (a, b))
      (by simp [hab])
  have hag : 0 ≤ G.agree a := Finset.sum_nonneg fun x _ => mul_nonneg (hG.1 x) (sq_nonneg _)
  unfold GenModel.csGap at h1
  rw [Real.sqrt_mul hag] at h1
  linarith

lemma agree_garble (G : GenModel m k) (q : Strat k) (y : Fin k) :
    (G.garble q).agree y =
      ∑ a, ∑ b, q a y * q b y * ∑ x, G.PX x * G.p x a * G.p x b := by
  simp only [GenModel.agree, GenModel.garble]
  have : ∀ x, G.PX x * (∑ y', G.p x y' * q y' y) ^ 2 =
      ∑ a, ∑ b, q a y * q b y * (G.PX x * G.p x a * G.p x b) := fun x => by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

lemma agree_nonneg (G : GenModel m k) (hG : G.Valid) (a : Fin k) : 0 ≤ G.agree a :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hG.1 x) (sq_nonneg _)

lemma garble_le (G : GenModel m k) (hG : G.Valid) (q : Strat k) (hq : Stoch q) (y : Fin k) :
    (G.garble q).agree y ≤ (∑ a, q a y * Real.sqrt (G.agree a)) ^ 2 -
      G.delta * ∑ a, ∑ b, (if a ≠ b then q a y * q b y else 0) := by
  rw [agree_garble, sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hqq : 0 ≤ q a y * q b y := mul_nonneg (hq.1 a y) (hq.1 b y)
  by_cases hab : a = b
  · subst hab
    have : ∑ x, G.PX x * G.p x a * G.p x a = Real.sqrt (G.agree a) * Real.sqrt (G.agree a) := by
      rw [Real.mul_self_sqrt (agree_nonneg G hG a)]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]; simp; ring_nf; rfl
  · rw [if_pos hab]
    have := mul_le_mul_of_nonneg_left (pair_delta G hG a b hab) hqq
    nlinarith

lemma C_sq_le (q : Strat k) (hq : Stoch q) (y : Fin k) :
    (∑ a, ∑ b, (if a ≠ b then Real.sqrt (q a y * q b y) else 0)) ^ 2 ≤
      (k : ℝ) ^ 2 * ∑ a, ∑ b, (if a ≠ b then q a y * q b y else 0) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k × Fin k)))
    (f := fun p => if p.1 ≠ p.2 then Real.sqrt (q p.1 y * q p.2 y) else 0)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product] at h
  have e : ∀ a b, (if a ≠ b then Real.sqrt (q a y * q b y) else 0) ^ 2 =
      (if a ≠ b then q a y * q b y else 0) := fun a b => by
    split_ifs
    · exact Real.sq_sqrt (mul_nonneg (hq.1 a y) (hq.1 b y))
    · simp
  simp only [e] at h
  push_cast at h
  linarith

lemma sram_le_sqrt (G : GenModel m k) (hG : G.Valid) : G.sram ≤ Real.sqrt k := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
    (f := fun y => Real.sqrt (G.agree y))
  simp only [Finset.card_univ, Fintype.card_fin, Real.sq_sqrt (agree_nonneg G hG _)] at h
  have hsum : ∑ y, G.agree y ≤ 1 := by
    unfold GenModel.agree
    rw [Finset.sum_comm, ← hG.2.1]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_of_le_one_right (hG.1 x) ?_
    rw [← hG.2.2.2 x]
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 : G.p x y ≤ 1 := by
      rw [← hG.2.2.2 x]
      exact Finset.single_le_sum (fun y _ => hG.2.2.1 x y) (Finset.mem_univ y)
    nlinarith [hG.2.2.1 x y]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  apply Real.le_sqrt_of_sq_le
  unfold GenModel.sram
  nlinarith

lemma sum_A (G : GenModel m k) (q : Strat k) (hq : Stoch q) :
    ∑ y, ∑ a, q a y * Real.sqrt (G.agree a) = G.sram := by
  rw [Finset.sum_comm]
  unfold GenModel.sram
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, hq.2 a, one_mul]

end SRA51

open SRA51

theorem solution {m k : ℕ} (G : GenModel m k) (q : Strat k) (hG : G.Valid)
    (hq : Stoch q) :
    (G.garble q).sram ≤
      G.sram - G.delta * uninf q ^ 2 * ((k : ℝ) - 1) / (2 * Real.sqrt (k : ℝ)) := by
  have hz : k < 2 → ∀ t : ℝ, t * ((k : ℝ) - 1) / (2 * Real.sqrt (k : ℝ)) = 0 := by
    intro h t; interval_cases k <;> simp
  set Γ := G.sram with hΓdef
  set δ := G.delta with hδdef
  set Ω := uninf q with hΩdef
  have hδ : 0 ≤ δ := delta_nonneg G hG
  set A : Fin k → ℝ := fun y => ∑ a, q a y * Real.sqrt (G.agree a) with hAdef
  set P : Fin k → ℝ := fun y => ∑ a, ∑ b, (if a ≠ b then q a y * q b y else 0) with hPdef
  set C : Fin k → ℝ := fun y => ∑ a, ∑ b, (if a ≠ b then Real.sqrt (q a y * q b y) else 0)
    with hCdef
  have hA0 : ∀ y, 0 ≤ A y := fun y =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hq.1 a y) (Real.sqrt_nonneg _)
  have hP0 : ∀ y, 0 ≤ P y := fun y => Finset.sum_nonneg fun a _ => Finset.sum_nonneg
    fun b _ => by split_ifs <;> first | exact le_rfl | exact mul_nonneg (hq.1 a y) (hq.1 b y)
  have hs' : ∀ y, Real.sqrt ((G.garble q).agree y) ^ 2 ≤ A y ^ 2 - δ * P y := fun y => by
    have h0 : 0 ≤ (G.garble q).agree y :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hG.1 x) (sq_nonneg _)
    rw [Real.sq_sqrt h0]
    exact garble_le G hG q hq y
  have hsumA : ∑ y, A y = Γ := sum_A G q hq
  by_cases hk : k < 2
  · rw [hz hk, sub_zero, ← hsumA]
    unfold GenModel.sram
    refine Finset.sum_le_sum fun y _ => ?_
    have := hs' y
    have := mul_nonneg hδ (hP0 y)
    exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (hA0 y) two_ne_zero).mp (by linarith)
  replace hk := not_lt.mp hk
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set K : ℝ := (k : ℝ) with hKdef
  set r := Real.sqrt K with hrdef
  have hr2 : r ^ 2 = K := Real.sq_sqrt (by linarith)
  have hr1 : 1 ≤ r := by rw [hrdef, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hΓr : Γ ≤ r := sram_le_sqrt G hG
  have hsumC : ∑ y, C y = K * (K - 1) * Ω := by
    rw [hΩdef]; unfold uninf
    have : K * (K - 1) ≠ 0 := by nlinarith
    rw [← mul_assoc, mul_one_div_cancel this, one_mul]
  set κ := δ / K ^ 2 with hκdef
  have hκ : 0 ≤ κ := div_nonneg hδ (sq_nonneg _)
  set l := K * (K - 1) * Ω / r with hldef
  have hy : ∀ y, Real.sqrt ((G.garble q).agree y) ≤
      A y - κ * l * C y + κ * l ^ 2 * A y / 2 := fun y => by
    refine key_real _ _ (δ * P y) _ _ _ (Real.sqrt_nonneg _) (hA0 y) (hs' y) ?_ hκ
    have := C_sq_le q hq y
    rw [hκdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hsum : (G.garble q).sram ≤ Γ - κ * l * (K * (K - 1) * Ω) + κ * l ^ 2 * Γ / 2 := by
    show ∑ y, Real.sqrt ((G.garble q).agree y) ≤ _
    refine (Finset.sum_le_sum fun y _ => hy y).trans (le_of_eq ?_)
    have e : ∀ y, A y - κ * l * C y + κ * l ^ 2 * A y / 2 =
        (1 + κ * l ^ 2 / 2) * A y - κ * l * C y := fun y => by ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumA, hsumC]
    ring
  have hr0 : 0 < r := by linarith
  have hD : 0 ≤ δ * Ω ^ 2 := mul_nonneg hδ (sq_nonneg _)
  set X := δ * Ω ^ 2 * (K - 1) ^ 2 / (2 * r) with hXdef
  have hX : 0 ≤ X := by positivity
  have e1 : κ * l * (K * (K - 1) * Ω) = 2 * X := by
    rw [hκdef, hldef, hXdef]; field_simp
  have e2 : κ * l ^ 2 * Γ / 2 = X * (Γ / r) := by
    rw [hκdef, hldef, hXdef, ← hr2]; field_simp
  have h3 : X * (Γ / r) ≤ X := mul_le_of_le_one_right hX ((div_le_one hr0).mpr hΓr)
  have h4 : δ * Ω ^ 2 * (K - 1) / (2 * r) ≤ X := by
    rw [hXdef]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by nlinarith) hD
  rw [e1, e2] at hsum
  linarith
