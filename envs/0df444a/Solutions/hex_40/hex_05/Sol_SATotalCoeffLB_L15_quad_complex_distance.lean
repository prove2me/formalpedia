-- Prove2me | solution 1 for SATotalCoeffLB.L15.quad_complex_distance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:17:08.676537+00:00
-- url     : https://prove2.me/submissions/d7356e37-5aac-4db5-91d1-ed97013f1523

import Mathlib

namespace SATotalCoeffLB.L15.QCD

open Finset

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {A : Type} [Fintype A] [DecidableEq A]

lemma two_sqrt_mul_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * (√a * √b) ≤ a + b := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [sq_nonneg (√a - √b)]

lemma ind_sq (p : Prop) [Decidable p] : (if p then (1:ℝ) else 0) ^ 2 = (if p then (1:ℝ) else 0) := by
  split_ifs <;> norm_num

lemma var_le (f : G → ℝ) (hf : ∀ g, f g ^ 2 = f g) (c : ℝ) (hc : 0 ≤ c)
    (hNc : (Fintype.card G : ℝ) * c = ∑ g, f g) (ht : 0 ≤ ∑ g, f g) :
    ∑ g, (f g - c) ^ 2 ≤ ∑ g, f g := by
  have : ∀ g, (f g - c) ^ 2 = f g - 2 * c * f g + c ^ 2 := by
    intro g; have := hf g; nlinarith
  rw [Finset.sum_congr rfl (fun g _ => this g)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  nlinarith [mul_nonneg hc ht]

lemma final_alg (N P E lam δ₀ t0 t1 c0 c1 : ℝ) (hN : 0 < N) (hP : 0 < P) (hδ : 0 < δ₀)
    (ht0 : 0 < t0) (ht1 : 0 ≤ t1) (hNc0 : N * c0 = t0) (hNc1 : N * c1 = t1)
    (hA : δ₀ * P * t0 ≤ E) (hB : δ₀ * P * t1 ≤ E)
    (hS : E ≤ lam * P * ((t0 + t1) / 2) + c1 * P * t0 + c0 * P * t1 - N * P * c0 * c1) :
    δ₀ * (δ₀ - lam) * (N * P) ≤ E := by
  have hkey : N * E ≤ N * lam * P * ((t0 + t1) / 2) + P * t0 * t1 := by
    have h := mul_le_mul_of_nonneg_left hS hN.le
    have : N * (lam * P * ((t0 + t1) / 2) + c1 * P * t0 + c0 * P * t1 - N * P * c0 * c1) =
        N * lam * P * ((t0 + t1) / 2) + P * t0 * (N * c1) + P * t1 * (N * c0)
          - P * (N * c0) * (N * c1) := by ring
    rw [this, hNc0, hNc1] at h; linarith
  have hspos : 0 < t0 + t1 := by linarith
  have hEs : δ₀ * P * (t0 + t1) / 2 ≤ E := by linarith
  have h4 : 4 * (t0 * t1) ≤ (t0 + t1) ^ 2 := by nlinarith [sq_nonneg (t0 - t1)]
  have hPs : 0 < P * (t0 + t1) := mul_pos hP hspos
  have hs2 : 2 * N * (δ₀ - lam) ≤ t0 + t1 := by
    have hNE := mul_le_mul_of_nonneg_left hEs hN.le
    have : (P * (t0 + t1)) * (2 * N * (δ₀ - lam)) ≤ (P * (t0 + t1)) * (t0 + t1) := by
      nlinarith [mul_le_mul_of_nonneg_left h4 hP.le]
    exact le_of_mul_le_mul_left this hPs
  have hdp : 0 ≤ δ₀ * P := (mul_pos hδ hP).le
  nlinarith [mul_le_mul_of_nonneg_left hs2 hdp]

lemma slab (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (C₀ : Submodule (ZMod 2) (A → ZMod 2)) (δ₀ : ℝ)
    (hd : ∀ z ∈ C₀, z ≠ 0 →
      δ₀ * Fintype.card A ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ))
    (hδ : 0 < δ₀) (hlt : lam < δ₀)
    (y : G → A → ZMod 2) (h0 : ∀ g, (fun b => y g b) ∈ C₀)
    (h1 : ∀ h, (fun b => y (h * (φ b)⁻¹) b) ∈ C₀) (hy : ∃ g b, y g b ≠ 0) :
    δ₀ * (δ₀ - lam) * ((Fintype.card G : ℝ) * Fintype.card A) ≤
      ∑ g, ∑ b, (if y g b ≠ 0 then (1:ℝ) else 0) := by
  classical
  have hNpos : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨g₀, b₀, hgb⟩ := hy
  have hPpos : (0:ℝ) < Fintype.card A := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨b₀⟩)
  set u : G → ℝ := fun g => if (fun b => y g b) ≠ 0 then 1 else 0 with hu
  set v : G → ℝ := fun h => if (fun b => y (h * (φ b)⁻¹) b) ≠ 0 then 1 else 0 with hv
  set E : ℝ := ∑ g, ∑ b, (if y g b ≠ 0 then (1:ℝ) else 0) with hE
  set t0 := ∑ g, u g with ht0
  set t1 := ∑ g, v g with ht1
  have hcard : ∀ z : A → ZMod 2, ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ) =
      ∑ b, (if z b ≠ 0 then (1:ℝ) else 0) := by
    intro z; rw [Finset.natCast_card_filter]
  have hA : δ₀ * Fintype.card A * t0 ≤ E := by
    rw [ht0, Finset.mul_sum]
    apply Finset.sum_le_sum; intro g _
    simp only [u]
    split_ifs with h
    · have := hd _ (h0 g) h; rw [hcard] at this; simpa using this
    · simp only [mul_zero]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hswap : ∑ h, ∑ b, (if y (h * (φ b)⁻¹) b ≠ 0 then (1:ℝ) else 0) = E := by
    rw [Finset.sum_comm]
    conv_rhs => rw [hE, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    exact Fintype.sum_equiv (Equiv.mulRight (φ b)⁻¹) _ _ (fun h => rfl)
  have hB : δ₀ * Fintype.card A * t1 ≤ E := by
    rw [← hswap, ht1, Finset.mul_sum]
    apply Finset.sum_le_sum; intro h _
    simp only [v]
    split_ifs with hh
    · have := hd _ (h1 h) hh; rw [hcard] at this; simpa using this
    · simp only [mul_zero]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hC : E ≤ ∑ g, ∑ b, u g * v (g * φ b) := by
    apply Finset.sum_le_sum; intro g _; apply Finset.sum_le_sum; intro b _
    by_cases hb : y g b ≠ 0
    · have hu1 : u g = 1 := by
        simp only [u]; rw [if_pos]; intro hc; exact hb (by simpa using congrFun hc b)
      have hv1 : v (g * φ b) = 1 := by
        simp only [v]; rw [if_pos]; intro hc; exact hb (by simpa using congrFun hc b)
      rw [if_pos hb, hu1, hv1]; norm_num
    · rw [if_neg hb]; simp only [u, v]; split_ifs <;> norm_num
  have hu01 : ∀ g, u g ^ 2 = u g := fun g => ind_sq _
  have hv01 : ∀ g, v g ^ 2 = v g := fun g => ind_sq _
  have hunn : ∀ g, 0 ≤ u g := fun g => by simp only [u]; split_ifs <;> norm_num
  have hvnn : ∀ g, 0 ≤ v g := fun g => by simp only [v]; split_ifs <;> norm_num
  have ht0nn : 0 ≤ t0 := Finset.sum_nonneg (fun g _ => hunn g)
  have ht1nn : 0 ≤ t1 := Finset.sum_nonneg (fun g _ => hvnn g)
  have ht0pos : 0 < t0 := by
    have hug : u g₀ = 1 := by
      simp only [u]; rw [if_pos]; intro hc; exact hgb (by simpa using congrFun hc b₀)
    have : u g₀ ≤ t0 := Finset.single_le_sum (fun g _ => hunn g) (Finset.mem_univ g₀)
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card G : ℝ) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (Fintype.card A : ℝ) := ⟨_, rfl⟩
  rw [← hN] at hNpos ⊢
  rw [← hP] at hPpos hA hB hR ⊢
  obtain ⟨c0, hc0⟩ : ∃ c : ℝ, c = t0 / N := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = t1 / N := ⟨_, rfl⟩
  have hNc0 : N * c0 = t0 := by rw [hc0]; field_simp
  have hNc1 : N * c1 = t1 := by rw [hc1]; field_simp
  have hc0nn : 0 ≤ c0 := by rw [hc0]; exact div_nonneg ht0nn hNpos.le
  have hc1nn : 0 ≤ c1 := by rw [hc1]; exact div_nonneg ht1nn hNpos.le
  have hsumc : ∀ c : ℝ, ∑ _g : G, c = N * c := by
    intro c; simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have hsumcA : ∀ c : ℝ, ∑ _b : A, c = P * c := by
    intro c; simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hP]
  have hu0 : ∑ g, (u g - c0) = 0 := by
    rw [Finset.sum_sub_distrib, hsumc, hNc0]; ring
  have hv0 : ∑ g, (v g - c1) = 0 := by
    rw [Finset.sum_sub_distrib, hsumc, hNc1]; ring
  have hvshift : ∀ b, ∑ g, v (g * φ b) = t1 := fun b =>
    Fintype.sum_equiv (Equiv.mulRight (φ b)) _ _ (fun g => rfl)
  have hdecomp : ∑ g, ∑ b, (u g - c0) * (v (g * φ b) - c1) =
      (∑ g, ∑ b, u g * v (g * φ b)) - c1 * P * t0 - c0 * P * t1 + N * P * c0 * c1 := by
    have e : ∀ g b, (u g - c0) * (v (g * φ b) - c1) =
        u g * v (g * φ b) - c1 * u g - c0 * v (g * φ b) + c0 * c1 := by intros; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e1 : ∑ g, ∑ _b : A, c1 * u g = c1 * P * t0 := by
      simp only [hsumcA, ht0, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    have e2 : ∑ g, ∑ b, c0 * v (g * φ b) = c0 * P * t1 := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hvshift, hsumcA]; ring
    have e3 : ∑ _g : G, ∑ _b : A, c0 * c1 = N * P * c0 * c1 := by
      simp only [hsumcA, hsumc]; ring
    rw [e1, e2, e3]
  have hbil := hR (fun g => u g - c0) (fun g => v g - c1) hu0 hv0
  have hvu := var_le u hu01 c0 hc0nn (by rw [← hN]; exact hNc0) ht0nn
  have hvv := var_le v hv01 c1 hc1nn (by rw [← hN]; exact hNc1) ht1nn
  have hsq0 : √(∑ g, (u g - c0) ^ 2) ≤ √t0 := Real.sqrt_le_sqrt hvu
  have hsq1 : √(∑ g, (v g - c1) ^ 2) ≤ √t1 := Real.sqrt_le_sqrt hvv
  have hprod : √(∑ g, (u g - c0) ^ 2) * √(∑ g, (v g - c1) ^ 2) ≤ √t0 * √t1 :=
    mul_le_mul hsq0 hsq1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2s := two_sqrt_mul_le t0 t1 ht0nn ht1nn
  have hlp : 0 ≤ lam * P := mul_nonneg hlam hPpos.le
  have hbil' : ∑ g, ∑ b, (u g - c0) * (v (g * φ b) - c1) ≤ lam * P * ((t0 + t1) / 2) := by
    have h := (abs_le.mp hbil).2
    calc _ ≤ lam * P * √(∑ g, (u g - c0) ^ 2) * √(∑ g, (v g - c1) ^ 2) := h
      _ = lam * P * (√(∑ g, (u g - c0) ^ 2) * √(∑ g, (v g - c1) ^ 2)) := by ring
      _ ≤ lam * P * (√t0 * √t1) := mul_le_mul_of_nonneg_left hprod hlp
      _ ≤ lam * P * ((t0 + t1) / 2) := mul_le_mul_of_nonneg_left (by linarith) hlp
  have hS : E ≤ lam * P * ((t0 + t1) / 2) + c1 * P * t0 + c0 * P * t1 - N * P * c0 * c1 := by
    linarith
  exact final_alg N P E lam δ₀ t0 t1 c0 c1 hNpos hPpos hδ ht0pos ht1nn hNc0 hNc1 hA hB hS

end SATotalCoeffLB.L15.QCD

open SATotalCoeffLB.L15.QCD in
theorem solution {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {A : Type} [Fintype A] [DecidableEq A] (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (C₀ : Submodule (ZMod 2) (A → ZMod 2)) (δ₀ : ℝ)
    (hd : ∀ z ∈ C₀, z ≠ 0 →
      δ₀ * Fintype.card A ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ))
    (x : G → A → A → ZMod 2)
    (hx : (∀ g a, (fun b => x g a b) ∈ C₀) ∧ (∀ g b, (fun a => x g a b) ∈ C₀) ∧
      (∀ h a, (fun b => x ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀) ∧
      (∀ h b, (fun a => x ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀))
    (hx0 : x ≠ 0) :
    δ₀ * δ₀ * (δ₀ - lam) * (Fintype.card G * Fintype.card A * Fintype.card A) ≤
      ((Finset.univ.filter fun p : G × A × A => x p.1 p.2.1 p.2.2 ≠ 0).card : ℝ) := by
  classical
  by_cases hcase : δ₀ ≤ lam
  · have h1 : δ₀ * δ₀ * (δ₀ - lam) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (by linarith)
    have h2 : (0:ℝ) ≤ (Fintype.card G * Fintype.card A * Fintype.card A : ℝ) := by positivity
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg h1 h2) (Nat.cast_nonneg _)
  push Not at hcase
  have hδ : 0 < δ₀ := lt_of_le_of_lt hlam hcase
  obtain ⟨g, a, b, hgab⟩ : ∃ g a b, x g a b ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hx0 (funext fun g => funext fun a => funext fun b => hcon g a b)
  have hz : (fun a' => x g a' b) ∈ C₀ := hx.2.1 g b
  have hz0 : (fun a' => x g a' b) ≠ 0 := fun h => hgab (by simpa using congrFun h a)
  have hZ := hd _ hz hz0
  rw [Finset.natCast_card_filter] at hZ
  have htot : ((Finset.univ.filter fun p : G × A × A => x p.1 p.2.1 p.2.2 ≠ 0).card : ℝ) =
      ∑ a', ∑ g', ∑ b', (if x g' a' b' ≠ 0 then (1:ℝ) else 0) := by
    rw [Finset.natCast_card_filter]; simp only [Fintype.sum_prod_type]; exact Finset.sum_comm
  rw [htot]
  set K : ℝ := δ₀ * (δ₀ - lam) * ((Fintype.card G : ℝ) * Fintype.card A) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]; have := sub_pos.mpr hcase; positivity
  have hslab : ∀ a', (if x g a' b ≠ 0 then K else 0) ≤
      ∑ g', ∑ b', (if x g' a' b' ≠ 0 then (1:ℝ) else 0) := by
    intro a'
    split_ifs with ha'
    · refine slab φ lam hlam hR C₀ δ₀ hd hδ hcase (fun g' b' => x g' a' b')
        (fun g' => hx.1 g' a') (fun h => ?_) ⟨g, b, ha'⟩
      have := hx.2.2.1 (φ a' * h) a'
      simpa [mul_assoc] using this
    · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have hsum := Finset.sum_le_sum (fun a' (_ : a' ∈ Finset.univ) => hslab a')
  have hKs : ∑ a', (if x g a' b ≠ 0 then K else 0) =
      K * ∑ a', (if x g a' b ≠ 0 then (1:ℝ) else 0) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; split_ifs <;> simp
  rw [hKs] at hsum
  have := mul_le_mul_of_nonneg_left hZ hK0
  calc δ₀ * δ₀ * (δ₀ - lam) * (Fintype.card G * Fintype.card A * Fintype.card A)
      = K * (δ₀ * Fintype.card A) := by rw [hK]; ring
    _ ≤ _ := this
    _ ≤ _ := hsum
