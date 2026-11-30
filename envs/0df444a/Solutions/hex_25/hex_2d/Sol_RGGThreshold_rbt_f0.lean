-- Prove2me | solution 1 for RGGThreshold.rbt_f0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:12:30.401765+00:00
-- url     : https://prove2.me/submissions/95408f04-96a2-4c86-b812-ab2b3632b6a8

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf
import Theorems.hex_3a.hex_b7.Thm_RGGThreshold_rbf52_zp
import Theorems.hex_e0.hex_7d.Thm_RGGThreshold_rbf52_lam_lip
import Theorems.hex_6c.hex_e7.Thm_RGGThreshold_rbt_flam

open MeasureTheory

namespace RBTf0
open RGGThreshold

lemma cadj_abs_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : SimpleGraph (Fin n))
    (i j : Fin n) : |centredAdj p H i j| ≤ 1 := by
  unfold centredAdj
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma cadj_self {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i : Fin n) :
    centredAdj p H i i = -p := by
  simp [centredAdj]

lemma aCoef_nonneg (p : ℝ) : 0 ≤ aCoef p := by
  unfold aCoef gaussPDF
  exact ProbabilityTheory.gaussianPDFReal_nonneg _ _ _

lemma lam_eq {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (H : SimpleGraph (Fin n))
    {Λ : ℝ} (hΛ : Λ = aCoef p / (p * (1 - p))) {i j : Fin n} (hij : i ≠ j) :
    lam p H i j = Λ * centredAdj p H i j := by
  have h1 : (1 - p) ≠ 0 := by intro h; linarith
  have h2 : p ≠ 0 := ne_of_gt hp0
  subst hΛ
  unfold lam centredAdj
  rw [if_neg hij]
  split_ifs
  · field_simp
  · field_simp; ring

lemma lam_self {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i : Fin n) : lam p H i i = 0 := by
  simp [lam]

lemma lam_symm {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i j : Fin n) :
    lam p H j i = lam p H i j := by
  unfold lam
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg (Ne.symm h), if_neg h]
    by_cases hA : H.Adj i j
    · rw [if_pos hA, if_pos (H.adj_symm hA)]
    · rw [if_neg hA, if_neg (fun h' => hA (H.adj_symm h'))]

lemma lam_abs_le {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (H : SimpleGraph (Fin n))
    {Λ : ℝ} (hΛ : Λ = aCoef p / (p * (1 - p))) (i j : Fin n) :
    |lam p H i j| ≤ Λ * |centredAdj p H i j| := by
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛ]; exact div_nonneg (aCoef_nonneg p) (mul_nonneg hp0.le (by linarith))
  by_cases h : i = j
  · subst h; rw [lam_self, abs_zero]; exact mul_nonneg hΛ0 (abs_nonneg _)
  · rw [lam_eq hp0 hp1 H hΛ h, abs_mul, abs_of_nonneg hΛ0]

lemma lam_abs_le' {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (H : SimpleGraph (Fin n))
    {Λ : ℝ} (hΛ : Λ = aCoef p / (p * (1 - p))) (i j : Fin n) :
    |lam p H i j| ≤ Λ := by
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛ]; exact div_nonneg (aCoef_nonneg p) (mul_nonneg hp0.le (by linarith))
  calc |lam p H i j| ≤ Λ * |centredAdj p H i j| := lam_abs_le hp0 hp1 H hΛ i j
    _ ≤ Λ * 1 := by gcongr; exact cadj_abs_le_one hp0.le hp1.le H i j
    _ = Λ := mul_one _

lemma sum_tail {n : ℕ} (v : Fin n) (g : Fin n → ℝ) :
    ∑ r, (if v < r then g r else 0) = ∑ r ∈ tailSet n (v.val + 1), g r := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext r
  simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  omega

lemma pair_bound {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (H : SimpleGraph (Fin n))
    {Λ : ℝ} (hΛ : Λ = aCoef p / (p * (1 - p))) (T : Finset (Fin n))
    {i j : Fin n} (hij : i ≠ j) {X : ℝ}
    (hX : |∑ r ∈ T, centredAdj p H i r * centredAdj p H j r| ≤ X) :
    |∑ r ∈ T, lam p H i r * lam p H j r| ≤ Λ ^ 2 * (X + 2 * p) := by
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛ]; exact div_nonneg (aCoef_nonneg p) (mul_nonneg hp0.le (by linarith))
  let f : Fin n → ℝ := fun r =>
    lam p H i r * lam p H j r - Λ ^ 2 * (centredAdj p H i r * centredAdj p H j r)
  have hsplit : ∑ r ∈ T, lam p H i r * lam p H j r =
      Λ ^ 2 * ∑ r ∈ T, centredAdj p H i r * centredAdj p H j r + ∑ r ∈ T, f r := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; simp only [f]; ring
  have hf0 : ∀ r, r ≠ i ∧ r ≠ j → f r = 0 := by
    intro r ⟨h1, h2⟩
    simp only [f]
    rw [lam_eq hp0 hp1 H hΛ (Ne.symm h1), lam_eq hp0 hp1 H hΛ (Ne.symm h2)]; ring
  have hfi : |f i| ≤ Λ ^ 2 * p := by
    simp only [f]
    rw [lam_self, cadj_self, lam_eq hp0 hp1 H hΛ (Ne.symm hij)]
    have := cadj_abs_le_one hp0.le hp1.le H j i
    rw [show (0 : ℝ) * (Λ * centredAdj p H j i) - Λ ^ 2 * (-p * centredAdj p H j i) =
      Λ ^ 2 * p * centredAdj p H j i by ring]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc Λ ^ 2 * p * |centredAdj p H j i| ≤ Λ ^ 2 * p * 1 := by gcongr
      _ = _ := by ring
  have hfj : |f j| ≤ Λ ^ 2 * p := by
    simp only [f]
    rw [lam_self, cadj_self, lam_eq hp0 hp1 H hΛ hij]
    have := cadj_abs_le_one hp0.le hp1.le H i j
    rw [show Λ * centredAdj p H i j * 0 - Λ ^ 2 * (centredAdj p H i j * -p) =
      Λ ^ 2 * p * centredAdj p H i j by ring]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc Λ ^ 2 * p * |centredAdj p H i j| ≤ Λ ^ 2 * p * 1 := by gcongr
      _ = _ := by ring
  have hsumf : |∑ r ∈ T, f r| ≤ 2 * (Λ ^ 2 * p) := by
    calc |∑ r ∈ T, f r| ≤ ∑ r ∈ T, |f r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r, |f r| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => abs_nonneg _)
      _ = |f i| + |f j| := Fintype.sum_eq_add i j hij (fun r hr => by rw [hf0 r hr, abs_zero])
      _ ≤ _ := by linarith
  rw [hsplit]
  calc |Λ ^ 2 * ∑ r ∈ T, centredAdj p H i r * centredAdj p H j r + ∑ r ∈ T, f r|
      ≤ |Λ ^ 2 * ∑ r ∈ T, centredAdj p H i r * centredAdj p H j r| + |∑ r ∈ T, f r| :=
        abs_add_le _ _
    _ ≤ Λ ^ 2 * X + 2 * (Λ ^ 2 * p) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        gcongr
    _ = _ := by ring

lemma lamS_close {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (d : ℕ)
    (H : SimpleGraph (Fin n)) (s : ℕ) (W : Fin n → Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    |lamS p d H s W i j - lam p H i j| ≤ Real.sqrt d * |ipUpTo s W i j| := by
  obtain ⟨-, -, -, h1, h2⟩ := rbf52_zp p hp0 hp1
  unfold lamS lam alphaS
  rw [if_neg hij]
  by_cases hA : H.Adj i j
  · simp only [hA, if_true]
    rw [← h1]
    have := rbf52_lam_lip (-zp p + Real.sqrt d * ipUpTo s W i j) (-zp p)
    have e : -zp p + Real.sqrt d * ipUpTo s W i j - -zp p = Real.sqrt d * ipUpTo s W i j := by
      ring
    rw [e, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    exact this
  · simp only [hA, if_false]
    rw [← h2]
    have := rbf52_lam_lip (zp p - Real.sqrt d * ipUpTo s W i j) (zp p)
    have e : zp p - Real.sqrt d * ipUpTo s W i j - zp p = -(Real.sqrt d * ipUpTo s W i j) := by
      ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    rw [show -millsLam (zp p - Real.sqrt d * ipUpTo s W i j) - -millsLam (zp p) =
      -(millsLam (zp p - Real.sqrt d * ipUpTo s W i j) - millsLam (zp p)) by ring, abs_neg]
    exact this

lemma ip_symm {n : ℕ} (s : ℕ) (W : Fin n → Fin n → ℝ) (i j : Fin n) :
    ipUpTo s W j i = ipUpTo s W i j := by
  unfold ipUpTo
  apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring

lemma q_bound {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (H : SimpleGraph (Fin n))
    (v : Fin n) {Λ : ℝ} (hΛ : Λ = aCoef p / (p * (1 - p))) {X : ℝ}
    (hX : ∀ i j : Fin n, i ≠ j →
      |∑ r ∈ tailSet n (v.val + 1), centredAdj p H i r * centredAdj p H j r| ≤ X)
    (hz : 0 ≤ zp p) {i j : Fin n} (hij : i ≠ j) :
    |qS p d H v i j| ≤ Λ * (zp p + Λ) * (Λ ^ 2 * (X + 2 * p)) / Real.sqrt d := by
  unfold qS
  rw [sum_tail, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [abs_mul, abs_mul]
  have h1 := lam_abs_le' hp0 hp1 H hΛ i j
  have h2 : |zp p - lam p H i j| ≤ zp p + Λ := by
    calc |zp p - lam p H i j| ≤ |zp p| + |lam p H i j| := abs_sub _ _
      _ ≤ zp p + Λ := by rw [abs_of_nonneg hz]; linarith
  have h3 := pair_bound hp0 hp1 H hΛ (tailSet n (v.val + 1)) hij (hX i j hij)
  have hΛ0 : 0 ≤ Λ := le_trans (abs_nonneg _) h1
  gcongr

lemma M_dec {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i j : Fin n, v < i → i < j →
      |lamS p d H v.val W i j + qS p d H v i j - lam p H i j| ≤ δ)
    (i j : Fin n) :
    |rbtM p d H v W i j - Real.sqrt d / 2 * (if v < i ∧ v < j then lam p H i j else 0)| ≤
      Real.sqrt d / 2 * δ := by
  have hs : 0 ≤ Real.sqrt d / 2 := by positivity
  unfold rbtM
  by_cases h1 : v < i ∧ i < j
  · rw [if_pos h1, if_pos ⟨h1.1, h1.1.trans h1.2⟩, ← mul_sub, abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (h i j h1.1 h1.2) hs
  · rw [if_neg h1]
    by_cases h2 : v < j ∧ j < i
    · rw [if_pos h2, if_pos ⟨h2.1.trans h2.2, h2.1⟩, lam_symm p H j i, ← mul_sub, abs_mul,
        abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (h j i h2.1 h2.2) hs
    · rw [if_neg h2]
      by_cases h3 : v < i ∧ v < j
      · have hij : i = j := by
          rcases lt_trichotomy i j with h' | h' | h'
          · exact absurd ⟨h3.1, h'⟩ h1
          · exact h'
          · exact absurd ⟨h3.2, h'⟩ h2
        subst hij
        rw [if_pos h3, lam_self]; simp only [mul_zero, sub_zero, abs_zero]; positivity
      · rw [if_neg h3]; simp only [mul_zero, sub_zero, abs_zero]; positivity


lemma consts {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (B : ℕ)
    (hpl : (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p) (hp13 : p ≤ 1 / 3) :
    0 < p ∧ 1 ≤ Real.log n ∧ 0 ≤ zp p ∧ zp p ≤ 6 * Real.log n ∧
      aCoef p / (p * (1 - p)) ≤ 6 * Real.log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have := Real.exp_one_lt_d9
    linarith
  have hLB : 1 ≤ Real.log n ^ B := one_le_pow₀ hL
  have hr0 : 0 < (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have hpge : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ p := by nlinarith
  have hp0 : 0 < p := lt_of_lt_of_le hr0 hpge
  obtain ⟨hz0, hz1, ha, -, -⟩ := rbf52_zp p hp0 hp13
  have hlog : Real.log (1 / p) ≤ Real.log n := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hr0 hpge
    rw [Real.log_rpow hn0] at this
    linarith
  have hsq : Real.sqrt (2 * Real.log (1 / p)) ≤ 2 * Real.log n := by
    calc Real.sqrt (2 * Real.log (1 / p)) ≤ Real.sqrt ((2 * Real.log n) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.log n := Real.sqrt_sq (by linarith)
  have hz : zp p ≤ 3 * Real.log n := by linarith
  refine ⟨hp0, hL, by linarith, by linarith, ?_⟩
  have hd : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  rw [div_le_iff₀ hd]
  have h1 : aCoef p ≤ 4 * Real.log n * p := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ Real.log n) hp0.le)
    (by linarith : (0:ℝ) ≤ 2 - 6 * p)]

lemma numB {L K p t s Λ r Q : ℝ} (hL : 1 ≤ L) (hK : 0 < K) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ht : 1 ≤ t) (hs : 0 < s) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 6 * L) (hr0 : 0 ≤ r) (hr : r ≤ L * t)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2592 * L ^ 4) :
    s / 2 * (Λ * (K * p * t ^ 2)) + t ^ 2 * (s / 2 * ((10 * r + Q * p * (K * r + 2)) / s)) ≤
      (3 * K + 5 + 1296 * (K + 2)) * L ^ 5 * (s * t ^ 2 * p + t ^ 3) := by
  have hL5 : L ≤ L ^ 5 := le_self_pow₀ hL (by norm_num)
  have e2 : t ^ 2 * (s / 2 * ((10 * r + Q * p * (K * r + 2)) / s)) =
      t ^ 2 * (10 * r + Q * p * (K * r + 2)) / 2 := by
    field_simp
  have hX : 0 ≤ s * t ^ 2 * p := by positivity
  have h1 : s / 2 * (Λ * (K * p * t ^ 2)) ≤ 3 * K * L ^ 5 * (s * t ^ 2 * p) := by
    have : s / 2 * (Λ * (K * p * t ^ 2)) = (Λ / 2) * K * (s * t ^ 2 * p) := by ring
    rw [this]
    calc Λ / 2 * K * (s * t ^ 2 * p) ≤ (3 * L ^ 5) * K * (s * t ^ 2 * p) := by
          gcongr; linarith
      _ = 3 * K * L ^ 5 * (s * t ^ 2 * p) := by ring
  have hLt : 1 ≤ L * t := by nlinarith
  have h2 : 10 * r ≤ 10 * L ^ 5 * t := by nlinarith
  have h3 : Q * p * (K * r + 2) ≤ 2592 * (K + 2) * L ^ 5 * t := by
    have a1 : K * r + 2 ≤ (K + 2) * (L * t) := by nlinarith
    have a2 : Q * p ≤ 2592 * L ^ 4 := by nlinarith
    calc Q * p * (K * r + 2) ≤ 2592 * L ^ 4 * ((K + 2) * (L * t)) := by
          apply mul_le_mul a2 a1 (by positivity) (by positivity)
      _ = 2592 * (K + 2) * L ^ 5 * t := by ring
  rw [e2]
  have h4 : t ^ 2 * (10 * r + Q * p * (K * r + 2)) / 2 ≤
      t ^ 2 * (10 * L ^ 5 * t + 2592 * (K + 2) * L ^ 5 * t) / 2 := by
    gcongr
  have h5 : 0 ≤ L ^ 5 * t ^ 3 := by positivity
  have h6 : 0 ≤ L ^ 5 * (s * t ^ 2 * p) := by positivity
  nlinarith [mul_nonneg hK.le h5, mul_nonneg hK.le h6]


lemma numE {L K p t s r Q : ℝ} (hL : 1 ≤ L) (hK : 0 < K) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ht : 1 ≤ t) (hs : 0 < s) (hr0 : 0 ≤ r) (hr : r ≤ L * t)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2592 * L ^ 4) :
    (10 * r + Q * p * (K * r + 2)) / s ≤ (10 + 2592 * (K + 2)) * L ^ 5 * t / s := by
  have hL5 : L ≤ L ^ 5 := le_self_pow₀ hL (by norm_num)
  have hLt : 1 ≤ L * t := by nlinarith
  have h2 : 10 * r ≤ 10 * L ^ 5 * t := by nlinarith
  have h3 : Q * p * (K * r + 2) ≤ 2592 * (K + 2) * L ^ 5 * t := by
    have a1 : K * r + 2 ≤ (K + 2) * (L * t) := by nlinarith
    have a2 : Q * p ≤ 2592 * L ^ 4 := by nlinarith
    calc Q * p * (K * r + 2) ≤ 2592 * L ^ 4 * ((K + 2) * (L * t)) := by
          apply mul_le_mul a2 a1 (by positivity) (by positivity)
      _ = 2592 * (K + 2) * L ^ 5 * t := by ring
  apply div_le_div_of_nonneg_right _ hs.le
  linarith

lemma idT2 (K L t s c : ℝ) (hs : s ≠ 0) :
    c * L ^ 5 * t / s / 2 * (6 * L * (K * t ^ 2)) = 3 * K * c * L ^ 6 * (t ^ 3 / s) := by
  field_simp; ring

lemma idb1 (s t p : ℝ) (hs : s ≠ 0) :
    (s * t ^ 2 * p + t ^ 3) * (t / s ^ 2) = p * (t ^ 3 / s) + (t ^ 3 / s) * (t / s) := by
  field_simp

lemma idb2 (s t p : ℝ) (hs : s ≠ 0) :
    (s * t ^ 2 * p + t ^ 3) * (t ^ 2 / s ^ 3) =
      p * (t ^ 3 / s) * (t / s) + (t ^ 3 / s) * (t / s) ^ 2 := by
  field_simp

lemma numC {L ℓ K C₁ p t s Λ r Q Rb E E2 : ℝ} {B₁ : ℕ} (hL : 1 ≤ L) (hℓ : L ≤ ℓ) (hK : 0 < K)
    (hC₁ : 0 < C₁) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ht : 1 ≤ t) (hts : t ≤ s) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 6 * L) (hr0 : 0 ≤ r) (hr : r ≤ L * t)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2592 * L ^ 4)
    (hRb : Rb ≤ (3 * K + 5 + 1296 * (K + 2)) * L ^ 5 * (s * t ^ 2 * p + t ^ 3))
    (hE : E = (10 * r + Q * p * (K * r + 2)) / s)
    (hE2 : E2 = 720 * L ^ 3 * t / s ^ 2 + C₁ * L ^ B₁ * ℓ ^ B₁ * t ^ 2 / s ^ 3) :
    1 / 2 * (Λ ^ 2 * (K * p * r + 2 * p)) + E / 2 * (Λ * (K * p * t ^ 2)) + Rb * E2 ≤
      (18 * (K + 2) + 3 * K * (10 + 2592 * (K + 2)) +
          (3 * K + 5 + 1296 * (K + 2)) * (1440 + 2 * C₁)) *
        L ^ (B₁ + 8) * ℓ ^ (B₁ + 8) * (p * t + t ^ 2 * t / s) := by
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) (ht.trans hts)
  have hℓ1 : 1 ≤ ℓ := hL.trans hℓ
  set P := L ^ (B₁ + 8) * ℓ ^ (B₁ + 8) with hP
  set V := p * t + t ^ 2 * t / s with hV
  have hLk : ∀ k, k ≤ B₁ + 8 → L ^ k ≤ P := by
    intro k hk
    calc L ^ k ≤ L ^ (B₁ + 8) := pow_le_pow_right₀ hL hk
      _ = L ^ (B₁ + 8) * 1 := (mul_one _).symm
      _ ≤ P := by rw [hP]; exact mul_le_mul_of_nonneg_left (one_le_pow₀ hℓ1) (by positivity)
  have hP0 : 0 ≤ P := by positivity
  have hV1 : p * t ≤ V := by
    have : 0 ≤ t ^ 2 * t / s := by positivity
    linarith
  have hV2 : t ^ 3 / s ≤ V := by
    have : 0 ≤ p * t := by positivity
    rw [hV]; rw [show t ^ 2 * t = t ^ 3 by ring]; linarith
  have hLt : 1 ≤ L * t := by nlinarith
  -- term 1
  have hT1 : 1 / 2 * (Λ ^ 2 * (K * p * r + 2 * p)) ≤ 18 * (K + 2) * P * V := by
    have a1 : Λ ^ 2 ≤ 36 * L ^ 2 := by nlinarith
    have a2 : K * p * r + 2 * p ≤ p * ((K + 2) * (L * t)) := by
      nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ K * p),
        mul_le_mul_of_nonneg_left hLt (by positivity : (0:ℝ) ≤ 2 * p)]
    have a3 : 0 ≤ K * p * r + 2 * p := by positivity
    calc 1 / 2 * (Λ ^ 2 * (K * p * r + 2 * p))
        ≤ 1 / 2 * (36 * L ^ 2 * (p * ((K + 2) * (L * t)))) := by
          gcongr
      _ = 18 * (K + 2) * L ^ 3 * (p * t) := by ring
      _ ≤ 18 * (K + 2) * P * V := by
          gcongr
          · exact hLk 3 (by omega)
  -- term 2
  have hT2 : E / 2 * (Λ * (K * p * t ^ 2)) ≤ 3 * K * (10 + 2592 * (K + 2)) * P * V := by
    have a1 : E ≤ (10 + 2592 * (K + 2)) * L ^ 5 * t / s := by
      rw [hE]; exact numE hL hK hp0 hp1 ht hs hr0 hr hQ0 hQ
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    have a2 : Λ * (K * p * t ^ 2) ≤ 6 * L * (K * t ^ 2) := by
      have : K * p * t ^ 2 ≤ K * t ^ 2 := by
        have : 0 ≤ K * t ^ 2 := by positivity
        nlinarith
      exact mul_le_mul hΛ this (by positivity) (by positivity)
    calc E / 2 * (Λ * (K * p * t ^ 2))
        ≤ (10 + 2592 * (K + 2)) * L ^ 5 * t / s / 2 * (6 * L * (K * t ^ 2)) := by
          apply mul_le_mul (by linarith) a2 (by positivity) (by positivity)
      _ = 3 * K * (10 + 2592 * (K + 2)) * L ^ 6 * (t ^ 3 / s) := idT2 _ _ _ _ _ hs.ne'
      _ ≤ 3 * K * (10 + 2592 * (K + 2)) * P * V := by
          gcongr
          exact hLk 6 (by omega)
  -- term 3
  have hT3 : Rb * E2 ≤ (3 * K + 5 + 1296 * (K + 2)) * (1440 + 2 * C₁) * P * V := by
    have hE20 : 0 ≤ E2 := by rw [hE2]; positivity
    have hts' : t / s ≤ 1 := by rw [div_le_one hs]; exact hts
    have b1 : (s * t ^ 2 * p + t ^ 3) * (t / s ^ 2) ≤ 2 * (t ^ 3 / s) := by
      have e : (s * t ^ 2 * p + t ^ 3) * (t / s ^ 2) = p * (t ^ 3 / s) + (t ^ 3 / s) * (t / s) :=
        idb1 _ _ _ hs.ne'
      rw [e]
      have h0 : 0 ≤ t ^ 3 / s := by positivity
      have c1 : p * (t ^ 3 / s) ≤ t ^ 3 / s := mul_le_of_le_one_left h0 hp1
      have c2 : (t ^ 3 / s) * (t / s) ≤ t ^ 3 / s := mul_le_of_le_one_right h0 hts'
      linarith
    have b2 : (s * t ^ 2 * p + t ^ 3) * (t ^ 2 / s ^ 3) ≤ 2 * (t ^ 3 / s) := by
      have e : (s * t ^ 2 * p + t ^ 3) * (t ^ 2 / s ^ 3) =
          p * (t ^ 3 / s) * (t / s) + (t ^ 3 / s) * (t / s) ^ 2 := idb2 _ _ _ hs.ne'
      rw [e]
      have h0 : 0 ≤ t ^ 3 / s := by positivity
      have h1 : 0 ≤ t / s := by positivity
      have h2 : (t / s) ^ 2 ≤ 1 := pow_le_one₀ h1 hts'
      have c1 : p * (t ^ 3 / s) * (t / s) ≤ t ^ 3 / s := by
        rw [mul_comm p, mul_assoc]
        exact mul_le_of_le_one_right h0 (mul_le_one₀ hp1 h1 hts')
      have c2 : (t ^ 3 / s) * (t / s) ^ 2 ≤ t ^ 3 / s := mul_le_of_le_one_right h0 h2
      linarith
    have hU0 : 0 ≤ s * t ^ 2 * p + t ^ 3 := by positivity
    have b3 : (s * t ^ 2 * p + t ^ 3) * E2 ≤
        720 * L ^ 3 * (2 * (t ^ 3 / s)) + C₁ * L ^ B₁ * ℓ ^ B₁ * (2 * (t ^ 3 / s)) := by
      have e : (s * t ^ 2 * p + t ^ 3) * E2 =
          720 * L ^ 3 * ((s * t ^ 2 * p + t ^ 3) * (t / s ^ 2)) +
            C₁ * L ^ B₁ * ℓ ^ B₁ * ((s * t ^ 2 * p + t ^ 3) * (t ^ 2 / s ^ 3)) := by
        rw [hE2]; ring
      rw [e]
      have c1 : 0 ≤ 720 * L ^ 3 := by positivity
      have c2 : 0 ≤ C₁ * L ^ B₁ * ℓ ^ B₁ := by positivity
      gcongr
    have hA0 : 0 ≤ 3 * K + 5 + 1296 * (K + 2) := by positivity
    have hL8 : L ^ 5 * L ^ 3 ≤ P := by rw [← pow_add]; exact hLk 8 (by omega)
    have hLB : L ^ 5 * (L ^ B₁ * ℓ ^ B₁) ≤ P := by
      calc L ^ 5 * (L ^ B₁ * ℓ ^ B₁) = L ^ (B₁ + 5) * ℓ ^ B₁ := by ring
        _ ≤ L ^ (B₁ + 8) * ℓ ^ (B₁ + 8) :=
            mul_le_mul (pow_le_pow_right₀ hL (by omega)) (pow_le_pow_right₀ hℓ1 (by omega))
              (by positivity) (by positivity)
        _ = P := hP.symm
    have hW0 : 0 ≤ t ^ 3 / s := by positivity
    calc Rb * E2 ≤ (3 * K + 5 + 1296 * (K + 2)) * L ^ 5 * (s * t ^ 2 * p + t ^ 3) * E2 :=
          mul_le_mul_of_nonneg_right hRb hE20
      _ = (3 * K + 5 + 1296 * (K + 2)) * L ^ 5 * ((s * t ^ 2 * p + t ^ 3) * E2) := by ring
      _ ≤ (3 * K + 5 + 1296 * (K + 2)) * L ^ 5 *
            (720 * L ^ 3 * (2 * (t ^ 3 / s)) + C₁ * L ^ B₁ * ℓ ^ B₁ * (2 * (t ^ 3 / s))) := by
          gcongr
      _ = (3 * K + 5 + 1296 * (K + 2)) * (1440 * ((L ^ 5 * L ^ 3) * (t ^ 3 / s)) +
            2 * C₁ * ((L ^ 5 * (L ^ B₁ * ℓ ^ B₁)) * (t ^ 3 / s))) := by ring
      _ ≤ (3 * K + 5 + 1296 * (K + 2)) * (1440 * (P * V) + 2 * C₁ * (P * V)) := by
          gcongr
      _ = (3 * K + 5 + 1296 * (K + 2)) * (1440 + 2 * C₁) * P * V := by ring
  have : (18 * (K + 2) + 3 * K * (10 + 2592 * (K + 2)) +
          (3 * K + 5 + 1296 * (K + 2)) * (1440 + 2 * C₁)) * L ^ (B₁ + 8) * ℓ ^ (B₁ + 8) * V =
      18 * (K + 2) * P * V + 3 * K * (10 + 2592 * (K + 2)) * P * V +
        (3 * K + 5 + 1296 * (K + 2)) * (1440 + 2 * C₁) * P * V := by rw [hP]; ring
  rw [this]
  linarith


lemma numB' {L K p t s Λ r Q N E : ℝ} (hL : 1 ≤ L) (hK : 0 < K) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ht : 1 ≤ t) (hs : 0 < s) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 6 * L) (hr0 : 0 ≤ r) (hr : r ≤ L * t)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2592 * L ^ 4) (hN : N = t ^ 2)
    (hE : E = (10 * r + Q * p * (K * r + 2)) / s) :
    s / 2 * (Λ * (K * p * N)) + N * (s / 2 * E) ≤
      (3 * K + 5 + 1296 * (K + 2)) * L ^ 5 * (s * t ^ 2 * p + t ^ 3) := by
  subst hN hE
  exact numB hL hK hp0 hp1 ht hs hΛ0 hΛ hr0 hr hQ0 hQ

lemma idE (s r d Λ z K p : ℝ) (hs : 0 < s) (hd : d = s ^ 2) :
    s * (10 * r / d) + Λ * (z + Λ) * (Λ ^ 2 * (K * p * r + 2 * p)) / s =
      (10 * r + Λ * (z + Λ) * Λ ^ 2 * p * (K * r + 2)) / s := by
  subst hd
  field_simp

lemma idR0 (n d p : ℝ) (hn : 0 < n) (hd : 0 < d) :
    Real.sqrt d * n * (p + Real.sqrt (n / d)) =
      Real.sqrt d * Real.sqrt n ^ 2 * p + Real.sqrt n ^ 3 := by
  rw [Real.sqrt_div hn.le, Real.sq_sqrt hn.le]
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have : Real.sqrt n ^ 3 = n * Real.sqrt n := by
    rw [pow_succ, Real.sq_sqrt hn.le]
  rw [this]
  field_simp

theorem main : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ,
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (d : ℕ), RbtRange C B n p d →
    ∀ (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ),
    RbtHyp K C₁ B₁ p d H v W m e f →
    (∀ i j, 0 ≤ rbtKap p d H v W i j) ∧
    (∀ i, ∑ j, |rbtM p d H v W i j| ≤ C * Real.log n ^ B * rbtR0 n p d) ∧
    (∀ i, |∑ j, rbtM p d H v W i j * m j| ≤
      C * Real.log n ^ B * Real.log d ^ B * rbtA0 n p d) := by
  intro K hK C₁ hC₁ B₁
  refine ⟨18 * (K + 2) + 3 * K * (10 + 2592 * (K + 2)) +
          (3 * K + 5 + 1296 * (K + 2)) * (1440 + 2 * C₁), B₁ + 8, 3, by positivity, ?_⟩
  intro n hn p d hR H v W m e f hH
  obtain ⟨hpl, hp13, -, hd12, -⟩ := hR
  obtain ⟨hEw, hvn, hproj, hzero, hm, -, -⟩ := hH
  obtain ⟨hE1, -, -, hE4, -⟩ := hEw
  obtain ⟨hp0, hL, hz0, hz, hΛ6⟩ := consts hn (B₁ + 8) hpl hp13
  have hp1 : p < 1 := by linarith
  have hp1' : p ≤ 1 := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnd : (n : ℝ) ≤ d := by
    have : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (12 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
    rw [Real.rpow_one] at this; linarith
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le hn0 hnd
  have hℓ : Real.log n ≤ Real.log d := Real.log_le_log hn0 hnd
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hs2 : (d : ℝ) = Real.sqrt d ^ 2 := (Real.sq_sqrt hd0.le).symm
  have ht1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
  have hts : Real.sqrt n ≤ Real.sqrt d := Real.sqrt_le_sqrt hnd
  obtain ⟨r, hrdef⟩ : ∃ r, r = Real.sqrt (n * Real.log n) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrdef]; exact Real.sqrt_nonneg _
  have hr : r ≤ Real.log n * Real.sqrt n := by
    rw [hrdef, show (n : ℝ) * Real.log n = Real.log n * n by ring,
      Real.sqrt_mul (by linarith)]
    gcongr
    calc Real.sqrt (Real.log n) ≤ Real.sqrt (Real.log n ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.log n := Real.sqrt_sq (by linarith)
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = aCoef p / (p * (1 - p)) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛdef]; exact div_nonneg (aCoef_nonneg p) (mul_nonneg hp0.le (by linarith))
  have hΛ : Λ ≤ 6 * Real.log n := by rw [hΛdef]; exact hΛ6
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = Λ * (zp p + Λ) * Λ ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQdef]; positivity
  have hQ : Q ≤ 2592 * Real.log n ^ 4 := by
    rw [hQdef]
    calc Λ * (zp p + Λ) * Λ ^ 2 ≤ (6 * Real.log n) * (6 * Real.log n + 6 * Real.log n) *
          (6 * Real.log n) ^ 2 := by gcongr
      _ = 2592 * Real.log n ^ 4 := by ring
  -- InEw (iv) at the tail `{r > v}`
  have hX : ∀ i j : Fin n, i ≠ j →
      |∑ r ∈ tailSet n (v.val + 1), centredAdj p H i r * centredAdj p H j r| ≤ K * p * r := by
    intro i j hij
    have h := hE4 (v.val + 1) hvn i j hij
    have hsq : Real.sqrt (p ^ 2 * n * Real.log n) = p * r := by
      rw [show p ^ 2 * (n : ℝ) * Real.log n = p ^ 2 * (n * Real.log n) by ring,
        Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp0.le, hrdef]
    rw [hsq] at h; linarith
  -- the entrywise error
  obtain ⟨E, hEdef⟩ : ∃ E, E = (10 * r + Q * p * (K * r + 2)) / Real.sqrt d := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hδ : ∀ i j : Fin n, v < i → i < j →
      |lamS p d H v.val W i j + qS p d H v i j - lam p H i j| ≤ E := by
    intro i j hvi hij
    have h1 := lamS_close hp0 hp13 d H v.val W (ne_of_lt hij)
    have hip := hproj.2 i j (by have := Fin.lt_def.mp hvi; omega) hij
    rw [← hrdef] at hip
    have h1' : |lamS p d H v.val W i j - lam p H i j| ≤ Real.sqrt d * (10 * r / d) :=
      h1.trans (mul_le_mul_of_nonneg_left hip hs0.le)
    have h2 := q_bound hp0 hp1 d H v hΛdef hX hz0 (ne_of_lt hij)
    have e := idE (Real.sqrt d) r d Λ (zp p) K p hs0 hs2
    calc |lamS p d H v.val W i j + qS p d H v i j - lam p H i j|
        ≤ |lamS p d H v.val W i j - lam p H i j| + |qS p d H v i j| := by
          rw [show lamS p d H v.val W i j + qS p d H v i j - lam p H i j =
            (lamS p d H v.val W i j - lam p H i j) + qS p d H v i j by ring]
          exact abs_add_le _ _
      _ ≤ Real.sqrt d * (10 * r / d) +
          Λ * (zp p + Λ) * (Λ ^ 2 * (K * p * r + 2 * p)) / Real.sqrt d := add_le_add h1' h2
      _ = E := by rw [e, hEdef, hQdef]
  have hdec := M_dec p d H v W hE0 hδ
  have hrowlam : ∀ i, ∑ j, |lam p H i j| ≤ Λ * (K * p * n) := by
    intro i
    calc ∑ j, |lam p H i j| ≤ ∑ j, Λ * |centredAdj p H i j| :=
          Finset.sum_le_sum fun j _ => lam_abs_le hp0 hp1 H hΛdef i j
      _ = Λ * ∑ j, |centredAdj p H i j| := by rw [Finset.mul_sum]
      _ ≤ Λ * (K * p * n) := by gcongr; exact hE1 i
  have hMt : ∀ i j : Fin n,
      |Real.sqrt d / 2 * (if v < i ∧ v < j then lam p H i j else 0)| ≤
        Real.sqrt d / 2 * |lam p H i j| := by
    intro i j
    rw [abs_mul, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split_ifs
    · exact le_refl _
    · simp
  have hrowM : ∀ i, ∑ j, |rbtM p d H v W i j| ≤
      Real.sqrt d / 2 * (Λ * (K * p * n)) + n * (Real.sqrt d / 2 * E) := by
    intro i
    calc ∑ j, |rbtM p d H v W i j|
        ≤ ∑ j, (Real.sqrt d / 2 * |lam p H i j| + Real.sqrt d / 2 * E) := by
          apply Finset.sum_le_sum; intro j _
          have h1 := hdec i j
          have h2 := hMt i j
          have h3 := abs_sub_abs_le_abs_sub (rbtM p d H v W i j)
            (Real.sqrt d / 2 * (if v < i ∧ v < j then lam p H i j else 0))
          linarith
      _ = Real.sqrt d / 2 * ∑ j, |lam p H i j| + n * (Real.sqrt d / 2 * E) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact hrowlam i
  have hRb : ∀ i, ∑ j, |rbtM p d H v W i j| ≤
      (3 * K + 5 + 1296 * (K + 2)) * Real.log n ^ 5 *
        (Real.sqrt d * Real.sqrt n ^ 2 * p + Real.sqrt n ^ 3) := by
    intro i
    exact (hrowM i).trans (numB' hL hK hp0 hp1' ht1 hs0 hΛ0 hΛ hr0 hr hQ0 hQ
      (Real.sq_sqrt hn0.le).symm hEdef)
  have hA0 : 0 ≤ 3 * K + 5 + 1296 * (K + 2) := by positivity
  have hCc : 3 * K + 5 + 1296 * (K + 2) ≤ 18 * (K + 2) + 3 * K * (10 + 2592 * (K + 2)) +
          (3 * K + 5 + 1296 * (K + 2)) * (1440 + 2 * C₁) := by
    have : 0 ≤ 18 * (K + 2) + 3 * K * (10 + 2592 * (K + 2)) := by positivity
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- κ ≥ 0
    intro i j
    unfold rbtKap
    split_ifs
    · exact div_nonneg (mul_nonneg (rbt_flam 0 _).1 (Nat.cast_nonneg d)) (by norm_num)
    · exact le_refl _
  · -- row sums
    intro i
    have hR0 : rbtR0 n p d = Real.sqrt d * Real.sqrt n ^ 2 * p + Real.sqrt n ^ 3 := by
      unfold rbtR0; exact idR0 n d p hn0 hd0
    rw [hR0]
    refine (hRb i).trans ?_
    have hU : 0 ≤ Real.sqrt d * Real.sqrt n ^ 2 * p + Real.sqrt n ^ 3 := by positivity
    have hL5 : Real.log n ^ 5 ≤ Real.log n ^ (B₁ + 8) := pow_le_pow_right₀ hL (by omega)
    gcongr
  · -- the vector `M m`
    intro i
    have hsne : Real.sqrt d ≠ 0 := hs0.ne'
    obtain ⟨E2, hE2def⟩ : ∃ E2, E2 = 720 * Real.log n ^ 3 * Real.sqrt n / d +
        C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d) := ⟨_, rfl⟩
    have hE20 : 0 ≤ E2 := by rw [hE2def]; positivity
    let μ : Fin n → ℝ := fun j => if v < j then lam p H v j / Real.sqrt d else 0
    let Mt : Fin n → ℝ := fun j => Real.sqrt d / 2 * (if v < i ∧ v < j then lam p H i j else 0)
    have hε : ∀ j, |m j - μ j| ≤ E2 := by
      intro j
      by_cases hvj : v < j
      · simp only [μ, if_pos hvj]
        have h1 := hm j hvj
        rw [ip_symm v.val W v j] at h1
        have hip := hproj.2 v j (by omega) hvj
        rw [← hrdef] at hip
        have a1 : |lam p H v j| ≤ 6 * Real.log n := (lam_abs_le' hp0 hp1 H hΛdef v j).trans hΛ
        have a2 : |zp p - lam p H v j| ≤ 12 * Real.log n := by
          calc |zp p - lam p H v j| ≤ |zp p| + |lam p H v j| := abs_sub _ _
            _ ≤ 12 * Real.log n := by rw [abs_of_nonneg hz0]; linarith
        have a3 : |ipUpTo v.val W v j| ≤ 10 * (Real.log n * Real.sqrt n) / d :=
          hip.trans (by gcongr)
        have hX' : |lam p H v j * (zp p - lam p H v j) * ipUpTo v.val W v j| ≤
            720 * Real.log n ^ 3 * Real.sqrt n / d := by
          rw [abs_mul, abs_mul]
          calc |lam p H v j| * |zp p - lam p H v j| * |ipUpTo v.val W v j|
              ≤ (6 * Real.log n) * (12 * Real.log n) * (10 * (Real.log n * Real.sqrt n) / d) := by
                gcongr
            _ = 720 * Real.log n ^ 3 * Real.sqrt n / d := by ring
        have h3 := abs_add_le (m j - (lam p H v j / Real.sqrt d +
          lam p H v j * (zp p - lam p H v j) * ipUpTo v.val W v j))
          (lam p H v j * (zp p - lam p H v j) * ipUpTo v.val W v j)
        rw [show m j - (lam p H v j / Real.sqrt d +
          lam p H v j * (zp p - lam p H v j) * ipUpTo v.val W v j) +
          lam p H v j * (zp p - lam p H v j) * ipUpTo v.val W v j =
          m j - lam p H v j / Real.sqrt d by ring] at h3
        rw [hE2def]; linarith
      · simp only [μ, if_neg hvj, sub_zero, (hzero j hvj).1, abs_zero]; exact hE20
    have hsplit : ∑ j, rbtM p d H v W i j * m j = ∑ j, Mt j * μ j +
        ∑ j, (rbtM p d H v W i j - Mt j) * μ j + ∑ j, rbtM p d H v W i j * (m j - μ j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have B1 : |∑ j, Mt j * μ j| ≤ 1 / 2 * (Λ ^ 2 * (K * p * r + 2 * p)) := by
      by_cases hvi : v < i
      · have : ∑ j, Mt j * μ j =
            1 / 2 * ∑ r ∈ tailSet n (v.val + 1), lam p H i r * lam p H v r := by
          rw [← sum_tail, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
          by_cases hvj : v < j
          · simp only [Mt, μ, if_pos hvj, if_pos (And.intro hvi hvj)]; field_simp
          · simp only [Mt, μ, if_neg hvj, mul_zero]
        rw [this, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
        gcongr
        exact pair_bound hp0 hp1 H hΛdef _ (ne_of_gt hvi) (hX i v (ne_of_gt hvi))
      · have : ∑ j, Mt j * μ j = 0 :=
          Finset.sum_eq_zero (fun j _ => by simp [Mt, hvi])
        rw [this, abs_zero]; positivity
    have B2 : |∑ j, (rbtM p d H v W i j - Mt j) * μ j| ≤
        E / 2 * (Λ * (K * p * Real.sqrt n ^ 2)) := by
      calc |∑ j, (rbtM p d H v W i j - Mt j) * μ j|
          ≤ ∑ j, |(rbtM p d H v W i j - Mt j) * μ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, E / 2 * |lam p H v j| := by
            apply Finset.sum_le_sum; intro j _
            rw [abs_mul]
            have h1 := hdec i j
            have h2 : |μ j| ≤ |lam p H v j| / Real.sqrt d := by
              simp only [μ]
              split_ifs
              · rw [abs_div, abs_of_pos hs0]
              · rw [abs_zero]; positivity
            calc |rbtM p d H v W i j - Mt j| * |μ j|
                ≤ (Real.sqrt d / 2 * E) * (|lam p H v j| / Real.sqrt d) :=
                  mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = E / 2 * |lam p H v j| := by field_simp
        _ = E / 2 * ∑ j, |lam p H v j| := by rw [Finset.mul_sum]
        _ ≤ E / 2 * (Λ * (K * p * n)) := by gcongr; exact hrowlam v
        _ = E / 2 * (Λ * (K * p * Real.sqrt n ^ 2)) := by rw [Real.sq_sqrt hn0.le]
    have B3 : |∑ j, rbtM p d H v W i j * (m j - μ j)| ≤
        (Real.sqrt d / 2 * (Λ * (K * p * n)) + n * (Real.sqrt d / 2 * E)) * E2 := by
      calc |∑ j, rbtM p d H v W i j * (m j - μ j)|
          ≤ ∑ j, |rbtM p d H v W i j * (m j - μ j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |rbtM p d H v W i j| * E2 := by
            apply Finset.sum_le_sum; intro j _
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hε j) (abs_nonneg _)
        _ = (∑ j, |rbtM p d H v W i j|) * E2 := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hrowM i) hE20
    have hRb' := numB' hL hK hp0 hp1' ht1 hs0 hΛ0 hΛ hr0 hr hQ0 hQ
      (Real.sq_sqrt hn0.le).symm hEdef
    have hE2' : E2 = 720 * Real.log n ^ 3 * Real.sqrt n / Real.sqrt d ^ 2 +
        C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n ^ 2 / Real.sqrt d ^ 3 := by
      rw [hE2def, show Real.sqrt d ^ 3 = Real.sqrt d ^ 2 * Real.sqrt d by ring,
        Real.sq_sqrt hn0.le, Real.sq_sqrt hd0.le]
    have hfin := numC hL hℓ hK hC₁ hp0 hp1' ht1 hts hΛ0 hΛ hr0 hr hQ0 hQ hRb' hEdef hE2'
    have hA : rbtA0 n p d = p * Real.sqrt n + Real.sqrt n ^ 2 * Real.sqrt n / Real.sqrt d := by
      unfold rbtA0; rw [Real.sq_sqrt hn0.le]
    rw [hA, hsplit]
    calc |∑ j, Mt j * μ j + ∑ j, (rbtM p d H v W i j - Mt j) * μ j +
          ∑ j, rbtM p d H v W i j * (m j - μ j)|
        ≤ |∑ j, Mt j * μ j| + |∑ j, (rbtM p d H v W i j - Mt j) * μ j| +
          |∑ j, rbtM p d H v W i j * (m j - μ j)| := abs_add_three _ _ _
      _ ≤ _ := by linarith

end RBTf0

open RGGThreshold in
theorem solution : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ,
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (d : ℕ), RbtRange C B n p d →
    ∀ (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ),
    RbtHyp K C₁ B₁ p d H v W m e f →
    (∀ i j, 0 ≤ rbtKap p d H v W i j) ∧
    (∀ i, ∑ j, |rbtM p d H v W i j| ≤ C * Real.log n ^ B * rbtR0 n p d) ∧
    (∀ i, |∑ j, rbtM p d H v W i j * m j| ≤
      C * Real.log n ^ B * Real.log d ^ B * rbtA0 n p d) := RBTf0.main
