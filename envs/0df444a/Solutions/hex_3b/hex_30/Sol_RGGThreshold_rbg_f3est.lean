-- Prove2me | solution 1 for RGGThreshold.rbg_f3est
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:54:11.501443+00:00
-- url     : https://prove2.me/submissions/7f9ca53c-8d58-4e57-9378-ad1bb23145fd

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf
import Theorems.hex_3a.hex_b7.Thm_RGGThreshold_rbf52_zp
import Theorems.hex_6c.hex_e7.Thm_RGGThreshold_rbt_flam
import Theorems.hex_23.hex_b3.Thm_RGGThreshold_rbg_ab

open MeasureTheory Filter Topology
namespace RBG
open RGGThreshold

lemma lam_symm {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i j : Fin n) :
    lam p H i j = lam p H j i := by
  unfold lam
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases ha : H.Adj i j
    · have hb : H.Adj j i := ha.symm
      rw [if_pos ha, if_pos hb]
    · have hb : ¬ H.Adj j i := fun h' => ha h'.symm
      rw [if_neg ha, if_neg hb]
lemma lam_self {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i : Fin n) : lam p H i i = 0 := by
  simp [lam]
lemma ip_symm {n : ℕ} (s : ℕ) (W : Fin n → Fin n → ℝ) (i j : Fin n) :
    ipUpTo s W i j = ipUpTo s W j i := by
  unfold ipUpTo
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring
lemma cA_abs_le {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : SimpleGraph (Fin n))
    (i j : Fin n) : |centredAdj p H i j| ≤ 1 := by
  unfold centredAdj
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith
lemma cA_self {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i : Fin n) :
    centredAdj p H i i = -p := by
  simp [centredAdj]
noncomputable def kap (p : ℝ) : ℝ := aCoef p / (p * (1 - p))
lemma aCoef_pos (p : ℝ) : 0 < aCoef p := by
  unfold aCoef gaussPDF
  exact ProbabilityTheory.gaussianPDFReal_pos _ _ _ one_ne_zero
lemma lam_kap {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H : SimpleGraph (Fin n))
    (i j : Fin n) :
    lam p H i j = kap p * centredAdj p H i j + (if i = j then kap p * p else 0) := by
  have h1 : (1 - p) ≠ 0 := by
    intro h; linarith
  have h0 : p ≠ 0 := hp0.ne'
  by_cases h : i = j
  · subst h
    rw [lam_self, cA_self, if_pos rfl]; ring
  · unfold lam kap centredAdj
    rw [if_neg h, if_neg h]
    split_ifs <;> field_simp <;> ring
lemma kap_nonneg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ kap p := by
  unfold kap
  have : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  exact div_nonneg (aCoef_pos p).le this.le
lemma abs_lam_le_kap {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H : SimpleGraph (Fin n))
    (i j : Fin n) : |lam p H i j| ≤ kap p * |centredAdj p H i j| := by
  by_cases h : i = j
  · subst h; rw [lam_self, abs_zero]
    exact mul_nonneg (kap_nonneg p hp0 hp1) (abs_nonneg _)
  · rw [lam_kap p hp0 hp1 H i j, if_neg h, add_zero, abs_mul,
      abs_of_nonneg (kap_nonneg p hp0 hp1)]
lemma zfacts (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) :
    1 / 4 ≤ zp p ∧ 0 < aCoef p ∧ aCoef p ≤ (zp p + 1) * p := by
  obtain ⟨h1, -, h3, -, -⟩ := rbf52_zp p hp0 hp1
  exact ⟨h1, aCoef_pos p, h3⟩
lemma kap_le (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) : kap p ≤ 3 / 2 * (zp p + 1) := by
  obtain ⟨hz, ha, hap⟩ := zfacts p hp0 hp1
  unfold kap
  have hq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  rw [div_le_iff₀ hq]
  have : (zp p + 1) * p ≤ 3 / 2 * (zp p + 1) * (p * (1 - p)) := by
    have hz1 : 0 ≤ zp p + 1 := by linarith
    have : p ≤ 3 / 2 * (p * (1 - p)) := by nlinarith
    calc (zp p + 1) * p ≤ (zp p + 1) * (3 / 2 * (p * (1 - p))) :=
          mul_le_mul_of_nonneg_left this hz1
      _ = _ := by ring
  linarith
lemma abs_lam_le {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (H : SimpleGraph (Fin n))
    (i j : Fin n) : |lam p H i j| ≤ zp p + 1 := by
  obtain ⟨hz, ha, hap⟩ := zfacts p hp0 hp1
  unfold lam
  split_ifs
  · rw [abs_zero]; linarith
  · rw [abs_of_nonneg (div_nonneg ha.le hp0.le), div_le_iff₀ hp0]; linarith
  · have h1 : 0 < 1 - p := by linarith
    rw [abs_neg, abs_of_nonneg (div_nonneg ha.le h1.le), div_le_iff₀ h1]
    nlinarith
section InEwSums
variable {K : ℝ} {n : ℕ} {p : ℝ} {H : SimpleGraph (Fin n)}
lemma sum_abs_lam (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p < 1) (hE : InEw K n p H) (s : Fin n) :
    ∑ i, |lam p H s i| ≤ kap p * (K * p * n) := by
  calc ∑ i, |lam p H s i| ≤ ∑ i, kap p * |centredAdj p H s i| :=
        Finset.sum_le_sum fun i _ => abs_lam_le_kap p hp0 hp1 H s i
    _ = kap p * ∑ i, |centredAdj p H s i| := by rw [Finset.mul_sum]
    _ ≤ kap p * (K * p * n) := mul_le_mul_of_nonneg_left (hE.1 s) (kap_nonneg p hp0 hp1)
lemma sum_abs_lam2 (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p < 1) (hE : InEw K n p H)
    (s₁ s₂ : Fin n) (h : s₁ ≠ s₂) :
    ∑ i, |lam p H s₁ i| * |lam p H s₂ i| ≤ kap p ^ 2 * (K * p ^ 2 * n) := by
  have hk := kap_nonneg p hp0 hp1
  calc ∑ i, |lam p H s₁ i| * |lam p H s₂ i|
      ≤ ∑ i, kap p ^ 2 * (|centredAdj p H s₁ i| * |centredAdj p H s₂ i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have a1 := abs_lam_le_kap p hp0 hp1 H s₁ i
        have a2 := abs_lam_le_kap p hp0 hp1 H s₂ i
        calc |lam p H s₁ i| * |lam p H s₂ i|
            ≤ (kap p * |centredAdj p H s₁ i|) * (kap p * |centredAdj p H s₂ i|) :=
              mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ = kap p ^ 2 * ∑ i, |centredAdj p H s₁ i| * |centredAdj p H s₂ i| := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hE.2.1 s₁ s₂ h) (by positivity)
lemma tail_lam (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p < 1) (hE : InEw K n p H) (s : ℕ)
    (s₁ : Fin n) :
    |∑ i ∈ tailSet n s, lam p H s₁ i| ≤
      kap p * (K * Real.sqrt (p * n * Real.log n) + p) := by
  have hk := kap_nonneg p hp0 hp1
  by_cases hs : s < n
  · have hsplit : ∑ i ∈ tailSet n s, lam p H s₁ i =
        kap p * ∑ i ∈ tailSet n s, centredAdj p H s₁ i +
          ∑ i ∈ tailSet n s, (if i = s₁ then kap p * p else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lam_kap p hp0 hp1 H s₁ i]
      by_cases h : s₁ = i
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h)]
    have h2 : |∑ i ∈ tailSet n s, (if i = s₁ then kap p * p else 0)| ≤ kap p * p := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
      · rw [abs_zero]; positivity
    rw [hsplit]
    calc _ ≤ |kap p * ∑ i ∈ tailSet n s, centredAdj p H s₁ i| +
          |∑ i ∈ tailSet n s, (if i = s₁ then kap p * p else 0)| := abs_add_le _ _
      _ ≤ kap p * (K * Real.sqrt (p * n * Real.log n)) + kap p * p := by
          rw [abs_mul, abs_of_nonneg hk]
          exact add_le_add (mul_le_mul_of_nonneg_left (hE.2.2.1 s hs s₁) hk) h2
      _ = _ := by ring
  · have : tailSet n s = ∅ := by
      ext i; simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      omega
    rw [this, Finset.sum_empty, abs_zero]
    positivity
lemma tail_lam2 (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p < 1) (hE : InEw K n p H) (s : ℕ)
    (s₁ s₂ : Fin n) (h12 : s₁ ≠ s₂) :
    |∑ i ∈ tailSet n s, lam p H s₁ i * lam p H s₂ i| ≤
      kap p ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) := by
  have hk := kap_nonneg p hp0 hp1
  by_cases hs : s < n
  · set D : Fin n → ℝ := fun i =>
      lam p H s₁ i * lam p H s₂ i - kap p ^ 2 * (centredAdj p H s₁ i * centredAdj p H s₂ i)
      with hD
    have hsplit : ∑ i ∈ tailSet n s, lam p H s₁ i * lam p H s₂ i =
        kap p ^ 2 * ∑ i ∈ tailSet n s, centredAdj p H s₁ i * centredAdj p H s₂ i +
          ∑ i ∈ tailSet n s, D i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hD]; ring
    have hDi : ∀ i, |D i| ≤ kap p ^ 2 * p * ((if i = s₁ then 1 else 0) + (if i = s₂ then 1 else 0)) := by
      intro i
      have c1 := cA_abs_le p hp0.le hp1.le H s₁ i
      have c2 := cA_abs_le p hp0.le hp1.le H s₂ i
      have hkp : 0 ≤ kap p ^ 2 * p := by positivity
      by_cases h1 : i = s₁
      · subst h1
        have : D i = kap p ^ 2 * p * centredAdj p H s₂ i := by
          simp only [hD]; rw [lam_self, cA_self]; ring
        rw [this, if_pos rfl, if_neg (Ne.symm (Ne.symm h12)), abs_mul, abs_of_nonneg hkp]
        nlinarith
      · by_cases h2 : i = s₂
        · subst h2
          have : D i = kap p ^ 2 * p * centredAdj p H s₁ i := by
            simp only [hD]; rw [lam_self, cA_self]; ring
          rw [this, if_neg h1, if_pos rfl, abs_mul, abs_of_nonneg hkp]
          nlinarith
        · have : D i = 0 := by
            simp only [hD]
            rw [lam_kap p hp0 hp1 H s₁ i, lam_kap p hp0 hp1 H s₂ i, if_neg (Ne.symm h1),
              if_neg (Ne.symm h2)]
            ring
          rw [this, if_neg h1, if_neg h2, abs_zero]; simp
    have hDsum : |∑ i ∈ tailSet n s, D i| ≤ 2 * (kap p ^ 2 * p) := by
      calc |∑ i ∈ tailSet n s, D i| ≤ ∑ i ∈ tailSet n s, |D i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |D i| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => abs_nonneg _)
        _ ≤ ∑ i, kap p ^ 2 * p * ((if i = s₁ then 1 else 0) + (if i = s₂ then 1 else 0)) :=
            Finset.sum_le_sum fun i _ => hDi i
        _ = 2 * (kap p ^ 2 * p) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
            simp; ring
    rw [hsplit]
    calc _ ≤ |kap p ^ 2 * ∑ i ∈ tailSet n s, centredAdj p H s₁ i * centredAdj p H s₂ i| +
          |∑ i ∈ tailSet n s, D i| := abs_add_le _ _
      _ ≤ kap p ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n)) + 2 * (kap p ^ 2 * p) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hE.2.2.2.1 s hs s₁ s₂ h12)
            (by positivity)) hDsum
      _ = _ := by ring
  · have : tailSet n s = ∅ := by
      ext i; simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      omega
    rw [this, Finset.sum_empty, abs_zero]
    positivity
lemma tri_lam (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p < 1) (hE : InEw K n p H) (s : Fin n) :
    ∑ i, ∑ j, (if s < i ∧ i < j then |lam p H s i * lam p H s j * lam p H i j| else 0) ≤
      kap p ^ 3 * (K * p ^ 3 * n ^ 2) := by
  have hk := kap_nonneg p hp0 hp1
  calc _ ≤ ∑ i, ∑ j, kap p ^ 3 * (if s < i ∧ i < j then
          |centredAdj p H s i * centredAdj p H s j * centredAdj p H i j| else 0) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have a1 := abs_lam_le_kap p hp0 hp1 H s i
          have a2 := abs_lam_le_kap p hp0 hp1 H s j
          have a3 := abs_lam_le_kap p hp0 hp1 H i j
          calc |lam p H s i| * |lam p H s j| * |lam p H i j|
              ≤ (kap p * |centredAdj p H s i|) * (kap p * |centredAdj p H s j|) *
                  (kap p * |centredAdj p H i j|) := by
                apply mul_le_mul (mul_le_mul a1 a2 (abs_nonneg _) (by positivity)) a3
                  (abs_nonneg _) (by positivity)
            _ = _ := by ring
        · simp
    _ = kap p ^ 3 * ∑ i, ∑ j, (if s < i ∧ i < j then
          |centredAdj p H s i * centredAdj p H s j * centredAdj p H i j| else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hE.2.2.2.2 s) (by positivity)
end InEwSums
lemma log_le_sqrt_mul (x : ℝ) (hx : 0 < x) (k : ℕ) (hk : 0 < k) :
    Real.log x ≤ k * x ^ (1 / (k : ℝ)) := by
  have hy : 0 < x ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ (1 / (k : ℝ))) ≤ x ^ (1 / (k : ℝ)) - 1 := Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hx] at h1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : Real.log x = k * (1 / (k : ℝ) * Real.log x) := by field_simp
  rw [this]
  nlinarith
lemma logd_le (k : ℕ) (n d : ℝ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Real.log d ^ k ≤ (8 * Real.log n) ^ k + (4 * k) ^ k * Real.sqrt d / n ^ 2 := by
  have hLd : 0 ≤ Real.log d := Real.log_nonneg hd
  have hLn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by linarith
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp; positivity
  by_cases hcase : d ≤ n ^ 8
  · have : Real.log d ≤ 8 * Real.log n := by
      have := Real.log_le_log hd0 hcase
      rw [Real.log_pow] at this; push_cast at this; linarith
    have h1 : Real.log d ^ k ≤ (8 * Real.log n) ^ k := pow_le_pow_left₀ hLd this k
    have : 0 ≤ (4 * (k : ℝ)) ^ k * Real.sqrt d / n ^ 2 := by positivity
    linarith
  · push Not at hcase
    have h4k : 0 < 4 * k := by omega
    have hl := log_le_sqrt_mul d hd0 (4 * k) h4k
    push_cast at hl
    have hpow : Real.log d ^ k ≤ ((4 * k : ℝ) * d ^ (1 / (4 * k : ℝ))) ^ k :=
      pow_le_pow_left₀ hLd hl k
    have hq : ((4 * k : ℝ) * d ^ (1 / (4 * k : ℝ))) ^ k = (4 * k : ℝ) ^ k * d ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (d ^ (1 / (4 * k : ℝ))), ← Real.rpow_mul hd0.le]
      congr 2
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
    have hd14 : 0 < d ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hd0 _
    have hn2 : n ^ 2 ≤ d ^ (1 / 4 : ℝ) := by
      have h8 : (n ^ 2) ^ (4 : ℝ) ≤ d := by
        have : (n ^ 2) ^ (4 : ℝ) = n ^ 8 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
        rw [this]; exact hcase.le
      have := Real.rpow_le_rpow (by positivity) h8 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
        Real.rpow_one] at this
    have hsq : d ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) = Real.sqrt d := by
      rw [← Real.rpow_add hd0, Real.sqrt_eq_rpow]; norm_num
    have hkey : d ^ (1 / 4 : ℝ) ≤ Real.sqrt d / n ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← hsq]
      exact mul_le_mul_of_nonneg_left hn2 hd14.le
    have : Real.log d ^ k ≤ (4 * k : ℝ) ^ k * (Real.sqrt d / n ^ 2) := by
      rw [hq] at hpow
      exact le_trans hpow (mul_le_mul_of_nonneg_left hkey (by positivity))
    have h8 : 0 ≤ (8 * Real.log n) ^ k := by positivity
    rw [mul_div_assoc]
    linarith
lemma cube_mono (a Q : ℝ) (ha : 0 ≤ a) (h : a ≤ 2 * Q + 1) : a ^ 3 ≤ (2 * Q + 1) ^ 3 :=
  pow_le_pow_left₀ ha h 3
lemma lamS_expand {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (d : ℕ)
    (H : SimpleGraph (Fin n)) (v : ℕ) (W : Fin n → Fin n → ℝ) (i j : Fin n) (hij : i ≠ j)
    (Q : ℝ) (hzQ : zp p + 1 ≤ Q) (hx : |Real.sqrt d * ipUpTo v W i j| ≤ 1) :
    |lamS p d H v W i j - lam p H i j -
        lam p H i j * (zp p - lam p H i j) * (Real.sqrt d * ipUpTo v W i j)| ≤
      10 * (2 * Q + 1) ^ 3 * (Real.sqrt d * ipUpTo v W i j) ^ 2 ∧
    |millsLam (alphaS p d H v W i j) * (millsLam (alphaS p d H v W i j) + alphaS p d H v W i j) -
        lam p H i j * (lam p H i j - zp p)| ≤
      10 * (2 * Q + 1) ^ 3 * |Real.sqrt d * ipUpTo v W i j| := by
  obtain ⟨hz4, -, -, hlm, hlp⟩ := rbf52_zp p hp0 hp1
  set z := zp p with hz
  set x := Real.sqrt d * ipUpTo v W i j with hxdef
  have hz0 : 0 ≤ z := by linarith
  unfold lamS alphaS lam
  rw [if_neg hij]
  by_cases ha : H.Adj i j
  · simp only [if_pos ha]
    rw [← hxdef]
    have hfl := rbt_flam (-z) (-z + x)
    rw [hlm] at hfl
    obtain ⟨-, h2, h3⟩ := hfl
    have hc : (1 + |-z| + |-z + x|) ^ 3 ≤ (2 * Q + 1) ^ 3 := by
      apply cube_mono _ Q (by positivity)
      have : |-z + x| ≤ z + 1 := by
        calc |-z + x| ≤ |-z| + |x| := abs_add_le _ _
          _ ≤ z + 1 := by rw [abs_neg, abs_of_nonneg hz0]; linarith
      rw [abs_neg, abs_of_nonneg hz0]; linarith
    have hts : -z + x - -z = x := by ring
    rw [hts] at h2 h3
    constructor
    · have : millsLam (-z + x) - aCoef p / p - aCoef p / p * (z - aCoef p / p) * x =
          millsLam (-z + x) - aCoef p / p + aCoef p / p * (aCoef p / p + -z) * x := by ring
      rw [this]
      calc _ ≤ 10 * (1 + |-z| + |-z + x|) ^ 3 * x ^ 2 := h3
        _ ≤ 10 * (2 * Q + 1) ^ 3 * x ^ 2 := by gcongr
    · have : aCoef p / p * (aCoef p / p - z) = aCoef p / p * (aCoef p / p + -z) := by ring
      rw [this]
      calc _ ≤ 10 * (1 + |-z| + |-z + x|) ^ 3 * |x| := h2
        _ ≤ 10 * (2 * Q + 1) ^ 3 * |x| := by gcongr
  · simp only [if_neg ha]
    rw [← hxdef]
    have hfl := rbt_flam z (z - x)
    rw [hlp] at hfl
    obtain ⟨-, h2, h3⟩ := hfl
    have hc : (1 + |z| + |z - x|) ^ 3 ≤ (2 * Q + 1) ^ 3 := by
      apply cube_mono _ Q (by positivity)
      have : |z - x| ≤ z + 1 := by
        calc |z - x| ≤ |z| + |x| := abs_sub _ _
          _ ≤ z + 1 := by rw [abs_of_nonneg hz0]; linarith
      rw [abs_of_nonneg hz0]; linarith
    have hts : z - x - z = -x := by ring
    rw [hts] at h2 h3
    rw [abs_neg] at h2
    rw [neg_sq] at h3
    try rw [← hz]
    constructor
    · have : -millsLam (z - x) - -(aCoef p / (1 - p)) -
          -(aCoef p / (1 - p)) * (z - -(aCoef p / (1 - p))) * x =
          -(millsLam (z - x) - aCoef p / (1 - p) +
            aCoef p / (1 - p) * (aCoef p / (1 - p) + z) * -x) := by ring
      rw [this, abs_neg]
      calc _ ≤ 10 * (1 + |z| + |z - x|) ^ 3 * x ^ 2 := h3
        _ ≤ 10 * (2 * Q + 1) ^ 3 * x ^ 2 := by gcongr
    · have : -(aCoef p / (1 - p)) * (-(aCoef p / (1 - p)) - z) =
          aCoef p / (1 - p) * (aCoef p / (1 - p) + z) := by ring
      rw [this]
      calc _ ≤ 10 * (1 + |z| + |z - x|) ^ 3 * |x| := h2
        _ ≤ 10 * (2 * Q + 1) ^ 3 * |x| := by gcongr
lemma alphaS_symm {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : ℕ)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : alphaS p d H v W i j = alphaS p d H v W j i := by
  unfold alphaS
  rw [ip_symm v W i j]
  by_cases ha : H.Adj i j
  · rw [if_pos ha, if_pos ha.symm]
  · have hb : ¬ H.Adj j i := fun h => ha h.symm
    rw [if_neg ha, if_neg hb]
lemma lamS_symm {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : ℕ)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : lamS p d H v W i j = lamS p d H v W j i := by
  unfold lamS
  rw [alphaS_symm p d H v W i j]
  by_cases ha : H.Adj i j
  · rw [if_pos ha, if_pos ha.symm]
  · have hb : ¬ H.Adj j i := fun h => ha h.symm
    rw [if_neg ha, if_neg hb]
noncomputable def Ssum {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n) (i j : Fin n) : ℝ :=
  ∑ r : Fin n, if v < r then lam p H i r * lam p H j r else 0
lemma qS_eq {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n) (i j : Fin n) :
    qS p d H v i j = lam p H i j * (zp p - lam p H i j) * Ssum p H v i j / Real.sqrt d := rfl
lemma Ssum_symm {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n) (i j : Fin n) :
    Ssum p H v i j = Ssum p H v j i := by
  unfold Ssum
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring
lemma qS_symm {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n) (i j : Fin n) :
    qS p d H v i j = qS p d H v j i := by
  rw [qS_eq, qS_eq, lam_symm p H i j, Ssum_symm]
lemma sum_gt_tail {n : ℕ} (v : Fin n) (f : Fin n → ℝ) :
    (∑ r : Fin n, if v < r then f r else 0) = ∑ r ∈ tailSet n (v.val + 1), f r := by
  unfold tailSet
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  have : v < r ↔ v.val + 1 ≤ r.val := by rw [Fin.lt_def]; omega
  simp only [this]
lemma Ssum_bound {K : ℝ} {n : ℕ} {p : ℝ} {H : SimpleGraph (Fin n)} (hK : 0 ≤ K) (hp0 : 0 < p)
    (hp1 : p < 1) (hE : InEw K n p H) (v : Fin n) (i j : Fin n) (hij : i ≠ j) :
    |Ssum p H v i j| ≤ kap p ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) := by
  unfold Ssum
  rw [sum_gt_tail v (fun r => lam p H i r * lam p H j r)]
  exact tail_lam2 hK hp0 hp1 hE _ i j hij
noncomputable def Gm {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  lamS p d H v.val W i j + qS p d H v i j
lemma Gm_symm {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : Gm p d H v W i j = Gm p d H v W j i := by
  unfold Gm; rw [lamS_symm, qS_symm]
lemma rbtM_eq {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) :
    rbtM p d H v W i j =
      if v < i ∧ v < j ∧ i ≠ j then Real.sqrt d / 2 * Gm p d H v W i j else 0 := by
  unfold rbtM
  rcases lt_trichotomy i j with h | h | h
  · by_cases hv : v < i
    · rw [if_pos ⟨hv, h⟩, if_pos ⟨hv, lt_trans hv h, ne_of_lt h⟩]; rfl
    · rw [if_neg (fun h' => hv h'.1), if_neg (fun h' => lt_asymm h h'.2),
        if_neg (fun h' => hv h'.1)]
  · subst h
    rw [if_neg (fun h' => lt_irrefl _ h'.2), if_neg (fun h' => lt_irrefl _ h'.2),
      if_neg (fun h' => h'.2.2 rfl)]
  · by_cases hv : v < j
    · rw [if_neg (fun h' => lt_asymm h h'.2), if_pos ⟨hv, h⟩,
        if_pos ⟨lt_trans hv h, hv, ne_of_gt h⟩]
      rw [Gm_symm]; rfl
    · rw [if_neg (fun h' => lt_asymm h h'.2), if_neg (fun h' => hv h'.1),
        if_neg (fun h' => hv h'.2.1)]
lemma rbtM_symm {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : rbtM p d H v W i j = rbtM p d H v W j i := by
  rw [rbtM_eq, rbtM_eq, Gm_symm p d H v W i j]
  by_cases h : v < i ∧ v < j ∧ i ≠ j
  · rw [if_pos h, if_pos ⟨h.2.1, h.1, Ne.symm h.2.2⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.1, h'.1, Ne.symm h'.2.2⟩)]
noncomputable def rr (n d : ℕ) : ℝ := Real.sqrt d * (10 * Real.sqrt (n * Real.log n) / d)
lemma rr_nonneg (n d : ℕ) : 0 ≤ rr n d := by
  unfold rr; positivity
lemma ip_bound {n : ℕ} {d : ℕ} {v : Fin n} {W : Fin n → Fin n → ℝ} (hW : projWn d v.val W)
    (i j : Fin n) (hi : v < i) (hj : v < j) (hij : i ≠ j) :
    |ipUpTo v.val W i j| ≤ 10 * Real.sqrt (n * Real.log n) / d := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hW.2 i j (by rw [Fin.lt_def] at hi; omega) h
  · rw [ip_symm]; exact hW.2 j i (by rw [Fin.lt_def] at hj; omega) h
lemma ipv_bound {n : ℕ} {d : ℕ} {v : Fin n} {W : Fin n → Fin n → ℝ} (hW : projWn d v.val W)
    (i : Fin n) (hi : v < i) :
    |ipUpTo v.val W i v| ≤ 10 * Real.sqrt (n * Real.log n) / d := by
  rw [ip_symm]; exact hW.2 v i (by omega) hi
lemma x_bound {n : ℕ} {d : ℕ} {v : Fin n} {W : Fin n → Fin n → ℝ} (hW : projWn d v.val W)
    (i j : Fin n) (hi : v < i) (hj : v < j) (hij : i ≠ j) :
    |Real.sqrt d * ipUpTo v.val W i j| ≤ rr n d := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (ip_bound hW i j hi hj hij) (Real.sqrt_nonneg _)
lemma S_scale (K : ℝ) (hK : 0 ≤ K) (n d : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hn : 1 ≤ (n : ℝ) * Real.log n) (hd : 0 < d) :
    (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) / Real.sqrt d ≤ (K + 2) * rr n d / 10 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdr
  set s := Real.sqrt ((n : ℝ) * Real.log n) with hs
  have hs1 : 1 ≤ s := by rw [hs]; rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn
  have h1 : Real.sqrt (p ^ 2 * n * Real.log n) = p * s := by
    rw [hs, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hp0.le]
  have hrr : rr n d = 10 * s / Real.sqrt d := by
    unfold rr; rw [← hs]
    rw [show Real.sqrt d * (10 * s / d) = 10 * s * (Real.sqrt d / d) by ring,
      Real.sqrt_div_self']
    ring
  rw [h1, hrr, div_le_iff₀ hsd]
  have : (K + 2) * (10 * s / Real.sqrt d) / 10 * Real.sqrt d = (K + 2) * s := by
    field_simp
  rw [this]
  have hs0 : 0 ≤ s := by linarith
  have a1 : K * (p * s) ≤ K * s := by
    have := mul_le_mul_of_nonneg_right hp1 hs0
    nlinarith
  nlinarith
lemma Gm_expand {K : ℝ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
    {W : Fin n → Fin n → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 3)
    (hW : projWn d v.val W) (Q : ℝ) (hzQ : zp p + 1 ≤ Q) (hr1 : rr n d ≤ 1)
    (i j : Fin n) (hi : v < i) (hj : v < j) (hij : i ≠ j) :
    |Gm p d H v W i j - lam p H i j - lam p H i j * (zp p - lam p H i j) *
        (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d)| ≤
      10 * (2 * Q + 1) ^ 3 * rr n d ^ 2 := by
  have hx := x_bound hW i j hi hj hij
  obtain ⟨h1, -⟩ := lamS_expand p hp0 hp1 d H v.val W i j hij Q hzQ (le_trans hx hr1)
  have : Gm p d H v W i j - lam p H i j - lam p H i j * (zp p - lam p H i j) *
        (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d) =
      lamS p d H v.val W i j - lam p H i j -
        lam p H i j * (zp p - lam p H i j) * (Real.sqrt d * ipUpTo v.val W i j) := by
    unfold Gm; rw [qS_eq]; ring
  rw [this]
  refine le_trans h1 ?_
  have hx2 : (Real.sqrt d * ipUpTo v.val W i j) ^ 2 ≤ rr n d ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have : 0 ≤ 10 * (2 * Q + 1) ^ 3 := by
    have : 0 ≤ Q := by linarith [(rbf52_zp p hp0 hp1).1]
    positivity
  exact mul_le_mul_of_nonneg_left hx2 this
lemma Gm_sub {K : ℝ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
    {W : Fin n → Fin n → ℝ} (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (hE : InEw K n p H)
    (hW : projWn d v.val W) (Q : ℝ) (hzQ : zp p + 1 ≤ Q) (hr1 : rr n d ≤ 1)
    (hn : 1 ≤ (n : ℝ) * Real.log n) (hd : 0 < d)
    (i j : Fin n) (hi : v < i) (hj : v < j) (hij : i ≠ j) :
    |Gm p d H v W i j - lam p H i j| ≤ 300 * Q ^ 4 * (K + 2) * rr n d := by
  have hz := rbf52_zp p hp0 hp1
  have hQ1 : 5 / 4 ≤ Q := by linarith [hz.1]
  have hr0 := rr_nonneg n d
  have hx := x_bound hW i j hi hj hij
  have hfine := Gm_expand (K := K) hp0 hp1 hW Q hzQ hr1 i j hi hj hij (H := H)
  have hl := abs_lam_le p hp0 hp1 H i j
  have hzl : |zp p - lam p H i j| ≤ 2 * Q := by
    calc |zp p - lam p H i j| ≤ |zp p| + |lam p H i j| := abs_sub _ _
      _ ≤ 2 * Q := by rw [abs_of_nonneg (by linarith [hz.1])]; linarith
  have hS := Ssum_bound hK hp0 (by linarith) hE v i j hij
  have hk := kap_le p hp0 hp1
  have hk0 := kap_nonneg p hp0 (by linarith)
  have hsc := S_scale K hK n d p hp0 (by linarith) hn hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hSd : |Ssum p H v i j / Real.sqrt d| ≤ 3 * Q ^ 2 * ((K + 2) * rr n d / 10) := by
    rw [abs_div, abs_of_pos hsd, div_le_iff₀ hsd]
    have hk2 : kap p ^ 2 ≤ 3 * Q ^ 2 := by
      have : kap p ≤ 3 / 2 * Q := by linarith
      nlinarith
    have hT : 0 ≤ K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p := by positivity
    have := (div_le_iff₀ hsd).mp hsc
    calc |Ssum p H v i j| ≤ kap p ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) := hS
      _ ≤ 3 * Q ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) :=
          mul_le_mul_of_nonneg_right hk2 hT
      _ ≤ 3 * Q ^ 2 * ((K + 2) * rr n d / 10 * Real.sqrt d) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hsum : |Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d| ≤
      rr n d + 3 * Q ^ 2 * ((K + 2) * rr n d / 10) :=
    le_trans (abs_add_le _ _) (add_le_add hx hSd)
  have hmain : |lam p H i j * (zp p - lam p H i j) *
      (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d)| ≤
      Q * (2 * Q) * (rr n d + 3 * Q ^ 2 * ((K + 2) * rr n d / 10)) := by
    rw [abs_mul, abs_mul]
    apply mul_le_mul (mul_le_mul (by linarith) hzl (abs_nonneg _) (by linarith)) hsum
      (abs_nonneg _) (by positivity)
  have hcube : 10 * (2 * Q + 1) ^ 3 * rr n d ^ 2 ≤ 10 * (3 * Q) ^ 3 * rr n d := by
    have h1 : (2 * Q + 1) ^ 3 ≤ (3 * Q) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : rr n d ^ 2 ≤ rr n d := by nlinarith
    calc 10 * (2 * Q + 1) ^ 3 * rr n d ^ 2 ≤ 10 * (3 * Q) ^ 3 * rr n d ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  have htot := abs_sub_le (Gm p d H v W i j - lam p H i j)
    (lam p H i j * (zp p - lam p H i j) *
      (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d)) 0
  rw [sub_zero] at htot
  have e1 : |Gm p d H v W i j - lam p H i j| ≤
      10 * (2 * Q + 1) ^ 3 * rr n d ^ 2 +
        Q * (2 * Q) * (rr n d + 3 * Q ^ 2 * ((K + 2) * rr n d / 10)) := by
    have := abs_add_le (Gm p d H v W i j - lam p H i j - lam p H i j * (zp p - lam p H i j) *
        (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d))
      (lam p H i j * (zp p - lam p H i j) *
        (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d))
    rw [sub_add_cancel] at this
    linarith
  refine le_trans e1 ?_
  have hQ4 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hQ34 : Q ^ 3 ≤ Q ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hK2 : 2 ≤ K + 2 := by linarith
  have : 10 * (3 * Q) ^ 3 * rr n d + Q * (2 * Q) * (rr n d + 3 * Q ^ 2 * ((K + 2) * rr n d / 10))
      = rr n d * (270 * Q ^ 3 + 2 * Q ^ 2 + 3 / 5 * Q ^ 4 * (K + 2)) := by ring
  have h2 : 270 * Q ^ 3 + 2 * Q ^ 2 + 3 / 5 * Q ^ 4 * (K + 2) ≤ 300 * Q ^ 4 * (K + 2) := by
    nlinarith
  calc _ ≤ 10 * (3 * Q) ^ 3 * rr n d +
        Q * (2 * Q) * (rr n d + 3 * Q ^ 2 * ((K + 2) * rr n d / 10)) := by linarith
    _ = rr n d * (270 * Q ^ 3 + 2 * Q ^ 2 + 3 / 5 * Q ^ 4 * (K + 2)) := this
    _ ≤ rr n d * (300 * Q ^ 4 * (K + 2)) := mul_le_mul_of_nonneg_left h2 hr0
    _ = _ := by ring
lemma kap_bound {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
    {W : Fin n → Fin n → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 3)
    (hW : projWn d v.val W) (Q : ℝ) (hzQ : zp p + 1 ≤ Q) (hr1 : rr n d ≤ 1) (i j : Fin n) :
    0 ≤ rbtKap p d H v W i j ∧
      rbtKap p d H v W i j ≤ d / 2 * (2 * Q * |lam p H i j| + 10 * (2 * Q + 1) ^ 3 * rr n d) := by
  have hz := rbf52_zp p hp0 hp1
  have hQ0 : 0 ≤ Q := by linarith [hz.1]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold rbtKap
  split_ifs with h
  · obtain ⟨hvi, hij⟩ := h
    have hx := x_bound hW i j hvi (lt_trans hvi hij) (ne_of_lt hij)
    obtain ⟨-, h2⟩ := lamS_expand p hp0 hp1 d H v.val W i j (ne_of_lt hij) Q hzQ (le_trans hx hr1)
    have hnn := (rbt_flam 0 (alphaS p d H v.val W i j)).1
    constructor
    · exact div_nonneg (mul_nonneg hnn hd0) (by norm_num)
    · set g := millsLam (alphaS p d H v.val W i j) * (millsLam (alphaS p d H v.val W i j) +
        alphaS p d H v.val W i j)
      have hl := abs_lam_le p hp0 hp1 H i j
      have hlz : |lam p H i j * (lam p H i j - zp p)| ≤ 2 * Q * |lam p H i j| := by
        rw [abs_mul, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        calc |lam p H i j - zp p| ≤ |lam p H i j| + |zp p| := abs_sub _ _
          _ ≤ 2 * Q := by rw [abs_of_nonneg (show 0 ≤ zp p by linarith [hz.1])]; linarith
      have hg : g ≤ 2 * Q * |lam p H i j| + 10 * (2 * Q + 1) ^ 3 * rr n d := by
        have a := le_abs_self (g - lam p H i j * (lam p H i j - zp p))
        have b := le_abs_self (lam p H i j * (lam p H i j - zp p))
        have c : 10 * (2 * Q + 1) ^ 3 * |Real.sqrt d * ipUpTo v.val W i j| ≤
            10 * (2 * Q + 1) ^ 3 * rr n d := mul_le_mul_of_nonneg_left hx (by positivity)
        linarith
      have : g * d / 2 = d / 2 * g := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hg (by positivity)
  · constructor
    · exact le_refl 0
    · have : 0 ≤ 2 * Q * |lam p H i j| + 10 * (2 * Q + 1) ^ 3 * rr n d := by
        have := rr_nonneg n d; positivity
      positivity
noncomputable def E1v (C₁ : ℝ) (B₁ n d : ℕ) : ℝ :=
  C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d)
noncomputable def E2v (C₁ : ℝ) (B₁ n d : ℕ) : ℝ :=
  C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n / (d * Real.sqrt d)
noncomputable def rho (n d : ℕ) : ℝ := 10 * Real.sqrt (n * Real.log n) / d
lemma rho_nonneg (n d : ℕ) : 0 ≤ rho n d := by unfold rho; positivity
section Agg
variable {K C₁ : ℝ} {B₁ : ℕ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
  {W : Fin n → Fin n → ℝ} {m e f : Fin n → ℝ}
lemma lamv_mul_le (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q) (i : Fin n)
    (x : ℝ) (hx : |x| ≤ rho n d) :
    |lam p H v i * (zp p - lam p H v i) * x| ≤ |lam p H v i| * (2 * Q * rho n d) := by
  have hz := rbf52_zp p hp0 hp1
  have hl := abs_lam_le p hp0 hp1 H v i
  have hzl : |zp p - lam p H v i| ≤ 2 * Q := by
    calc |zp p - lam p H v i| ≤ |zp p| + |lam p H v i| := abs_sub _ _
      _ ≤ 2 * Q := by rw [abs_of_nonneg (show 0 ≤ zp p by linarith [hz.1])]; linarith
  rw [abs_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hzl hx (abs_nonneg _) (by linarith))
    (abs_nonneg _)
lemma m_dec (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (i : Fin n) :
    |m i - (if v < i then lam p H v i / Real.sqrt d else 0)| ≤
      |lam p H v i| * (2 * Q * rho n d) + E1v C₁ B₁ n d := by
  have hE1 : 0 ≤ E1v C₁ B₁ n d := by
    unfold E1v
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  by_cases hi : v < i
  · rw [if_pos hi]
    have h1 : |m i - (lam p H v i / Real.sqrt d +
        lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v)| ≤ E1v C₁ B₁ n d :=
      hyp.2.2.2.2.1 i hi
    have h2 := lamv_mul_le (H := H) (v := v) hp0 hp1 Q hzQ i (ipUpTo v.val W i v)
      (ipv_bound hyp.2.2.1 i hi)
    have := abs_add_le (m i - (lam p H v i / Real.sqrt d +
        lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v))
      (lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v)
    have e : m i - (lam p H v i / Real.sqrt d +
        lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v) +
        lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v =
        m i - lam p H v i / Real.sqrt d := by ring
    rw [e] at this
    linarith
  · rw [if_neg hi, (hyp.2.2.2.1 i hi).1, sub_zero, abs_zero]
    have := rho_nonneg n d
    positivity
lemma m_abs (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (i : Fin n) :
    |m i| ≤ |lam p H v i| * (1 / Real.sqrt d + 2 * Q * rho n d) + E1v C₁ B₁ n d := by
  have h := m_dec hp0 hp1 Q hzQ hyp hC i
  have h2 : |(if v < i then lam p H v i / Real.sqrt d else 0)| ≤ |lam p H v i| * (1 / Real.sqrt d) := by
    split_ifs
    · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]; ring_nf; rfl
    · rw [abs_zero]; positivity
  have := abs_add_le (m i - (if v < i then lam p H v i / Real.sqrt d else 0))
    (if v < i then lam p H v i / Real.sqrt d else 0)
  rw [sub_add_cancel] at this
  nlinarith
lemma e_abs (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (i : Fin n) :
    |e i| ≤ (1 + Q * Q) / d + E2v C₁ B₁ n d := by
  have hE2 : 0 ≤ E2v C₁ B₁ n d := by
    unfold E2v
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  by_cases hi : v < i
  · have h1 : |e i - (1 + zp p * lam p H v i) / d| ≤ E2v C₁ B₁ n d := hyp.2.2.2.2.2.1 i hi
    have hl := abs_lam_le p hp0 hp1 H v i
    have h2 : |(1 + zp p * lam p H v i) / d| ≤ (1 + Q * Q) / d := by
      rw [abs_div, abs_of_nonneg hd0]
      apply div_le_div_of_nonneg_right _ hd0
      calc |1 + zp p * lam p H v i| ≤ |1| + |zp p * lam p H v i| := abs_add_le _ _
        _ ≤ 1 + Q * Q := by
          rw [abs_one, abs_mul, abs_of_nonneg (show 0 ≤ zp p by linarith [hz.1])]
          have : zp p * |lam p H v i| ≤ Q * Q :=
            mul_le_mul (by linarith) (by linarith) (abs_nonneg _) hQ
          linarith
    have := abs_add_le (e i - (1 + zp p * lam p H v i) / d) ((1 + zp p * lam p H v i) / d)
    rw [sub_add_cancel] at this
    linarith
  · rw [(hyp.2.2.2.1 i hi).2.1, abs_zero]; positivity
lemma Mm_pt (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (hd : 0 < d) (γ : ℝ) (hγ : 0 ≤ γ)
    (i : Fin n) (hi : v < i)
    (hG : ∀ j, v < j → i ≠ j → |Gm p d H v W i j - lam p H i j| ≤ γ) (j : Fin n) :
    |rbtM p d H v W i j * m j - (if v < j then 1 / 2 * (lam p H i j * lam p H v j) else 0)| ≤
      Real.sqrt d / 2 * (2 * Q * rho n d * (|lam p H i j| * |lam p H v j|) +
        E1v C₁ B₁ n d * |lam p H i j| + γ * |m j|) := by
  have hE1 : 0 ≤ E1v C₁ B₁ n d := by
    unfold E1v
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hρ := rho_nonneg n d
  have hU0 : 0 ≤ Real.sqrt d / 2 * (2 * Q * rho n d * (|lam p H i j| * |lam p H v j|) +
        E1v C₁ B₁ n d * |lam p H i j| + γ * |m j|) := by positivity
  by_cases hj : v < j
  · rw [if_pos hj]
    by_cases hij : i = j
    · subst hij
      rw [rbtM_eq, if_neg (fun h => h.2.2 rfl), lam_self]
      simp only [zero_mul, mul_zero, sub_zero, abs_zero]
      positivity
    · rw [rbtM_eq, if_pos ⟨hi, hj, hij⟩]
      have hG' := hG j hj hij
      have hmd := m_dec hp0 hp1 Q hzQ hyp hC j
      rw [if_pos hj] at hmd
      have hsdp : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
      have e : Real.sqrt d / 2 * Gm p d H v W i j * m j - 1 / 2 * (lam p H i j * lam p H v j) =
          Real.sqrt d / 2 * (lam p H i j * (m j - lam p H v j / Real.sqrt d) +
            (Gm p d H v W i j - lam p H i j) * m j) := by
        field_simp; ring
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hmj := abs_nonneg (m j)
      calc |lam p H i j * (m j - lam p H v j / Real.sqrt d) +
            (Gm p d H v W i j - lam p H i j) * m j|
          ≤ |lam p H i j| * |m j - lam p H v j / Real.sqrt d| +
              |Gm p d H v W i j - lam p H i j| * |m j| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |lam p H i j| * (|lam p H v j| * (2 * Q * rho n d) + E1v C₁ B₁ n d) + γ * |m j| :=
            add_le_add (mul_le_mul_of_nonneg_left hmd (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hG' hmj)
        _ = _ := by ring
  · rw [if_neg hj, rbtM_eq, if_neg (fun h => hj h.2.1)]
    simp only [zero_mul, sub_zero, abs_zero]
    exact hU0
lemma sum_abs_m (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) :
    ∑ j, |m j| ≤ 2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho n d) +
        n * E1v C₁ B₁ n d := by
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hk := kap_le p hp0 hp1
  have hkQ : kap p ≤ 2 * Q := by linarith
  have hρ := rho_nonneg n d
  calc ∑ j, |m j| ≤ ∑ j, (|lam p H v j| * (1 / Real.sqrt d + 2 * Q * rho n d) +
        E1v C₁ B₁ n d) := Finset.sum_le_sum fun j _ => m_abs hp0 hp1 Q hzQ hyp hC j
    _ = (∑ j, |lam p H v j|) * (1 / Real.sqrt d + 2 * Q * rho n d) + n * E1v C₁ B₁ n d := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]; simp
    _ ≤ _ := by
        have h1 := le_trans (sum_abs_lam hK hp0 (by linarith) hyp.1 v)
          (mul_le_mul_of_nonneg_right hkQ (by positivity))
        have : 0 ≤ 1 / Real.sqrt d + 2 * Q * rho n d := by positivity
        have := mul_le_mul_of_nonneg_right h1 this
        linarith
lemma Mm_bound (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁)
    (hn : 1 ≤ (n : ℝ) * Real.log n) (hd : 0 < d) (γ : ℝ) (hγ : 0 ≤ γ)
    (hG : ∀ i j, v < i → v < j → i ≠ j → |Gm p d H v W i j - lam p H i j| ≤ γ) (i : Fin n) :
    |∑ j, rbtM p d H v W i j * m j| ≤
      3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n)) +
      Real.sqrt d / 2 * (2 * Q * rho n d * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
        E1v C₁ B₁ n d * (2 * Q * (K * p * n)) +
        γ * (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho n d) + n * E1v C₁ B₁ n d)) := by
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hk := kap_le p hp0 hp1
  have hk0 := kap_nonneg p hp0 (by linarith)
  have hkQ : kap p ≤ 2 * Q := by linarith
  have hk2 : kap p ^ 2 ≤ 3 * Q ^ 2 := by
    have : kap p ≤ 3 / 2 * Q := by linarith
    nlinarith
  have hE : InEw K n p H := hyp.1
  have hE1 : 0 ≤ E1v C₁ B₁ n d := by
    unfold E1v
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
  have hρ := rho_nonneg n d
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hP0 : 0 ≤ p * Real.sqrt (n * Real.log n) := by positivity
  have hs3 := sum_abs_m hK hp0 hp1 Q hzQ hyp hC
  have hX : 0 ≤ 2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho n d) +
      n * E1v C₁ B₁ n d := le_trans (Finset.sum_nonneg fun j _ => abs_nonneg (m j)) hs3
  by_cases hi : v < i
  swap
  · have : ∀ j, rbtM p d H v W i j * m j = 0 := by
      intro j; rw [rbtM_eq, if_neg (fun h => hi h.1), zero_mul]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_const_zero, abs_zero]
    positivity
  have hpt := Mm_pt hK hp0 hp1 Q hzQ hyp hC hd γ hγ i hi (fun j hj hij => hG i j hi hj hij)
  have hTsum : |∑ j, (if v < j then 1 / 2 * (lam p H i j * lam p H v j) else 0)| ≤
      3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n)) := by
    have : ∑ j, (if v < j then 1 / 2 * (lam p H i j * lam p H v j) else 0) =
        1 / 2 * ∑ j ∈ tailSet n (v.val + 1), lam p H i j * lam p H v j := by
      rw [← sum_gt_tail v (fun j => lam p H i j * lam p H v j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := tail_lam2 hK hp0 (by linarith) hE (v.val + 1) i v (ne_of_gt hi)
    have hs1 : 1 ≤ Real.sqrt (n * Real.log n) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn
    have h2 : K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p ≤
        (K + 2) * (p * Real.sqrt (n * Real.log n)) := by
      rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hp0.le]
      nlinarith
    have h3 : kap p ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) ≤
        3 * Q ^ 2 * ((K + 2) * (p * Real.sqrt (n * Real.log n))) :=
      mul_le_mul hk2 h2 (by positivity) (by positivity)
    nlinarith
  have hs1 : ∑ j, |lam p H i j| * |lam p H v j| ≤ 3 * Q ^ 2 * (K * p ^ 2 * n) :=
    le_trans (sum_abs_lam2 hK hp0 (by linarith) hE i v (ne_of_gt hi))
      (mul_le_mul_of_nonneg_right hk2 (by positivity))
  have hs2 : ∑ j, |lam p H i j| ≤ 2 * Q * (K * p * n) :=
    le_trans (sum_abs_lam hK hp0 (by linarith) hE i)
      (mul_le_mul_of_nonneg_right hkQ (by positivity))
  have hUsum : ∑ j, Real.sqrt d / 2 * (2 * Q * rho n d * (|lam p H i j| * |lam p H v j|) +
        E1v C₁ B₁ n d * |lam p H i j| + γ * |m j|) ≤
      Real.sqrt d / 2 * (2 * Q * rho n d * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
        E1v C₁ B₁ n d * (2 * Q * (K * p * n)) +
        γ * (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho n d) + n * E1v C₁ B₁ n d)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have a1 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 2 * Q * rho n d by positivity)
    have a2 := mul_le_mul_of_nonneg_left hs2 hE1
    have a3 := mul_le_mul_of_nonneg_left hs3 hγ
    linarith
  have hdiff : |∑ j, rbtM p d H v W i j * m j -
      ∑ j, (if v < j then 1 / 2 * (lam p H i j * lam p H v j) else 0)| ≤
      ∑ j, Real.sqrt d / 2 * (2 * Q * rho n d * (|lam p H i j| * |lam p H v j|) +
        E1v C₁ B₁ n d * |lam p H i j| + γ * |m j|) := by
    rw [← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hpt j)
  have := abs_add_le (∑ j, rbtM p d H v W i j * m j -
      ∑ j, (if v < j then 1 / 2 * (lam p H i j * lam p H v j) else 0))
    (∑ j, (if v < j then 1 / 2 * (lam p H i j * lam p H v j) else 0))
  rw [sub_add_cancel] at this
  linarith
end Agg
lemma sq_le_of_abs {x a : ℝ} (h : |x| ≤ a) : x ^ 2 ≤ a ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
lemma qfHalfVar_le {n : ℕ} (M : Fin n → Fin n → ℝ) (m e : Fin n → ℝ) (Sb Ab Mb : ℝ)
    (hSb : 0 ≤ Sb) (hS : ∀ i, |e i - m i ^ 2| ≤ Sb) (hA : ∀ i, |∑ j, M i j * m j| ≤ Ab)
    (hM : ∑ i, ∑ j, M i j ^ 2 ≤ Mb) :
    qfHalfVar M m e ≤ 2 * (n * (Sb * Ab ^ 2)) + Sb ^ 2 * Mb := by
  unfold qfHalfVar
  have h1 : ∑ i, (e i - m i ^ 2) * (∑ j, M i j * m j) ^ 2 ≤ n * (Sb * Ab ^ 2) := by
    calc ∑ i, (e i - m i ^ 2) * (∑ j, M i j * m j) ^ 2 ≤ ∑ _i : Fin n, Sb * Ab ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have a := le_trans (le_abs_self _) (hS i)
          have b := sq_le_of_abs (hA i)
          have c := sq_nonneg (∑ j, M i j * m j)
          calc (e i - m i ^ 2) * (∑ j, M i j * m j) ^ 2 ≤ Sb * (∑ j, M i j * m j) ^ 2 :=
                mul_le_mul_of_nonneg_right a c
            _ ≤ Sb * Ab ^ 2 := mul_le_mul_of_nonneg_left b hSb
      _ = n * (Sb * Ab ^ 2) := by simp
  have h2 : ∑ i, ∑ j, M i j ^ 2 * (e i - m i ^ 2) * (e j - m j ^ 2) ≤ Sb ^ 2 * Mb := by
    calc ∑ i, ∑ j, M i j ^ 2 * (e i - m i ^ 2) * (e j - m j ^ 2)
        ≤ ∑ i, ∑ j, Sb ^ 2 * M i j ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have a : (e i - m i ^ 2) * (e j - m j ^ 2) ≤ Sb ^ 2 := by
            have := abs_mul (e i - m i ^ 2) (e j - m j ^ 2)
            have b : |e i - m i ^ 2| * |e j - m j ^ 2| ≤ Sb * Sb :=
              mul_le_mul (hS i) (hS j) (abs_nonneg _) hSb
            nlinarith [le_abs_self ((e i - m i ^ 2) * (e j - m j ^ 2))]
          have c := sq_nonneg (M i j)
          calc M i j ^ 2 * (e i - m i ^ 2) * (e j - m j ^ 2)
              = M i j ^ 2 * ((e i - m i ^ 2) * (e j - m j ^ 2)) := by ring
            _ ≤ M i j ^ 2 * Sb ^ 2 := mul_le_mul_of_nonneg_left a c
            _ = _ := by ring
      _ = Sb ^ 2 * ∑ i, ∑ j, M i j ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
      _ ≤ Sb ^ 2 * Mb := mul_le_mul_of_nonneg_left hM (by positivity)
  linarith
lemma qfDelta2_le {n : ℕ} (M : Fin n → Fin n → ℝ) (m : Fin n → ℝ) (b Ab Mb : ℝ)
    (hA : ∀ i, |∑ j, M i j * m j| ≤ Ab) (hM : ∑ i, ∑ j, M i j ^ 2 ≤ Mb) :
    qfDelta2 M m b ≤ b ^ 4 * Mb + b ^ 2 * (n * Ab ^ 2) := by
  unfold qfDelta2
  have h1 : ∑ i, (∑ j, M i j * m j) ^ 2 ≤ n * Ab ^ 2 := by
    calc ∑ i, (∑ j, M i j * m j) ^ 2 ≤ ∑ _i : Fin n, Ab ^ 2 :=
          Finset.sum_le_sum fun i _ => sq_le_of_abs (hA i)
      _ = n * Ab ^ 2 := by simp
  have a := mul_le_mul_of_nonneg_left hM (show 0 ≤ b ^ 4 by positivity)
  have c := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b ^ 2 by positivity)
  linarith
lemma qfVarY_le {n : ℕ} (κ : Fin n → Fin n → ℝ) (e f : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (Eb F : ℝ) (hEb : 0 ≤ Eb) (hF : 0 ≤ F)
    (hk0 : ∀ i j, 0 ≤ κ i j) (hw : ∀ i j, κ i j + κ j i ≤ w i j)
    (he : ∀ i, |e i| ≤ Eb) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) (Wr Ws : ℝ)
    (hWr : ∀ i, ∑ j, w i j ≤ Wr) (hWs : ∑ i, ∑ j, w i j ^ 2 ≤ Ws) :
    qfVarY κ e f ≤ n * (F * (Eb * Wr) ^ 2) + F ^ 2 * Ws := by
  unfold qfVarY
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => le_trans (add_nonneg (hk0 i j) (hk0 j i)) (hw i j)
  have h1 : ∑ i, f i * (∑ j, (κ i j + κ j i) * e j) ^ 2 ≤ n * (F * (Eb * Wr) ^ 2) := by
    calc ∑ i, f i * (∑ j, (κ i j + κ j i) * e j) ^ 2 ≤ ∑ _i : Fin n, F * (Eb * Wr) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hs : |∑ j, (κ i j + κ j i) * e j| ≤ Eb * Wr := by
            calc |∑ j, (κ i j + κ j i) * e j| ≤ ∑ j, |(κ i j + κ j i) * e j| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j, Eb * w i j := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [abs_mul, abs_of_nonneg (add_nonneg (hk0 i j) (hk0 j i))]
                  calc (κ i j + κ j i) * |e j| ≤ w i j * Eb :=
                        mul_le_mul (hw i j) (he j) (abs_nonneg _) (hw0 i j)
                    _ = Eb * w i j := by ring
              _ = Eb * ∑ j, w i j := by rw [Finset.mul_sum]
              _ ≤ Eb * Wr := mul_le_mul_of_nonneg_left (hWr i) hEb
          have a := sq_le_of_abs hs
          calc f i * (∑ j, (κ i j + κ j i) * e j) ^ 2 ≤ F * (∑ j, (κ i j + κ j i) * e j) ^ 2 :=
                mul_le_mul_of_nonneg_right (hf i).2 (sq_nonneg _)
            _ ≤ F * (Eb * Wr) ^ 2 := mul_le_mul_of_nonneg_left a hF
      _ = n * (F * (Eb * Wr) ^ 2) := by simp
  have h2 : ∑ i, ∑ j, (κ i j + κ j i) ^ 2 * f i * f j ≤ F ^ 2 * Ws := by
    calc ∑ i, ∑ j, (κ i j + κ j i) ^ 2 * f i * f j ≤ ∑ i, ∑ j, F ^ 2 * w i j ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have a : (κ i j + κ j i) ^ 2 ≤ w i j ^ 2 :=
            pow_le_pow_left₀ (add_nonneg (hk0 i j) (hk0 j i)) (hw i j) 2
          have b : f i * f j ≤ F * F := mul_le_mul (hf i).2 (hf j).2 (hf j).1 hF
          have c : 0 ≤ f i * f j := mul_nonneg (hf i).1 (hf j).1
          calc (κ i j + κ j i) ^ 2 * f i * f j = (κ i j + κ j i) ^ 2 * (f i * f j) := by ring
            _ ≤ w i j ^ 2 * (F * F) := mul_le_mul a b c (sq_nonneg _)
            _ = _ := by ring
      _ = F ^ 2 * ∑ i, ∑ j, w i j ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
      _ ≤ F ^ 2 * Ws := mul_le_mul_of_nonneg_left hWs (by positivity)
  linarith
section Spec
variable {K : ℝ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
  {W : Fin n → Fin n → ℝ}
lemma sumsum_abs_lam (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hE : InEw K n p H) : ∑ i, ∑ j, |lam p H i j| ≤ n * (2 * Q * (K * p * n)) := by
  have hk := kap_le p hp0 hp1
  have hz := rbf52_zp p hp0 hp1
  have hkQ : kap p ≤ 2 * Q := by linarith [hz.1]
  calc ∑ i, ∑ j, |lam p H i j| ≤ ∑ _i : Fin n, 2 * Q * (K * p * n) :=
        Finset.sum_le_sum fun i _ => le_trans (sum_abs_lam hK hp0 (by linarith) hE i)
          (mul_le_mul_of_nonneg_right hkQ (by positivity))
    _ = _ := by simp
lemma MM_sum (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hE : InEw K n p H) (γ : ℝ) (hγ : 0 ≤ γ)
    (hG : ∀ i j, v < i → v < j → i ≠ j → |Gm p d H v W i j - lam p H i j| ≤ γ) :
    ∑ i, ∑ j, rbtM p d H v W i j ^ 2 ≤
      d / 2 * (Q * (n * (2 * Q * (K * p * n))) + n ^ 2 * γ ^ 2) := by
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hpt : ∀ i j, rbtM p d H v W i j ^ 2 ≤ d / 2 * (Q * |lam p H i j| + γ ^ 2) := by
    intro i j
    rw [rbtM_eq]
    split_ifs with h
    · obtain ⟨hi, hj, hij⟩ := h
      have hg := hG i j hi hj hij
      have hl := abs_lam_le p hp0 hp1 H i j
      have hG2 : Gm p d H v W i j ^ 2 ≤ 2 * (Q * |lam p H i j|) + 2 * γ ^ 2 := by
        have a : |Gm p d H v W i j| ≤ |lam p H i j| + γ := by
          have := abs_add_le (Gm p d H v W i j - lam p H i j) (lam p H i j)
          rw [sub_add_cancel] at this; linarith
        have b := sq_le_of_abs a
        have c : |lam p H i j| ^ 2 ≤ Q * |lam p H i j| := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        nlinarith [sq_nonneg (|lam p H i j| - γ)]
      have e : (Real.sqrt d / 2 * Gm p d H v W i j) ^ 2 = d / 4 * Gm p d H v W i j ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hd0]; ring
      rw [e]
      nlinarith
    · rw [sq, zero_mul]; positivity
  calc ∑ i, ∑ j, rbtM p d H v W i j ^ 2 ≤ ∑ i, ∑ j, d / 2 * (Q * |lam p H i j| + γ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = ∑ i, ∑ j, (d / 2 * Q) * |lam p H i j| + ∑ _i : Fin n, ∑ _j : Fin n, d / 2 * γ ^ 2 := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = (d / 2 * Q) * ∑ i, ∑ j, |lam p H i j| + n * (n * (d / 2 * γ ^ 2)) := by
        simp [Finset.mul_sum]
    _ = d / 2 * (Q * ∑ i, ∑ j, |lam p H i j| + n ^ 2 * γ ^ 2) := by ring
    _ ≤ _ := by
        have := sumsum_abs_lam hK hp0 hp1 Q hzQ hE
        have := mul_le_mul_of_nonneg_left this hQ
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
end Spec
lemma log_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith
lemma zp_le_Q (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (hnp : 1 ≤ (n : ℝ) * p) :
    zp p + 1 ≤ Real.log n + 3 := by
  obtain ⟨-, h2, -⟩ := rbf52_zp p hp0 hp1
  have hn0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h | h
    · exact h
    · rw [← h] at hnp; linarith
  have h1p : 1 / p ≤ n := by rw [div_le_iff₀ hp0]; linarith
  have hlog : Real.log (1 / p) ≤ Real.log n := Real.log_le_log (by positivity) h1p
  have hL0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hs : Real.sqrt (2 * Real.log (1 / p)) ≤ Real.log n + 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith
lemma le_sqrt_of_sq {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ x) : a ≤ Real.sqrt x := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq ha] at this
lemma rr_eq (n d : ℕ) (hd : 0 < d) :
    rr n d = 10 * Real.sqrt (n * Real.log n) / Real.sqrt d := by
  unfold rr
  rw [show Real.sqrt d * (10 * Real.sqrt (n * Real.log n) / d) =
    10 * Real.sqrt (n * Real.log n) * (Real.sqrt d / d) by ring, Real.sqrt_div_self']
  ring
lemma rho_eq (n d : ℕ) (hd : 0 < d) : rho n d = rr n d / Real.sqrt d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  unfold rho rr
  field_simp
noncomputable def Lam1 (C₁ : ℝ) (B₁ n : ℕ) : ℝ :=
  C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)
section Reg
variable (C₁ : ℝ) (B₁ : ℕ) (n d : ℕ)
lemma reg_rr (Q : ℝ) (hn : 3 ≤ n) (hd : 3 ≤ d) (hQ1 : 1 ≤ Q)
    (F1 : 400 * Q ^ 2 * (n * Real.log n) ≤ d) : 2 * Q * rr n d ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd0' : 0 < d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd0'
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hnL : 0 ≤ (n : ℝ) * Real.log n := by
    have := Real.log_natCast_nonneg n; positivity
  have h : 20 * Q * Real.sqrt (n * Real.log n) ≤ Real.sqrt d := by
    apply le_sqrt_of_sq (by positivity)
    rw [mul_pow, Real.sq_sqrt hnL]; nlinarith
  rw [rr_eq n d hd0', show 2 * Q * (10 * Real.sqrt (↑n * Real.log ↑n) / Real.sqrt ↑d) =
    20 * Q * Real.sqrt (↑n * Real.log ↑n) / Real.sqrt ↑d by ring, div_le_one hsd]
  exact h
lemma lam1_split (hC : 0 ≤ C₁) (hn : 3 ≤ n) :
    0 ≤ C₁ * Real.log n ^ B₁ * (8 * Real.log n) ^ B₁ ∧
    0 ≤ C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ ∧
    Lam1 C₁ B₁ n = C₁ * Real.log n ^ B₁ * (8 * Real.log n) ^ B₁ +
      C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ := by
  have hL1 : 1 ≤ Real.log n := log_ge_one hn
  refine ⟨by positivity, by positivity, ?_⟩
  unfold Lam1; ring
lemma reg_E1 (hC : 0 ≤ C₁) (hn : 3 ≤ n) (hd : 3 ≤ d)
    (F3 : 12 * Lam1 C₁ B₁ n * (n : ℝ) ^ 2 ≤ d) (F4 : 144 * Lam1 C₁ B₁ n ^ 2 ≤ d) :
    Real.sqrt d * E1v C₁ B₁ n d * n ≤ 1 / 6 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hL1 : 1 ≤ Real.log n := log_ge_one hn
  have hx := logd_le B₁ n d hn1 hd1
  obtain ⟨ha, hb, hL⟩ := lam1_split C₁ B₁ n hC hn
  have hc0 : 0 ≤ C₁ * Real.log n ^ B₁ := by positivity
  have e : Real.sqrt d * E1v C₁ B₁ n d * n =
      C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * (n : ℝ) ^ 2 / d := by
    unfold E1v; field_simp
  rw [e, div_le_iff₀ hd0]
  have h1 : C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * (n : ℝ) ^ 2 ≤
      C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁ * Real.sqrt d /
        (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hx hc0
  have h2 : C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁ * Real.sqrt d /
        (n : ℝ) ^ 2) * (n : ℝ) ^ 2 =
      C₁ * Real.log n ^ B₁ * (8 * Real.log n) ^ B₁ * (n : ℝ) ^ 2 +
        C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ * Real.sqrt d := by
    field_simp
  have h3 : C₁ * Real.log n ^ B₁ * (8 * Real.log n) ^ B₁ * (n : ℝ) ^ 2 ≤
      Lam1 C₁ B₁ n * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by rw [hL]; linarith) (by positivity)
  have h4 : C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ * Real.sqrt d ≤
      Lam1 C₁ B₁ n * Real.sqrt d :=
    mul_le_mul_of_nonneg_right (by rw [hL]; linarith) hsd.le
  have hLam : 0 ≤ Lam1 C₁ B₁ n := by rw [hL]; linarith
  have h5 : 12 * Lam1 C₁ B₁ n ≤ Real.sqrt d := by
    apply le_sqrt_of_sq (by positivity); nlinarith
  have h6 : Lam1 C₁ B₁ n * Real.sqrt d ≤ d / 12 := by
    have := mul_le_mul_of_nonneg_right h5 hsd.le
    have hs2 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
    nlinarith
  linarith
lemma reg_E2 (hC : 0 ≤ C₁) (hn : 3 ≤ n) (hd : 3 ≤ d)
    (F5 : 4 * Lam1 C₁ B₁ n ^ 2 * n ≤ d) (N1 : 2 * Lam1 C₁ B₁ n ≤ n) :
    E2v C₁ B₁ n d ≤ 1 / d := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hL1 : 1 ≤ Real.log n := log_ge_one hn
  have hx := logd_le B₁ n d hn1 hd1
  obtain ⟨ha, hb, hL⟩ := lam1_split C₁ B₁ n hC hn
  have hc0 : 0 ≤ C₁ * Real.log n ^ B₁ := by positivity
  have hLam : 0 ≤ Lam1 C₁ B₁ n := by rw [hL]; linarith
  have e : E2v C₁ B₁ n d * d =
      C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n / Real.sqrt d := by
    unfold E2v
    rw [show (d : ℝ) = Real.sqrt d * Real.sqrt d from (Real.mul_self_sqrt hd0.le).symm]
    field_simp
  rw [le_div_iff₀ hd0, e, div_le_one hsd]
  have h1 : C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n ≤
      C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁ * Real.sqrt d /
        (n : ℝ) ^ 2) * Real.sqrt n := by
    apply mul_le_mul_of_nonneg_right _ hsn.le
    exact mul_le_mul_of_nonneg_left hx hc0
  have h2 : C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁ * Real.sqrt d /
        (n : ℝ) ^ 2) * Real.sqrt n =
      C₁ * Real.log n ^ B₁ * (8 * Real.log n) ^ B₁ * Real.sqrt n +
        C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ * (Real.sqrt n / (n : ℝ) ^ 2) *
          Real.sqrt d := by
    field_simp
  have hsnn : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left hn0.le]; nlinarith
  have h3 : C₁ * Real.log n ^ B₁ * (8 * Real.log n) ^ B₁ * Real.sqrt n ≤ Real.sqrt d / 2 := by
    have a : C₁ * Real.log n ^ B₁ * (8 * Real.log n) ^ B₁ ≤ Lam1 C₁ B₁ n := by rw [hL]; linarith
    have b : 2 * Lam1 C₁ B₁ n * Real.sqrt n ≤ Real.sqrt d := by
      apply le_sqrt_of_sq (by positivity)
      rw [mul_pow, Real.sq_sqrt hn0.le]; nlinarith
    have := mul_le_mul_of_nonneg_right a hsn.le
    linarith
  have h4 : C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ * (Real.sqrt n / (n : ℝ) ^ 2) ≤ 1 / 2 := by
    have a : C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ ≤ Lam1 C₁ B₁ n := by rw [hL]; linarith
    have b : Real.sqrt n / (n : ℝ) ^ 2 ≤ 1 / n := by
      rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
    have c : Lam1 C₁ B₁ n * (1 / n) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hn0]; linarith
    have d' : C₁ * Real.log n ^ B₁ * (4 * (B₁ : ℝ)) ^ B₁ * (Real.sqrt n / (n : ℝ) ^ 2) ≤
        Lam1 C₁ B₁ n * (1 / n) :=
      mul_le_mul a b (by positivity) hLam
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 hsd.le
  linarith
lemma reg_gamma (K Q : ℝ) (hK : 0 ≤ K) (hQ1 : 1 ≤ Q) (hn : 3 ≤ n) (hd : 3 ≤ d)
    (F6 : (72000 * Q ^ 4 * (K + 2)) ^ 2 * ((n : ℝ) ^ 2 * Real.log n) ≤ d) :
    24 * (300 * Q ^ 4 * (K + 2) * rr n d) * Real.sqrt n ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd0' : 0 < d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd0'
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hnL : 0 ≤ (n : ℝ) * Real.log n := by
    have := Real.log_natCast_nonneg n; positivity
  have h : 72000 * Q ^ 4 * (K + 2) * (Real.sqrt (n * Real.log n) * Real.sqrt n) ≤
      Real.sqrt d := by
    apply le_sqrt_of_sq (by positivity)
    have e : (72000 * Q ^ 4 * (K + 2) * (Real.sqrt (n * Real.log n) * Real.sqrt n)) ^ 2 =
        (72000 * Q ^ 4 * (K + 2)) ^ 2 * (Real.sqrt (n * Real.log n) ^ 2 * Real.sqrt n ^ 2) := by
      ring
    rw [e, Real.sq_sqrt hnL, Real.sq_sqrt hn0.le]
    have : (n : ℝ) * Real.log n * n = (n : ℝ) ^ 2 * Real.log n := by ring
    rw [this]; exact F6
  rw [rr_eq n d hd0']
  rw [show 24 * (300 * Q ^ 4 * (K + 2) * (10 * Real.sqrt (↑n * Real.log ↑n) / Real.sqrt ↑d)) *
      Real.sqrt n = 72000 * Q ^ 4 * (K + 2) * (Real.sqrt (n * Real.log n) * Real.sqrt n) /
        Real.sqrt d by ring, div_le_one hsd]
  exact h
end Reg
section Clean
variable {K C₁ : ℝ} {B₁ : ℕ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
  {W : Fin n → Fin n → ℝ} {m e f : Fin n → ℝ}
structure Ctx (K C₁ : ℝ) (B₁ : ℕ) (n : ℕ) (p : ℝ) (d : ℕ) (Q : ℝ) : Prop where
  hK : 0 ≤ K
  hC : 0 ≤ C₁
  hn : 3 ≤ n
  hd : 3 ≤ d
  hp0 : 0 < p
  hp1 : p ≤ 1 / 3
  hpsn : 1 ≤ p * Real.sqrt n
  hQ : Q = Real.log n + 3
  hzQ : zp p + 1 ≤ Q
  hrr : 2 * Q * rr n d ≤ 1
  hE1 : Real.sqrt d * E1v C₁ B₁ n d * n ≤ 1 / 6
  hE2 : E2v C₁ B₁ n d ≤ 1 / d
  hg : 24 * (300 * Q ^ 4 * (K + 2) * rr n d) * Real.sqrt n ≤ 1
  F2 : (180 * Q * p * n) ^ 2 ≤ d
lemma Ctx.basic {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) :
    1 ≤ Real.log n ∧ 4 ≤ Q ∧ (0 : ℝ) < n ∧ (1 : ℝ) ≤ n ∧ (0 : ℝ) < d ∧ 0 < Real.sqrt d ∧
      1 ≤ (n : ℝ) * Real.log n ∧ 0 ≤ E1v C₁ B₁ n d ∧ E1v C₁ B₁ n d ≤ 1 / Real.sqrt d ∧
      rr n d ≤ 1 ∧ 300 * Q ^ 4 * (K + 2) * rr n d ≤ p ∧ 0 ≤ rr n d := by
  have hL1 := log_ge_one c.hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := c.hn; omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := c.hn; omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by have := c.hd; omega)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hQ4 : 4 ≤ Q := by rw [c.hQ]; linarith
  have hE10 : 0 ≤ E1v C₁ B₁ n d := by
    unfold E1v
    have := Real.log_natCast_nonneg n
    have := Real.log_natCast_nonneg d
    have := c.hC
    positivity
  have hr0 := rr_nonneg n d
  have hsn1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn1
  refine ⟨hL1, hQ4, hn0, hn1, hd0, hsd, by nlinarith, hE10, ?_, ?_, ?_, hr0⟩
  · rw [le_div_iff₀ hsd]
    have := c.hE1
    have : Real.sqrt d * E1v C₁ B₁ n d * 1 ≤ Real.sqrt d * E1v C₁ B₁ n d * n :=
      mul_le_mul_of_nonneg_left hn1 (by positivity)
    nlinarith
  · have := c.hrr; nlinarith
  · have hg := c.hg
    have h1 : 300 * Q ^ 4 * (K + 2) * rr n d ≤ 1 / 24 := by
      have : 0 ≤ 300 * Q ^ 4 * (K + 2) * rr n d := by have := c.hK; positivity
      nlinarith
    have := c.hpsn
    have h2 : 24 * (300 * Q ^ 4 * (K + 2) * rr n d) * Real.sqrt n ≤ 24 * p * Real.sqrt n := by
      linarith
    have h3 : 24 * (300 * Q ^ 4 * (K + 2) * rr n d) ≤ 24 * p :=
      le_of_mul_le_mul_right (by linarith) (by linarith : 0 < Real.sqrt n)
    linarith
lemma Ctx.hG {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) (hyp : RbtHyp K C₁ B₁ p d H v W m e f) :
    ∀ i j, v < i → v < j → i ≠ j →
      |Gm p d H v W i j - lam p H i j| ≤ 300 * Q ^ 4 * (K + 2) * rr n d := by
  obtain ⟨hL1, hQ4, hn0, hn1, hd0, hsd, hnL, hE10, hE1', hr1, hγp, hr0⟩ := c.basic
  intro i j hi hj hij
  exact Gm_sub c.hK c.hp0 c.hp1 hyp.1 hyp.2.2.1 Q c.hzQ hr1 hnL
    (by have := c.hd; omega) i j hi hj hij
lemma cl_Ab {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (i : Fin n) :
    |∑ j, rbtM p d H v W i j * m j| ≤ 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n)) := by
  obtain ⟨hL1, hQ4, hn0, hn1, hd0, hsd, hnL, hE10, hE1', hr1, hγp, hr0⟩ := c.basic
  have hd' : 0 < d := by have := c.hd; omega
  have hγ0 : 0 ≤ 300 * Q ^ 4 * (K + 2) * rr n d := by have := c.hK; positivity
  have h1 := Mm_bound c.hK c.hp0 c.hp1 Q c.hzQ hyp c.hC hnL hd' _ hγ0 (c.hG hyp) i
  rw [rho_eq n d hd'] at h1
  refine le_trans h1 ?_
  exact rbg_ab Q K p n (Real.log n) d (rr n d) (E1v C₁ B₁ n d) (by linarith) c.hK c.hp0 hn1 hL1 hd0
    (rr_eq n d hd') c.hrr c.hE1 hE10 c.hg c.F2 c.hpsn
lemma cl_Mb {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) (hyp : RbtHyp K C₁ B₁ p d H v W m e f) :
    ∑ i, ∑ j, rbtM p d H v W i j ^ 2 ≤ Q ^ 2 * (K + 1) * d * ((n : ℝ) ^ 2 * p) := by
  obtain ⟨hL1, hQ4, hn0, hn1, hd0, hsd, hnL, hE10, hE1', hr1, hγp, hr0⟩ := c.basic
  have hK := c.hK
  have hp0 := c.hp0
  have hγ0 : 0 ≤ 300 * Q ^ 4 * (K + 2) * rr n d := by positivity
  have h1 := MM_sum c.hK c.hp0 c.hp1 Q c.hzQ hyp.1 _ hγ0 (c.hG hyp)
  refine le_trans h1 ?_
  have hγ2 : (300 * Q ^ 4 * (K + 2) * rr n d) ^ 2 ≤ p := by
    have hp1 : p ≤ 1 := by linarith [c.hp1]
    have : (300 * Q ^ 4 * (K + 2) * rr n d) ^ 2 ≤ p * p := by
      rw [sq]; exact mul_le_mul hγp hγp hγ0 hp0.le
    nlinarith
  have hd0' : (0 : ℝ) ≤ d := hd0.le
  have e : (d : ℝ) / 2 * (Q * (n * (2 * Q * (K * p * n))) + (n : ℝ) ^ 2 *
      (300 * Q ^ 4 * (K + 2) * rr n d) ^ 2) ≤
      (d : ℝ) / 2 * (Q * (n * (2 * Q * (K * p * n))) + (n : ℝ) ^ 2 * p) := by
    gcongr
  refine le_trans e ?_
  have : (d : ℝ) / 2 * (Q * (n * (2 * Q * (K * p * n))) + (n : ℝ) ^ 2 * p) =
      (d : ℝ) * ((n : ℝ) ^ 2 * p) * (Q ^ 2 * K + 1 / 2) := by ring
  rw [this]
  have h2 : Q ^ 2 * K + 1 / 2 ≤ Q ^ 2 * (K + 1) := by nlinarith
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (d : ℝ) * ((n : ℝ) ^ 2 * p) by positivity)
  linarith
lemma cl_Eb {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (i : Fin n) :
    |e i| ≤ 2 * Q ^ 2 / d := by
  obtain ⟨hL1, hQ4, hn0, hn1, hd0, hsd, hnL, hE10, hE1', hr1, hγp, hr0⟩ := c.basic
  have h := e_abs c.hp0 c.hp1 Q c.hzQ hyp c.hC i
  have h2 := c.hE2
  have : (1 + Q * Q) / d + 1 / d ≤ 2 * Q ^ 2 / d := by
    rw [← add_div, div_le_div_iff_of_pos_right hd0]; nlinarith
  linarith
lemma cl_Sb {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (i : Fin n) :
    |e i - m i ^ 2| ≤ 11 * Q ^ 2 / d := by
  obtain ⟨hL1, hQ4, hn0, hn1, hd0, hsd, hnL, hE10, hE1', hr1, hγp, hr0⟩ := c.basic
  have hd' : 0 < d := by have := c.hd; omega
  have he := e_abs c.hp0 c.hp1 Q c.hzQ hyp c.hC i
  have hm := m_abs c.hp0 c.hp1 Q c.hzQ hyp c.hC i
  have hl := abs_lam_le p c.hp0 c.hp1 H v i
  rw [rho_eq n d hd'] at hm
  have hρ : 2 * Q * (rr n d / Real.sqrt d) ≤ 1 / Real.sqrt d := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hsd]; exact c.hrr
  have hm2 : |m i| ≤ 3 * Q / Real.sqrt d := by
    have a : |lam p H v i| * (1 / Real.sqrt d + 2 * Q * (rr n d / Real.sqrt d)) ≤
        Q * (2 / Real.sqrt d) := by
      apply mul_le_mul (by linarith [c.hzQ]) _ (by positivity) (by linarith)
      have : 1 / Real.sqrt d + 1 / Real.sqrt d = 2 / Real.sqrt d := by ring
      linarith
    have b : 1 / Real.sqrt d ≤ Q / Real.sqrt d := div_le_div_of_nonneg_right (by linarith) hsd.le
    have : Q * (2 / Real.sqrt d) + Q / Real.sqrt d = 3 * Q / Real.sqrt d := by ring
    linarith
  have hm3 : m i ^ 2 ≤ 9 * Q ^ 2 / d := by
    have := sq_le_of_abs hm2
    rw [div_pow, Real.sq_sqrt hd0.le] at this
    have e : (3 * Q) ^ 2 / (d : ℝ) = 9 * Q ^ 2 / d := by ring
    linarith
  have heb := cl_Eb c hyp i
  calc |e i - m i ^ 2| ≤ |e i| + |m i ^ 2| := abs_sub _ _
    _ ≤ 2 * Q ^ 2 / d + 9 * Q ^ 2 / d := by
        rw [abs_of_nonneg (sq_nonneg (m i))]; linarith
    _ = 11 * Q ^ 2 / d := by ring
lemma cl_kap {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (i j : Fin n) :
    0 ≤ rbtKap p d H v W i j ∧
      rbtKap p d H v W i j ≤ d / 2 * (2 * Q * |lam p H i j| + p) := by
  obtain ⟨hL1, hQ4, hn0, hn1, hd0, hsd, hnL, hE10, hE1', hr1, hγp, hr0⟩ := c.basic
  obtain ⟨h0, h1⟩ := kap_bound c.hp0 c.hp1 hyp.2.2.1 Q c.hzQ hr1 i j (H := H)
  refine ⟨h0, le_trans h1 ?_⟩
  have hc3 : 10 * (2 * Q + 1) ^ 3 * rr n d ≤ p := by
    have a : 10 * (2 * Q + 1) ^ 3 ≤ 300 * Q ^ 4 * (K + 2) := by
      have b : (2 * Q + 1) ^ 3 ≤ (3 * Q) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have hK := c.hK
      have : 270 * Q ^ 3 ≤ 300 * Q ^ 4 * (K + 2) := by
        have : Q ^ 3 ≤ Q ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith [pow_pos (show (0:ℝ) < Q by linarith) 4]
      nlinarith
    have := mul_le_mul_of_nonneg_right a hr0
    linarith
  gcongr
end Clean
section Clean2
variable {K C₁ : ℝ} {B₁ : ℕ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
  {W : Fin n → Fin n → ℝ} {m e f : Fin n → ℝ}
lemma cl_sumkap {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) (hyp : RbtHyp K C₁ B₁ p d H v W m e f) :
    ∑ i, ∑ j, rbtKap p d H v W i j ≤ 3 * Q ^ 2 * (K + 1) * d * ((n : ℝ) ^ 2 * p) := by
  obtain ⟨hL1, hQ4, hn0, hn1, hd0, hsd, hnL, hE10, hE1', hr1, hγp, hr0⟩ := c.basic
  have hK := c.hK
  have hp0 := c.hp0
  have hs := sumsum_abs_lam c.hK c.hp0 c.hp1 Q c.hzQ hyp.1
  calc ∑ i, ∑ j, rbtKap p d H v W i j ≤ ∑ i, ∑ j, (d / 2 * (2 * Q)) * |lam p H i j| +
        ∑ _i : Fin n, ∑ _j : Fin n, d / 2 * p := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have := (cl_kap c hyp i j).2
        linarith
    _ = (d / 2 * (2 * Q)) * ∑ i, ∑ j, |lam p H i j| + n * (n * (d / 2 * p)) := by
        simp [Finset.mul_sum]
    _ ≤ (d / 2 * (2 * Q)) * (n * (2 * Q * (K * p * n))) + n * (n * (d / 2 * p)) := by
        gcongr
    _ = d * ((n : ℝ) ^ 2 * p) * (2 * Q ^ 2 * K + 1 / 2) := by ring
    _ ≤ d * ((n : ℝ) ^ 2 * p) * (3 * Q ^ 2 * (K + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = _ := by ring
lemma cl_VY {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) (hyp : RbtHyp K C₁ B₁ p d H v W m e f) :
    qfVarY (rbtKap p d H v W) e f ≤
      n * (C₁ * Real.log n ^ B₁ / (d : ℝ) ^ 2 *
        (2 * Q ^ 2 / d * (5 * Q ^ 2 * (K + 1) * d * (n * p))) ^ 2) +
      (C₁ * Real.log n ^ B₁ / (d : ℝ) ^ 2) ^ 2 *
        (18 * Q ^ 4 * (K + 1) * (d : ℝ) ^ 2 * ((n : ℝ) ^ 2 * p)) := by
  obtain ⟨hL1, hQ4, hn0, hn1, hd0, hsd, hnL, hE10, hE1', hr1, hγp, hr0⟩ := c.basic
  have hK := c.hK
  have hp0 := c.hp0
  have hp1 : p ≤ 1 := by linarith [c.hp1]
  have hC := c.hC
  have hs := sumsum_abs_lam c.hK c.hp0 c.hp1 Q c.hzQ hyp.1
  have hk := kap_le p c.hp0 c.hp1
  have hz := rbf52_zp p c.hp0 c.hp1
  have hkQ : kap p ≤ 2 * Q := by linarith [hz.1, c.hzQ]
  apply qfVarY_le _ e f (fun i j => (d : ℝ) * (2 * Q * |lam p H i j| + p)) _ _
    (by positivity) (by positivity) (fun i j => (cl_kap c hyp i j).1)
  · intro i j
    have a := (cl_kap c hyp i j).2
    have b := (cl_kap c hyp j i).2
    rw [lam_symm p H j i] at b
    linarith
  · exact fun i => cl_Eb c hyp i
  · intro i
    by_cases hi : v < i
    · exact hyp.2.2.2.2.2.2 i hi
    · rw [(hyp.2.2.2.1 i hi).2.2]; exact ⟨le_refl 0, by positivity⟩
  · intro i
    have hr := le_trans (sum_abs_lam c.hK c.hp0 (by linarith [c.hp1]) hyp.1 i)
      (mul_le_mul_of_nonneg_right hkQ (by positivity))
    calc ∑ j, (d : ℝ) * (2 * Q * |lam p H i j| + p) =
        (d : ℝ) * (2 * Q) * ∑ j, |lam p H i j| + n * ((d : ℝ) * p) := by
          have : ∑ j, (d : ℝ) * (2 * Q * |lam p H i j| + p) =
              ∑ j, ((d : ℝ) * (2 * Q)) * |lam p H i j| + ∑ _j : Fin n, (d : ℝ) * p := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_; ring
          rw [this]; simp [Finset.mul_sum]
      _ ≤ (d : ℝ) * (2 * Q) * (2 * Q * (K * p * n)) + n * ((d : ℝ) * p) := by gcongr
      _ = d * (n * p) * (4 * Q ^ 2 * K + 1) := by ring
      _ ≤ d * (n * p) * (5 * Q ^ 2 * (K + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
      _ = _ := by ring
  · have hpt : ∀ i j, ((d : ℝ) * (2 * Q * |lam p H i j| + p)) ^ 2 ≤
        ((d : ℝ) ^ 2 * (8 * Q ^ 3)) * |lam p H i j| + (d : ℝ) ^ 2 * (2 * p) := by
      intro i j
      have hl := abs_lam_le p c.hp0 c.hp1 H i j
      have hl0 := abs_nonneg (lam p H i j)
      have h1 : (2 * Q * |lam p H i j| + p) ^ 2 ≤ 8 * Q ^ 3 * |lam p H i j| + 2 * p := by
        have a : |lam p H i j| ^ 2 ≤ Q * |lam p H i j| := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [c.hzQ]) hl0
        have b : p ^ 2 ≤ p := by nlinarith
        have c1 : (2 * Q * |lam p H i j| + p) ^ 2 ≤ 2 * (4 * Q ^ 2 * |lam p H i j| ^ 2) + 2 * p ^ 2 := by
          nlinarith [sq_nonneg (2 * Q * |lam p H i j| - p)]
        have c2 : 4 * Q ^ 2 * |lam p H i j| ^ 2 ≤ 4 * Q ^ 2 * (Q * |lam p H i j|) :=
          mul_le_mul_of_nonneg_left a (by positivity)
        have c3 : 4 * Q ^ 2 * (Q * |lam p H i j|) = 4 * Q ^ 3 * |lam p H i j| := by ring
        linarith
      have : ((d : ℝ) * (2 * Q * |lam p H i j| + p)) ^ 2 =
          (d : ℝ) ^ 2 * (2 * Q * |lam p H i j| + p) ^ 2 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (d : ℝ) ^ 2 by positivity)
      linarith
    calc ∑ i, ∑ j, ((d : ℝ) * (2 * Q * |lam p H i j| + p)) ^ 2
        ≤ ∑ i, ∑ j, (((d : ℝ) ^ 2 * (8 * Q ^ 3)) * |lam p H i j| + (d : ℝ) ^ 2 * (2 * p)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = ((d : ℝ) ^ 2 * (8 * Q ^ 3)) * ∑ i, ∑ j, |lam p H i j| +
            ∑ _i : Fin n, ∑ _j : Fin n, (d : ℝ) ^ 2 * (2 * p) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ((d : ℝ) ^ 2 * (8 * Q ^ 3)) * ∑ i, ∑ j, |lam p H i j| +
            n * (n * ((d : ℝ) ^ 2 * (2 * p))) := by simp
      _ ≤ ((d : ℝ) ^ 2 * (8 * Q ^ 3)) * (n * (2 * Q * (K * p * n))) +
            n * (n * ((d : ℝ) ^ 2 * (2 * p))) := by gcongr
      _ = (d : ℝ) ^ 2 * ((n : ℝ) ^ 2 * p) * (16 * Q ^ 4 * K + 2) := by ring
      _ ≤ (d : ℝ) ^ 2 * ((n : ℝ) ^ 2 * p) * (18 * Q ^ 4 * (K + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : 1 ≤ Q ^ 4 := one_le_pow₀ (by linarith)
          nlinarith
      _ = _ := by ring
end Clean2
lemma rbtB_sq (d : ℕ) (hd : 0 < d) : rbtB d ^ 2 = 100 * (Real.log d / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have : 0 ≤ Real.log d / d := div_nonneg (Real.log_natCast_nonneg d) hd0.le
  unfold rbtB; rw [mul_pow, Real.sq_sqrt this]; norm_num
lemma rbtB_nonneg (d : ℕ) : 0 ≤ rbtB d := by unfold rbtB; positivity
section F3b
variable {K C₁ : ℝ} {B₁ : ℕ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
  {W : Fin n → Fin n → ℝ} {m e f : Fin n → ℝ}
lemma f3_HV {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) (hyp : RbtHyp K C₁ B₁ p d H v W m e f) :
    4 * qfHalfVar (rbtM p d H v W) m e ≤
      836 * Q ^ 6 * (K + 2) ^ 2 * Real.log n * ((n : ℝ) ^ 2 * p / d) := by
  obtain ⟨hL1, hQ4, hn0, hn1, hd0, hsd, hnL, hE10, hE1', hr1, hγp, hr0⟩ := c.basic
  have hK := c.hK
  have hp0 := c.hp0
  have hp1 : p ≤ 1 := by linarith [c.hp1]
  have h := qfHalfVar_le (rbtM p d H v W) m e (11 * Q ^ 2 / d)
    (2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n)))
    (Q ^ 2 * (K + 1) * d * ((n : ℝ) ^ 2 * p)) (by positivity) (cl_Sb c hyp) (cl_Ab c hyp)
    (cl_Mb c hyp)
  have hsq : Real.sqrt (n * Real.log n) ^ 2 = n * Real.log n := Real.sq_sqrt (by positivity)
  have e : 2 * (n * (11 * Q ^ 2 / d * (2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n))) ^ 2)) +
      (11 * Q ^ 2 / d) ^ 2 * (Q ^ 2 * (K + 1) * d * ((n : ℝ) ^ 2 * p)) =
      (88 * Q ^ 6 * (K + 2) ^ 2 * Real.log n * p + 121 * Q ^ 6 * (K + 1)) * ((n : ℝ) ^ 2 * p / d) := by
    rw [show (2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n))) ^ 2 =
      4 * Q ^ 4 * (K + 2) ^ 2 * p ^ 2 * Real.sqrt (n * Real.log n) ^ 2 by ring, hsq]
    field_simp; ring
  rw [e] at h
  have hX : 0 ≤ (n : ℝ) ^ 2 * p / d := by positivity
  have h2 : 4 * (88 * Q ^ 6 * (K + 2) ^ 2 * Real.log n * p + 121 * Q ^ 6 * (K + 1)) ≤
      836 * Q ^ 6 * (K + 2) ^ 2 * Real.log n := by
    have a : Q ^ 6 * (K + 2) ^ 2 * Real.log n * p ≤ Q ^ 6 * (K + 2) ^ 2 * Real.log n := by
      have := mul_le_mul_of_nonneg_left hp1 (show 0 ≤ Q ^ 6 * (K + 2) ^ 2 * Real.log n by positivity)
      linarith
    have b : Q ^ 6 * (K + 1) ≤ Q ^ 6 * (K + 2) ^ 2 * Real.log n := by
      have : K + 1 ≤ (K + 2) ^ 2 * Real.log n := by nlinarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ Q ^ 6 by positivity)
      linarith
    nlinarith
  have := mul_le_mul_of_nonneg_right h2 hX
  linarith
lemma f3_D2 {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) (hyp : RbtHyp K C₁ B₁ p d H v W m e f) :
    0 ≤ qfDelta2 (rbtM p d H v W) m (rbtB d) ∧
    qfDelta2 (rbtM p d H v W) m (rbtB d) ≤
      20400 * Q ^ 4 * (K + 2) ^ 2 * Real.log n * Real.log d ^ 2 * ((n : ℝ) ^ 2 * p / d) := by
  obtain ⟨hL1, hQ4, hn0, hn1, hd0, hsd, hnL, hE10, hE1', hr1, hγp, hr0⟩ := c.basic
  have hK := c.hK
  have hp0 := c.hp0
  have hp1 : p ≤ 1 := by linarith [c.hp1]
  have hd3 := c.hd
  have hLd1 : 1 ≤ Real.log d := by
    rw [Real.le_log_iff_exp_le hd0]
    have := Real.exp_one_lt_d9
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    linarith
  constructor
  · unfold qfDelta2
    have : 0 ≤ rbtB d := rbtB_nonneg d
    positivity
  have h := qfDelta2_le (rbtM p d H v W) m (rbtB d)
    (2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n)))
    (Q ^ 2 * (K + 1) * d * ((n : ℝ) ^ 2 * p)) (cl_Ab c hyp) (cl_Mb c hyp)
  have hb2 := rbtB_sq d (by omega)
  have hb4 : rbtB d ^ 4 = (100 * (Real.log d / d)) ^ 2 := by rw [← hb2]; ring
  rw [hb4, hb2] at h
  have hsq : Real.sqrt (n * Real.log n) ^ 2 = n * Real.log n := Real.sq_sqrt (by positivity)
  have e : (100 * (Real.log d / d)) ^ 2 * (Q ^ 2 * (K + 1) * d * ((n : ℝ) ^ 2 * p)) +
      100 * (Real.log d / d) * (n * (2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n))) ^ 2) =
      (10000 * Real.log d ^ 2 * Q ^ 2 * (K + 1) + 400 * Real.log d * Q ^ 4 * (K + 2) ^ 2 *
        Real.log n * p) * ((n : ℝ) ^ 2 * p / d) := by
    rw [show (2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n))) ^ 2 =
      4 * Q ^ 4 * (K + 2) ^ 2 * p ^ 2 * Real.sqrt (n * Real.log n) ^ 2 by ring, hsq]
    field_simp; ring
  rw [e] at h
  refine le_trans h ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have a : 10000 * Real.log d ^ 2 * Q ^ 2 * (K + 1) ≤ 10000 * Q ^ 4 * (K + 2) ^ 2 *
      Real.log n * Real.log d ^ 2 := by
    have b : Q ^ 2 * (K + 1) ≤ Q ^ 4 * (K + 2) ^ 2 * Real.log n := by
      have q1 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have q2 : K + 1 ≤ (K + 2) ^ 2 * Real.log n := by nlinarith
      calc Q ^ 2 * (K + 1) ≤ Q ^ 4 * ((K + 2) ^ 2 * Real.log n) :=
            mul_le_mul q1 q2 (by linarith) (by positivity)
        _ = _ := by ring
    have c1 : 10000 * Real.log d ^ 2 * (Q ^ 2 * (K + 1)) ≤
        10000 * Real.log d ^ 2 * (Q ^ 4 * (K + 2) ^ 2 * Real.log n) :=
      mul_le_mul_of_nonneg_left b (by positivity)
    linarith
  have b : 400 * Real.log d * Q ^ 4 * (K + 2) ^ 2 * Real.log n * p ≤
      400 * Q ^ 4 * (K + 2) ^ 2 * Real.log n * Real.log d ^ 2 := by
    have : Real.log d * p ≤ Real.log d ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 400 * Q ^ 4 * (K + 2) ^ 2 * Real.log n by positivity)
    linarith
  have : 0 ≤ Q ^ 4 * (K + 2) ^ 2 * Real.log n * Real.log d ^ 2 := by positivity
  linarith
lemma f3_VY {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) (hyp : RbtHyp K C₁ B₁ p d H v W m e f) :
    Real.sqrt (qfVarY (rbtKap p d H v W) e f) ≤
      10 * Q ^ 4 * (K + 1) * (1 + C₁ * Real.log n ^ B₁) * (n * Real.sqrt n * Real.sqrt p / d) := by
  obtain ⟨hL1, hQ4, hn0, hn1, hd0, hsd, hnL, hE10, hE1', hr1, hγp, hr0⟩ := c.basic
  have hK := c.hK
  have hp0 := c.hp0
  have hp1 : p ≤ 1 := by linarith [c.hp1]
  have hC := c.hC
  have h := cl_VY c hyp
  set x := C₁ * Real.log n ^ B₁ with hx
  have hx0 : 0 ≤ x := by positivity
  have hZ : 0 ≤ 10 * Q ^ 4 * (K + 1) * (1 + x) * (n * Real.sqrt n * Real.sqrt p / d) := by
    positivity
  rw [← Real.sqrt_sq hZ]
  apply Real.sqrt_le_sqrt
  have e0 : (n : ℝ) * (x / (d : ℝ) ^ 2 * (2 * Q ^ 2 / d * (5 * Q ^ 2 * (K + 1) * d * (n * p))) ^ 2) +
      (x / (d : ℝ) ^ 2) ^ 2 * (18 * Q ^ 4 * (K + 1) * (d : ℝ) ^ 2 * ((n : ℝ) ^ 2 * p)) =
      (x * (100 * Q ^ 8 * (K + 1) ^ 2 * (n : ℝ) ^ 3 * p ^ 2) +
        x ^ 2 * (18 * Q ^ 4 * (K + 1) * (n : ℝ) ^ 2 * p)) / (d : ℝ) ^ 2 := by
    field_simp; ring
  rw [e0] at h
  refine le_trans h ?_
  · have hsn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
    have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
    have e : (10 * Q ^ 4 * (K + 1) * (1 + x) * (n * Real.sqrt n * Real.sqrt p / d)) ^ 2 =
        100 * Q ^ 8 * (K + 1) ^ 2 * (1 + x) ^ 2 * ((n : ℝ) ^ 3 * p) / (d : ℝ) ^ 2 := by
      have e1 : ((n : ℝ) * Real.sqrt n * Real.sqrt p) ^ 2 = (n : ℝ) ^ 3 * p := by
        rw [show ((n : ℝ) * Real.sqrt n * Real.sqrt p) ^ 2 =
          (n : ℝ) ^ 2 * Real.sqrt n ^ 2 * Real.sqrt p ^ 2 by ring, hsn, hsp]; ring
      calc (10 * Q ^ 4 * (K + 1) * (1 + x) * (n * Real.sqrt n * Real.sqrt p / d)) ^ 2
          = (10 * Q ^ 4 * (K + 1) * (1 + x)) ^ 2 * (((n : ℝ) * Real.sqrt n * Real.sqrt p) ^ 2 /
              (d : ℝ) ^ 2) := by ring
        _ = _ := by rw [e1]; ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have q1 : Q ^ 4 ≤ Q ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have k1 : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
    have n1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
    have a : x * (100 * Q ^ 8 * (K + 1) ^ 2 * (n : ℝ) ^ 3 * p ^ 2) ≤
        x * (100 * Q ^ 8 * (K + 1) ^ 2 * ((n : ℝ) ^ 3 * p)) := by
      apply mul_le_mul_of_nonneg_left _ hx0
      have : p ^ 2 ≤ p := by nlinarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 100 * Q ^ 8 * (K + 1) ^ 2 * (n : ℝ) ^ 3 by positivity)
      linarith
    have b : x ^ 2 * (18 * Q ^ 4 * (K + 1) * (n : ℝ) ^ 2 * p) ≤
        x ^ 2 * (100 * Q ^ 8 * (K + 1) ^ 2 * ((n : ℝ) ^ 3 * p)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have t1 : 18 * Q ^ 4 * (K + 1) ≤ 100 * Q ^ 8 * (K + 1) ^ 2 := by
        have := mul_le_mul q1 k1 (by linarith) (by positivity)
        have : 0 ≤ Q ^ 4 * (K + 1) := by positivity
        linarith
      have t2 := mul_le_mul t1 n1 (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_right t2 hp0.le
      linarith
    have : (1 + x) ^ 2 = 1 + 2 * x + x ^ 2 := by ring
    rw [this]
    have hY : 0 ≤ 100 * Q ^ 8 * (K + 1) ^ 2 * ((n : ℝ) ^ 3 * p) := by positivity
    have := mul_nonneg hx0 hY
    linarith
lemma f3_kap {Q : ℝ} (c : Ctx K C₁ B₁ n p d Q) (hyp : RbtHyp K C₁ B₁ p d H v W m e f) :
    0 ≤ rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j ∧
    rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j ≤
      30000 * Q ^ 2 * (K + 1) * Real.log d ^ 2 * ((n : ℝ) ^ 2 * p / d) := by
  obtain ⟨hL1, hQ4, hn0, hn1, hd0, hsd, hnL, hE10, hE1', hr1, hγp, hr0⟩ := c.basic
  have hs0 : 0 ≤ ∑ i, ∑ j, rbtKap p d H v W i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (cl_kap c hyp i j).1
  have hb2 := rbtB_sq d (by have := c.hd; omega)
  have hb4 : rbtB d ^ 4 = (100 * (Real.log d / d)) ^ 2 := by rw [← hb2]; ring
  refine ⟨by positivity, ?_⟩
  rw [hb4]
  have h := cl_sumkap c hyp
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ (100 * (Real.log d / d)) ^ 2 by positivity)
  refine le_trans this (le_of_eq ?_)
  field_simp; ring
end F3b
lemma Q_pow_le (L Q : ℝ) (hQ0 : 0 ≤ Q) (hQL : Q ≤ 4 * L) (j : ℕ) : Q ^ j ≤ 4 ^ j * L ^ j := by
  rw [← mul_pow]; exact pow_le_pow_left₀ hQ0 hQL j
lemma lam1_le (C₁ : ℝ) (B₁ n : ℕ) (hC : 0 ≤ C₁) (hn : 3 ≤ n) :
    0 ≤ Lam1 C₁ B₁ n ∧
      Lam1 C₁ B₁ n ≤ C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) * Real.log n ^ (2 * B₁) := by
  have hL1 : 1 ≤ Real.log n := log_ge_one hn
  have hLB : 1 ≤ Real.log n ^ B₁ := one_le_pow₀ hL1
  refine ⟨by unfold Lam1; positivity, ?_⟩
  unfold Lam1
  have h4 : (4 * (B₁ : ℝ)) ^ B₁ ≤ (4 * (B₁ : ℝ)) ^ B₁ * Real.log n ^ B₁ := by
    have : 0 ≤ (4 * (B₁ : ℝ)) ^ B₁ := by positivity
    nlinarith
  have e : C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) * Real.log n ^ (2 * B₁) =
      C₁ * Real.log n ^ B₁ * (8 ^ B₁ * Real.log n ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁ * Real.log n ^ B₁) := by
    rw [two_mul, pow_add]; ring
  rw [e, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
lemma mk_ctx (K C₁ : ℝ) (B₁ n : ℕ) (p : ℝ) (d : ℕ) (hK : 0 ≤ K) (hC : 0 ≤ C₁) (hn : 3 ≤ n)
    (hd : 3 ≤ d) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (hnp : 1 ≤ (n : ℝ) * p)
    (hpsn : 1 ≤ p * Real.sqrt n)
    (H1 : 6400 * Real.log n ^ 3 * (n : ℝ) ^ 2 ≤ d)
    (H2 : 518400 * Real.log n ^ 2 * ((n : ℝ) ^ 2 * p) ≤ d)
    (H3 : 12 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) * Real.log n ^ (2 * B₁) * (n : ℝ) ^ 2 ≤ d)
    (H4 : 144 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 * Real.log n ^ (4 * B₁) * (n : ℝ) ^ 2 ≤ d)
    (H5 : 4 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 * Real.log n ^ (4 * B₁) * (n : ℝ) ^ 2 ≤ d)
    (H6 : 72000 ^ 2 * 65536 * (K + 2) ^ 2 * Real.log n ^ 9 * (n : ℝ) ^ 2 ≤ d)
    (HN : 2 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) * Real.log n ^ (2 * B₁) ≤ n) :
    Ctx K C₁ B₁ n p d (Real.log n + 3) := by
  have hL1 : 1 ≤ Real.log n := log_ge_one hn
  have hL0 : 0 ≤ Real.log n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hQ1 : (1 : ℝ) ≤ Real.log n + 3 := by linarith
  have hQ0 : (0 : ℝ) ≤ Real.log n + 3 := by linarith
  have hQL : Real.log n + 3 ≤ 4 * Real.log n := by linarith
  obtain ⟨hl0, hl⟩ := lam1_le C₁ B₁ n hC hn
  have hc0 : 0 ≤ C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) := by positivity
  have hL2 : Real.log n ^ (4 * B₁) = (Real.log n ^ (2 * B₁)) ^ 2 := by
    rw [← pow_mul]; ring_nf
  have hl2 : Lam1 C₁ B₁ n ^ 2 ≤
      (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 * Real.log n ^ (4 * B₁) := by
    rw [hL2, ← mul_pow]; exact pow_le_pow_left₀ hl0 hl 2
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hl2' : 0 ≤ Lam1 C₁ B₁ n ^ 2 := sq_nonneg _
  refine ⟨hK, hC, hn, hd, hp0, hp1, hpsn, rfl, zp_le_Q n p hp0 hp1 hnp, ?_, ?_, ?_, ?_, ?_⟩
  · apply reg_rr n d _ hn hd hQ1
    have hq := Q_pow_le _ _ hQ0 hQL 2
    have a : (Real.log n + 3) ^ 2 * Real.log n ≤ 16 * Real.log n ^ 3 := by
      have := mul_le_mul_of_nonneg_right hq hL0
      have e : (4 : ℝ) ^ 2 * Real.log n ^ 2 * Real.log n = 16 * Real.log n ^ 3 := by ring
      linarith
    have b : 400 * (Real.log n + 3) ^ 2 * (n * Real.log n) =
        400 * ((Real.log n + 3) ^ 2 * Real.log n) * n := by ring
    have c := mul_le_mul_of_nonneg_right a (show (0 : ℝ) ≤ 400 * n by positivity)
    have c2 := mul_le_mul_of_nonneg_left hnn (show (0 : ℝ) ≤ 6400 * Real.log n ^ 3 by positivity)
    nlinarith
  · apply reg_E1 C₁ B₁ n d hC hn hd
    · have := mul_le_mul_of_nonneg_right hl (show (0 : ℝ) ≤ 12 * (n : ℝ) ^ 2 by positivity)
      nlinarith
    · have a := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ 144 by norm_num)
      have b : 0 ≤ 144 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 * Real.log n ^ (4 * B₁) := by
        positivity
      nlinarith
  · apply reg_E2 C₁ B₁ n d hC hn hd
    · have a := mul_le_mul_of_nonneg_right hl2 (show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity)
      have b : 0 ≤ 4 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 * Real.log n ^ (4 * B₁) := by
        positivity
      have c := mul_le_mul_of_nonneg_left hnn b
      nlinarith
    · linarith
  · apply reg_gamma n d K _ hK hQ1 hn hd
    have hq := Q_pow_le _ _ hQ0 hQL 8
    have e : (72000 * (Real.log n + 3) ^ 4 * (K + 2)) ^ 2 * ((n : ℝ) ^ 2 * Real.log n) =
        72000 ^ 2 * (K + 2) ^ 2 * ((n : ℝ) ^ 2 * Real.log n) * (Real.log n + 3) ^ 8 := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hq
      (show (0 : ℝ) ≤ 72000 ^ 2 * (K + 2) ^ 2 * ((n : ℝ) ^ 2 * Real.log n) by positivity)
    have e2 : 72000 ^ 2 * (K + 2) ^ 2 * ((n : ℝ) ^ 2 * Real.log n) * (4 ^ 8 * Real.log n ^ 8) =
        72000 ^ 2 * 65536 * (K + 2) ^ 2 * Real.log n ^ 9 * (n : ℝ) ^ 2 := by ring
    linarith
  · have hq := Q_pow_le _ _ hQ0 hQL 2
    have hpp : p ^ 2 ≤ p := by rw [sq]; exact mul_le_of_le_one_left hp0.le (by linarith)
    have e : (180 * (Real.log n + 3) * p * n) ^ 2 =
        32400 * ((Real.log n + 3) ^ 2 * (p ^ 2 * (n : ℝ) ^ 2)) := by ring
    rw [e]
    have a : (Real.log n + 3) ^ 2 * (p ^ 2 * (n : ℝ) ^ 2) ≤
        (4 ^ 2 * Real.log n ^ 2) * (p * (n : ℝ) ^ 2) :=
      mul_le_mul hq (mul_le_mul_of_nonneg_right hpp (by positivity)) (by positivity) (by positivity)
    have e2 : 32400 * ((4 ^ 2 * Real.log n ^ 2) * (p * (n : ℝ) ^ 2)) =
        518400 * Real.log n ^ 2 * ((n : ℝ) ^ 2 * p) := by ring
    linarith

theorem est_main (K C₁ : ℝ) (B₁ n : ℕ) (p : ℝ) (d : ℕ) (hK : 0 ≤ K) (hC : 0 ≤ C₁)
    (hn : 3 ≤ n) (hd : 3 ≤ d) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (hnp : 1 ≤ (n : ℝ) * p)
    (hpsn : 1 ≤ p * Real.sqrt n)
    (H1 : 6400 * Real.log n ^ 3 * (n : ℝ) ^ 2 ≤ d)
    (H2 : 518400 * Real.log n ^ 2 * ((n : ℝ) ^ 2 * p) ≤ d)
    (H3 : 12 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) * Real.log n ^ (2 * B₁) * (n : ℝ) ^ 2 ≤ d)
    (H4 : 144 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 * Real.log n ^ (4 * B₁) * (n : ℝ) ^ 2 ≤ d)
    (H5 : 4 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 * Real.log n ^ (4 * B₁) * (n : ℝ) ^ 2 ≤ d)
    (H6 : 72000 ^ 2 * 65536 * (K + 2) ^ 2 * Real.log n ^ 9 * (n : ℝ) ^ 2 ≤ d)
    (HN : 2 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) * Real.log n ^ (2 * B₁) ≤ n)
    (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) :
    4 * qfHalfVar (rbtM p d H v W) m e ≤
      836 * (Real.log n + 3) ^ 6 * (K + 2) ^ 2 * Real.log n * ((n : ℝ) ^ 2 * p / d) ∧
    0 ≤ qfDelta2 (rbtM p d H v W) m (rbtB d) ∧
    qfDelta2 (rbtM p d H v W) m (rbtB d) ≤
      20400 * (Real.log n + 3) ^ 4 * (K + 2) ^ 2 * Real.log n * Real.log d ^ 2 * ((n : ℝ) ^ 2 * p / d) ∧
    Real.sqrt (qfVarY (rbtKap p d H v W) e f) ≤
      10 * (Real.log n + 3) ^ 4 * (K + 1) * (1 + C₁ * Real.log n ^ B₁) *
        (n * Real.sqrt n * Real.sqrt p / d) ∧
    0 ≤ rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j ∧
    rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j ≤
      30000 * (Real.log n + 3) ^ 2 * (K + 1) * Real.log d ^ 2 * ((n : ℝ) ^ 2 * p / d) := by
  have c := mk_ctx K C₁ B₁ n p d hK hC hn hd hp0 hp1 hnp hpsn H1 H2 H3 H4 H5 H6 HN
  obtain ⟨hD0, hD2⟩ := f3_D2 c hyp
  obtain ⟨hκ0, hκ⟩ := f3_kap c hyp
  exact ⟨f3_HV c hyp, hD0, hD2, f3_VY c hyp, hκ0, hκ⟩

end RBG

open RGGThreshold in
theorem solution (K C₁ : ℝ) (B₁ n : ℕ) (p : ℝ) (d : ℕ) (hK : 0 ≤ K) (hC : 0 ≤ C₁)
    (hn : 3 ≤ n) (hd : 3 ≤ d) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (hnp : 1 ≤ (n : ℝ) * p)
    (hpsn : 1 ≤ p * Real.sqrt n)
    (H1 : 6400 * Real.log n ^ 3 * (n : ℝ) ^ 2 ≤ d)
    (H2 : 518400 * Real.log n ^ 2 * ((n : ℝ) ^ 2 * p) ≤ d)
    (H3 : 12 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) * Real.log n ^ (2 * B₁) * (n : ℝ) ^ 2 ≤ d)
    (H4 : 144 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 * Real.log n ^ (4 * B₁) * (n : ℝ) ^ 2 ≤ d)
    (H5 : 4 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 2 * Real.log n ^ (4 * B₁) * (n : ℝ) ^ 2 ≤ d)
    (H6 : 72000 ^ 2 * 65536 * (K + 2) ^ 2 * Real.log n ^ 9 * (n : ℝ) ^ 2 ≤ d)
    (HN : 2 * (C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) * Real.log n ^ (2 * B₁) ≤ n)
    (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) :
    4 * qfHalfVar (rbtM p d H v W) m e ≤
      836 * (Real.log n + 3) ^ 6 * (K + 2) ^ 2 * Real.log n * ((n : ℝ) ^ 2 * p / d) ∧
    0 ≤ qfDelta2 (rbtM p d H v W) m (rbtB d) ∧
    qfDelta2 (rbtM p d H v W) m (rbtB d) ≤
      20400 * (Real.log n + 3) ^ 4 * (K + 2) ^ 2 * Real.log n * Real.log d ^ 2 * ((n : ℝ) ^ 2 * p / d) ∧
    Real.sqrt (qfVarY (rbtKap p d H v W) e f) ≤
      10 * (Real.log n + 3) ^ 4 * (K + 1) * (1 + C₁ * Real.log n ^ B₁) *
        (n * Real.sqrt n * Real.sqrt p / d) ∧
    0 ≤ rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j ∧
    rbtB d ^ 4 * ∑ i, ∑ j, rbtKap p d H v W i j ≤
      30000 * (Real.log n + 3) ^ 2 * (K + 1) * Real.log d ^ 2 * ((n : ℝ) ^ 2 * p / d) :=
  RBG.est_main K C₁ B₁ n p d hK hC hn hd hp0 hp1 hnp hpsn H1 H2 H3 H4 H5 H6 HN H v W m e f hyp
