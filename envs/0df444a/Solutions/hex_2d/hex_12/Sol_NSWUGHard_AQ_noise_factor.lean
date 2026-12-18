-- Prove2me | solution 1 for NSWUGHard.AQ.noise_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:37:10.368998+00:00
-- url     : https://prove2.me/submissions/1d22a2c5-566d-43ce-ba2a-7f168c5c1c88

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS

noncomputable section
open Classical

namespace NSWUGHard.AQ.Common_pf
open Finset

lemma sum_prod_univ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (g : ι → κ → ℝ) :
    ∑ x : ι → κ, ∏ i, g i (x i) = ∏ i, ∑ j, g i j := by
  have := Finset.sum_prod_piFinset (Finset.univ : Finset κ) g
  rwa [Fintype.piFinset_univ] at this

lemma prod_two {k : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (F : Fin k → ℝ) :
    ∏ j, F j = F j1 * F j2 * ∏ j ∈ (univ.erase j1).erase j2, F j := by
  rw [← mul_prod_erase univ F (mem_univ j1),
    ← mul_prod_erase (univ.erase j1) F (mem_erase.2 ⟨h.symm, mem_univ j2⟩)]
  ring

lemma card_rest {k : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) : ((univ.erase j1).erase j2).card = k - 2 := by
  rw [card_erase_of_mem (mem_erase.2 ⟨h.symm, mem_univ j2⟩), card_erase_of_mem (mem_univ j1),
    card_univ, Fintype.card_fin]
  omega

lemma mem_rest {k : ℕ} {j1 j2 j : Fin k} (hj : j ∈ (univ.erase j1).erase j2) : j ≠ j1 ∧ j ≠ j2 := by
  simp only [mem_erase, mem_univ, and_true] at hj
  exact ⟨hj.2, hj.1⟩

lemma card_pair {k m : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (s t : Fin m) :
    ((univ.filter (fun w : Fin k → Fin m => w j1 = s ∧ w j2 = t)).card : ℝ) = (m : ℝ) ^ (k - 2) := by
  rw [card_filter]; push_cast
  let φ : Fin k → Fin m → ℝ := fun j x =>
    if j = j1 then (if x = s then 1 else 0) else if j = j2 then (if x = t then 1 else 0) else 1
  have e : ∀ w : Fin k → Fin m, (if w j1 = s ∧ w j2 = t then (1 : ℝ) else 0) = ∏ j, φ j (w j) := by
    intro w
    rw [prod_two h, prod_eq_one (fun j hj => by
      obtain ⟨h1, h2⟩ := mem_rest hj; simp [φ, h1, h2])]
    simp only [φ, if_true, if_neg (Ne.symm h)]
    split_ifs <;> simp_all
  simp_rw [e]
  rw [sum_prod_univ, prod_two h]
  have r : ∀ j ∈ (univ.erase j1).erase j2, ∑ x, φ j x = (m : ℝ) := by
    intro j hj; obtain ⟨h1, h2⟩ := mem_rest hj; simp [φ, h1, h2]
  rw [prod_congr rfl r, prod_const, card_rest h]
  simp [φ, Ne.symm h]

/-- Single marginal of a law with constant pair marginals. -/
lemma pair_single {k m : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (P : (Fin k → Fin m) → ℝ) (c : ℝ)
    (hp : ∀ s t : Fin m, ∑ w ∈ univ.filter (fun w : Fin k → Fin m => w j1 = s ∧ w j2 = t), P w = c)
    (s : Fin m) :
    ∑ w ∈ univ.filter (fun w : Fin k → Fin m => w j1 = s), P w = (m : ℝ) * c := by
  rw [← Finset.sum_fiberwise (univ.filter (fun w : Fin k → Fin m => w j1 = s)) (fun w => w j2) P]
  have : ∀ t : Fin m, ∑ w ∈ (univ.filter (fun w : Fin k → Fin m => w j1 = s)).filter
      (fun w => w j2 = t), P w = c := by
    intro t; rw [filter_filter]; exact hp s t
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma pair_total {k m : ℕ} {j1 j2 : Fin k} (h : j1 ≠ j2) (P : (Fin k → Fin m) → ℝ) (c : ℝ)
    (hp : ∀ s t : Fin m, ∑ w ∈ univ.filter (fun w : Fin k → Fin m => w j1 = s ∧ w j2 = t), P w = c) :
    ∑ w, P w = (m : ℝ) ^ 2 * c := by
  rw [← Finset.sum_fiberwise univ (fun w : Fin k → Fin m => w j1) P]
  simp only [pair_single h P c hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma two_indices {k : ℕ} (hk : 2 ≤ k) : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
  intro h; simp [Fin.ext_iff] at h

lemma other_index {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : ∃ j : Fin k, i ≠ j := by
  by_cases h : (i : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff, h] at e⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (by simp [Fin.ext_iff] at e; exact e)⟩

end NSWUGHard.AQ.Common_pf

namespace NSWUGHard.AQ.NoiseFactor_pf

open NSWUGHard NSWUGHard.MS NSWUGHard.AQ.Common_pf Finset

variable {q : ℕ}

def Nk (q : ℕ) (γ : ℝ) (s t : Fin (q + 1)) : ℝ :=
  (1 - γ) * (if s = t then 1 else 0) + γ / ((q : ℝ) + 1)

def Kinv (q : ℕ) (γ : ℝ) (s t : Fin (q + 1)) : ℝ :=
  ((if s = t then 1 else 0) - γ / ((q : ℝ) + 1)) / (1 - γ)

lemma M_pos (q : ℕ) : (0 : ℝ) < (q : ℝ) + 1 := by positivity

lemma sum_ind_l (a : Fin (q + 1)) : ∑ b : Fin (q + 1), (if a = b then (1 : ℝ) else 0) = 1 := by
  simp

lemma sum_ind_r (b : Fin (q + 1)) : ∑ a : Fin (q + 1), (if a = b then (1 : ℝ) else 0) = 1 := by
  simp

lemma sum_ind_ll (a c : Fin (q + 1)) :
    ∑ b : Fin (q + 1), (if a = b then (1 : ℝ) else 0) * (if b = c then 1 else 0) =
      if a = c then 1 else 0 := by
  simp [ite_mul, Finset.sum_ite_eq]

lemma kinv_N (γ : ℝ) (hγ : 1 - γ ≠ 0) (a c : Fin (q + 1)) :
    ∑ b, Kinv q γ a b * Nk q γ b c = if a = c then 1 else 0 := by
  have hM := M_pos q
  have e : ∀ b, Kinv q γ a b * Nk q γ b c =
      ((1 - γ) * ((if a = b then (1 : ℝ) else 0) * (if b = c then 1 else 0)) +
        γ / ((q : ℝ) + 1) * (if a = b then 1 else 0) -
        γ / ((q : ℝ) + 1) * (1 - γ) * (if b = c then 1 else 0) -
        (γ / ((q : ℝ) + 1)) ^ 2) / (1 - γ) := by
    intro b; unfold Kinv Nk; field_simp; ring
  simp_rw [e]
  rw [← Finset.sum_div]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind_ll,
    sum_ind_l, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e2 : ∑ b : Fin (q + 1), (if b = c then (1 : ℝ) else 0) = 1 := by simp
  rw [e2]
  push_cast
  field_simp
  split_ifs <;> ring

lemma kinv_sum' (γ : ℝ) (hγ : 1 - γ ≠ 0) (b : Fin (q + 1)) : ∑ a, Kinv q γ a b = 1 := by
  have hM := M_pos q
  unfold Kinv
  rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_ind_r]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

lemma kinv_sum (γ : ℝ) (hγ : 1 - γ ≠ 0) (a : Fin (q + 1)) : ∑ b, Kinv q γ a b = 1 := by
  have hM := M_pos q
  unfold Kinv
  rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_ind_l]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

lemma prod_ind {k : ℕ} {x c : Fin k → Fin (q + 1)} :
    (∏ j, (if x j = c j then (1 : ℝ) else 0)) = if x = c then 1 else 0 := by
  by_cases h : x = c
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma prod_two_ite {k : ℕ} {j₁ j₂ : Fin k} (h : j₁ ≠ j₂) (A B : Fin k → ℝ) :
    (∏ j, (if j = j₁ then A j else if j = j₂ then B j else 1)) = A j₁ * B j₂ := by
  rw [prod_two h, prod_eq_one (fun j hj => by
    obtain ⟨h1, h2⟩ := mem_rest hj; simp [h1, h2])]
  simp [Ne.symm h]

/-- Two-coordinate marginal of a product weight. -/
lemma pair_marg {k : ℕ} (kk : Fin k → Fin (q + 1) → ℝ) (hk : ∀ j, ∑ b, kk j b = 1) {j₁ j₂ : Fin k}
    (h : j₁ ≠ j₂) (G : Fin (q + 1) → Fin (q + 1) → ℝ) :
    ∑ w : Fin k → Fin (q + 1), (∏ j, kk j (w j)) * G (w j₁) (w j₂) =
      ∑ u, ∑ v, kk j₁ u * kk j₂ v * G u v := by
  have hG : ∀ w : Fin k → Fin (q + 1), G (w j₁) (w j₂) =
      ∑ u, ∑ v, (if w j₁ = u then 1 else 0) * (if w j₂ = v then 1 else 0) * G u v := by
    intro w; simp [ite_mul, Finset.sum_ite_eq]
  let φ : Fin (q + 1) → Fin (q + 1) → Fin k → Fin (q + 1) → ℝ := fun u v j b =>
    kk j b * (if j = j₁ then (if b = u then 1 else 0) else if j = j₂ then (if b = v then 1 else 0)
      else 1)
  have hφ : ∀ u v (w : Fin k → Fin (q + 1)), (∏ j, φ u v j (w j)) =
      (∏ j, kk j (w j)) * ((if w j₁ = u then 1 else 0) * (if w j₂ = v then 1 else 0)) := by
    intro u v w
    simp only [φ, Finset.prod_mul_distrib]
    congr 1
    exact prod_two_ite h (fun j => if w j = u then 1 else 0) (fun j => if w j = v then 1 else 0)
  have hφs : ∀ u v, ∑ w : Fin k → Fin (q + 1), (∏ j, φ u v j (w j)) = kk j₁ u * kk j₂ v := by
    intro u v
    rw [sum_prod_univ]
    have : ∀ j, ∑ b, φ u v j b =
        if j = j₁ then kk j₁ u else if j = j₂ then kk j₂ v else 1 := by
      intro j
      by_cases h1 : j = j₁
      · subst h1; simp [φ, mul_ite, Finset.sum_ite_eq']
      · by_cases h2 : j = j₂
        · subst h2; simp [φ, h1, mul_ite, Finset.sum_ite_eq']
        · simp [φ, h1, h2, hk j]
    rw [Finset.prod_congr rfl (fun j _ => this j)]
    exact prod_two_ite h (fun _ => kk j₁ u) (fun _ => kk j₂ v)
  calc ∑ w : Fin k → Fin (q + 1), (∏ j, kk j (w j)) * G (w j₁) (w j₂)
      = ∑ w : Fin k → Fin (q + 1), ∑ u, ∑ v, G u v * ∏ j, φ u v j (w j) := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [hG w, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [hφ]; ring
    _ = ∑ u, ∑ v, G u v * ∑ w : Fin k → Fin (q + 1), ∏ j, φ u v j (w j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ u, ∑ v, kk j₁ u * kk j₂ v * G u v := by
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
        rw [hφs]; ring

/-- Expectation of a two-coordinate function under a law with constant pair masses. -/
lemma law_pair {k : ℕ} {j₁ j₂ : Fin k} (P : (Fin k → Fin (q + 1)) → ℝ) (c : ℝ)
    (hp : ∀ s t : Fin (q + 1),
      ∑ w ∈ univ.filter (fun w : Fin k → Fin (q + 1) => w j₁ = s ∧ w j₂ = t), P w = c)
    (H : Fin (q + 1) → Fin (q + 1) → ℝ) :
    ∑ x, P x * H (x j₁) (x j₂) = c * ∑ u, ∑ v, H u v := by
  have hexp : ∀ x : Fin k → Fin (q + 1), H (x j₁) (x j₂) =
      ∑ s, ∑ t, if (x j₁ = s ∧ x j₂ = t) then H s t else 0 := by
    intro x; simp [ite_and, Finset.sum_ite_eq]
  calc ∑ x, P x * H (x j₁) (x j₂)
      = ∑ s, ∑ t, H s t *
          (∑ x ∈ univ.filter (fun w : Fin k → Fin (q + 1) => w j₁ = s ∧ w j₂ = t), P x) := by
        simp_rw [hexp, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_filter]
        try rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
    _ = c * ∑ u, ∑ v, H u v := by
        simp_rw [hp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        ring

def nu (q k : ℕ) (γ : ℝ) (μ : (Fin k → Fin (q + 1)) → ℝ) (w : Fin k → Fin (q + 1)) : ℝ :=
  ∑ x : Fin k → Fin (q + 1), (∏ j, Kinv q γ (x j) (w j)) * μ x

lemma col_identity {k : ℕ} (γ : ℝ) (hγ : 1 - γ ≠ 0) (μ : (Fin k → Fin (q + 1)) → ℝ)
    (c : Fin k → Fin (q + 1)) :
    ∑ w, nu q k γ μ w * ∏ j, Nk q γ (w j) (c j) = μ c := by
  simp only [nu, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ x : Fin k → Fin (q + 1),
      ∑ w : Fin k → Fin (q + 1), (∏ j, Kinv q γ (x j) (w j)) * μ x *
        ∏ j, Nk q γ (w j) (c j) =
      μ x * ∏ j, ∑ b, Kinv q γ (x j) b * Nk q γ b (c j) := by
    intro x
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.prod_mul_distrib]; ring
  rw [Finset.sum_congr rfl (fun x _ => key x)]
  simp only [kinv_N _ hγ, prod_ind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ,
    if_true]

lemma prod_lb {k : ℕ} (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (a : Fin k → ℝ)
    (ha : ∀ j, -c ≤ a j ∧ a j ≤ 1) : -c ≤ ∏ j, a j := by
  have := Finset.prod_induction (s := univ) a (fun y => -c ≤ y ∧ y ≤ 1)
    (by
      rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      constructor
      · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;> nlinarith
      · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;> nlinarith)
    (by constructor <;> linarith) (fun j _ => ha j)
  exact this.1

lemma ksum_col {k : ℕ} (γ : ℝ) (hγ : 1 - γ ≠ 0) (w : Fin k → Fin (q + 1)) :
    ∑ x : Fin k → Fin (q + 1), (∏ j, Kinv q γ (x j) (w j)) = 1 := by
  rw [sum_prod_univ (fun j a => Kinv q γ a (w j))]
  simp [kinv_sum' γ hγ]

lemma ksum_row {k : ℕ} (γ : ℝ) (hγ : 1 - γ ≠ 0) (x : Fin k → Fin (q + 1)) :
    ∑ w : Fin k → Fin (q + 1), (∏ j, Kinv q γ (x j) (w j)) = 1 := by
  rw [sum_prod_univ (fun j b => Kinv q γ (x j) b)]
  simp [kinv_sum γ hγ]

lemma nu_nonneg {k : ℕ} (μ : (Fin k → Fin (q + 1)) → ℝ) (α : ℝ) (hα : 0 < α)
    (hμα : ∀ w, α ≤ μ w) (hμ1 : ∑ w, μ w = 1) (w : Fin k → Fin (q + 1)) :
    0 ≤ nu q k (α / 2 ^ (k + 1)) μ w := by
  set γ := α / 2 ^ (k + 1) with hγdef
  have hM := M_pos q
  have hM1 : (1 : ℝ) ≤ (q : ℝ) + 1 := by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith
  have hα1 : α ≤ 1 := by
    have h0 : ∀ v, 0 ≤ μ v := fun v => le_trans hα.le (hμα v)
    calc α ≤ μ w := hμα w
      _ ≤ ∑ v, μ v := Finset.single_le_sum (fun v _ => h0 v) (Finset.mem_univ w)
      _ = 1 := hμ1
  have hγ0 : 0 < γ := by positivity
  have h2k : (2 : ℝ) ≤ 2 ^ (k + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hγh : γ ≤ 1 / 2 := by
    rw [hγdef, div_le_iff₀ (by positivity)]; nlinarith
  have h1γ : 0 < 1 - γ := by linarith
  set cM : ℝ := γ / ((q : ℝ) + 1) with hcM
  have hcM0 : 0 ≤ cM := by positivity
  have hcMγ : cM ≤ γ := by rw [hcM]; exact div_le_self hγ0.le hM1
  have hpow : (1 / 2 : ℝ) ^ k ≤ (1 - γ) ^ k := pow_le_pow_left₀ (by norm_num) (by linarith) k
  have hprod : ∀ x : Fin k → Fin (q + 1), -cM / (1 - γ) ^ k ≤ ∏ j, Kinv q γ (x j) (w j) := by
    intro x
    have e : (∏ j, Kinv q γ (x j) (w j)) =
        (∏ j, ((if x j = w j then (1 : ℝ) else 0) - cM)) / (1 - γ) ^ k := by
      simp only [Kinv, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hcM]
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply prod_lb cM hcM0 (by linarith)
    intro j; split_ifs <;> constructor <;> linarith
  have hsplit : nu q k γ μ w = α * (∑ x : Fin k → Fin (q + 1), ∏ j, Kinv q γ (x j) (w j)) +
      ∑ x : Fin k → Fin (q + 1), (∏ j, Kinv q γ (x j) (w j)) * (μ x - α) := by
    simp only [nu, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_); ring
  rw [hsplit, ksum_col γ (ne_of_gt h1γ) w, mul_one]
  have hS : -cM / (1 - γ) ^ k * ∑ x : Fin k → Fin (q + 1), (μ x - α) ≤
      ∑ x, (∏ j, Kinv q γ (x j) (w j)) * (μ x - α) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hprod x) (by linarith [hμα x])
  have hsum : ∑ x : Fin k → Fin (q + 1), (μ x - α) ≤ 1 := by
    rw [Finset.sum_sub_distrib, hμ1]
    have : 0 ≤ ∑ _x : Fin k → Fin (q + 1), α := Finset.sum_nonneg fun _ _ => hα.le
    linarith
  have hsum0 : 0 ≤ ∑ x : Fin k → Fin (q + 1), (μ x - α) :=
    Finset.sum_nonneg fun x _ => by linarith [hμα x]
  have hbound : cM / (1 - γ) ^ k ≤ α / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : γ * 2 ^ k = α / 2 := by
      rw [hγdef, pow_succ]; field_simp
    have h2 : α / 2 * (1 / 2) ^ k ≤ α / 2 * (1 - γ) ^ k :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have h3 : α / 2 * (1 / 2) ^ k = γ := by
      rw [← h1, one_div_pow]; field_simp
    linarith
  have h0 : 0 ≤ cM / (1 - γ) ^ k := by positivity
  have : -cM / (1 - γ) ^ k * ∑ x : Fin k → Fin (q + 1), (μ x - α) ≥ -(α / 2) := by
    rw [neg_div, neg_mul]
    have := mul_le_mul hbound hsum hsum0 (by positivity)
    linarith
  linarith

lemma nu_sum {k : ℕ} (γ : ℝ) (hγ : 1 - γ ≠ 0) (μ : (Fin k → Fin (q + 1)) → ℝ)
    (hμ1 : ∑ w, μ w = 1) : ∑ w, nu q k γ μ w = 1 := by
  simp only [nu]
  rw [Finset.sum_comm]
  have : ∀ x : Fin k → Fin (q + 1),
      ∑ w : Fin k → Fin (q + 1), (∏ j, Kinv q γ (x j) (w j)) * μ x = μ x := by
    intro x
    rw [← Finset.sum_mul, ksum_row γ hγ x, one_mul]
  rw [Finset.sum_congr rfl (fun x _ => this x), hμ1]

lemma nu_pair {k : ℕ} (γ : ℝ) (hγ : 1 - γ ≠ 0) (μ : (Fin k → Fin (q + 1)) → ℝ)
    (j₁ j₂ : Fin k) (h : j₁ ≠ j₂)
    (hμp : ∀ s t : Fin (q + 1),
      ∑ w ∈ univ.filter (fun w : Fin k → Fin (q + 1) => w j₁ = s ∧ w j₂ = t), μ w =
        1 / ((q : ℝ) + 1) ^ 2)
    (s t : Fin (q + 1)) :
    ∑ w ∈ univ.filter (fun w : Fin k → Fin (q + 1) => w j₁ = s ∧ w j₂ = t), nu q k γ μ w =
      1 / ((q : ℝ) + 1) ^ 2 := by
  rw [Finset.sum_filter]
  have hk : ∀ x : Fin k → Fin (q + 1), ∀ j, ∑ b, Kinv q γ (x j) b = 1 := by
    intro x j; exact kinv_sum _ hγ _
  have e1 : ∀ w : Fin k → Fin (q + 1), (if w j₁ = s ∧ w j₂ = t then nu q k γ μ w else 0) =
      ∑ x, μ x * ((∏ j, Kinv q γ (x j) (w j)) *
        (fun u v => if u = s ∧ v = t then (1 : ℝ) else 0) (w j₁) (w j₂)) := by
    intro w
    simp only [nu]
    split_ifs with hw
    · refine Finset.sum_congr rfl (fun x _ => ?_); simp [hw]; ring
    · simp [hw]
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  simp only [fun x => pair_marg (fun j b => Kinv q γ (x j) b) (hk x) h
    (fun u v => if u = s ∧ v = t then (1 : ℝ) else 0)]
  have e2 : ∀ x : Fin k → Fin (q + 1),
      (∑ u, ∑ v, Kinv q γ (x j₁) u * Kinv q γ (x j₂) v *
        (if u = s ∧ v = t then (1 : ℝ) else 0)) = Kinv q γ (x j₁) s * Kinv q γ (x j₂) t := by
    intro x
    simp only [ite_and, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq']
  simp only [e2]
  rw [law_pair μ _ hμp (fun a b => Kinv q γ a s * Kinv q γ b t)]
  have : ∑ u, ∑ v, Kinv q γ u s * Kinv q γ v t = 1 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, kinv_sum' _ hγ, mul_one]
  rw [this, mul_one]

lemma main_identity {k : ℕ} (γ : ℝ) (hγ : 1 - γ ≠ 0) (μ : (Fin k → Fin (q + 1)) → ℝ) (R : ℕ)
    (F : Fin k → Cube q R → ℝ) :
    ∑ x : Fin k → Fin R → Fin (q + 1), (∏ i : Fin R, μ (fun j => x j i)) * ∏ j : Fin k, F j (x j) =
      ∑ W : Fin R → Fin k → Fin (q + 1),
        (∏ i : Fin R, nu q k γ μ (W i)) * ∏ j : Fin k, noiseSmooth γ (F j) (fun i => W i j) := by
  have hN : ∀ (W : Fin R → Fin k → Fin (q + 1)) (j : Fin k),
      noiseSmooth (q := q) γ (F j) (fun i => W i j) =
        ∑ z : Cube q R, (∏ i, Nk q γ (W i j) (z i)) * F j z := by
    intro W j; rfl
  simp only [hN]
  have step1 : ∀ W : Fin R → Fin k → Fin (q + 1),
      (∏ i : Fin R, nu q k γ μ (W i)) *
        ∏ j : Fin k, ∑ z : Cube q R, (∏ i, Nk q γ (W i j) (z i)) * F j z
      = ∑ Z : Fin k → Cube q R, (∏ j, F j (Z j)) *
          ∏ i, (nu q k γ μ (W i) * ∏ j, Nk q γ (W i j) (Z j i)) := by
    intro W
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Z _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_comm (s := univ) (t := univ)]
    ring
  simp only [step1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun Z _ => ?_)
  rw [← Finset.mul_sum, show (∑ W : Fin R → Fin k → Fin (q + 1),
      ∏ i, (nu q k γ μ (W i) * ∏ j, Nk q γ (W i j) (Z j i))) =
      ∏ i, ∑ w : Fin k → Fin (q + 1), (nu q k γ μ w * ∏ j, Nk q γ (w j) (Z j i)) from by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]]
  simp only [col_identity γ hγ]
  rw [mul_comm]

end NSWUGHard.AQ.NoiseFactor_pf

open NSWUGHard NSWUGHard.MS NSWUGHard.AQ.NoiseFactor_pf NSWUGHard.AQ.Common_pf in
theorem solution (q k : ℕ) (hk : 2 ≤ k) (μ : (Fin k → Fin (q + 1)) → ℝ) (α : ℝ) (hα : 0 < α)
    (hμα : ∀ w, α ≤ μ w)
    (hμp : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ s t : Fin (q + 1),
      ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin (q + 1) => w j₁ = s ∧ w j₂ = t), μ w =
        1 / ((q : ℝ) + 1) ^ 2) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ ν : (Fin k → Fin (q + 1)) → ℝ, (∀ w, 0 ≤ ν w) ∧ ∑ w, ν w = 1 ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ s t : Fin (q + 1),
        ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin (q + 1) => w j₁ = s ∧ w j₂ = t), ν w =
          1 / ((q : ℝ) + 1) ^ 2) ∧
      ∀ (R : ℕ) (F : Fin k → Cube q R → ℝ),
        ∑ x : Fin k → Fin R → Fin (q + 1), (∏ i : Fin R, μ (fun j => x j i)) * ∏ j : Fin k, F j (x j) =
          ∑ W : Fin R → Fin k → Fin (q + 1),
            (∏ i : Fin R, ν (W i)) * ∏ j : Fin k, MS.noiseSmooth γ (F j) (fun i => W i j) := by
  have h01 := two_indices hk
  have hμ1 : ∑ w, μ w = 1 := by
    rw [pair_total h01 μ _ (hμp _ _ h01)]
    push_cast
    have : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    field_simp
  have hα1 : α ≤ 1 := by
    have h0 : ∀ v, 0 ≤ μ v := fun v => le_trans hα.le (hμα v)
    calc α ≤ μ (fun _ => 0) := hμα _
      _ ≤ ∑ v, μ v := Finset.single_le_sum (fun v _ => h0 v) (Finset.mem_univ _)
      _ = 1 := hμ1
  set γ := α / 2 ^ (k + 1) with hγdef
  have hγ0 : 0 < γ := by positivity
  have h2k : (2 : ℝ) ≤ 2 ^ (k + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hγ1 : γ < 1 := by
    rw [hγdef, div_lt_one (by positivity)]; linarith
  have hγne : 1 - γ ≠ 0 := by linarith
  exact ⟨γ, hγ0, hγ1, nu q k γ μ, nu_nonneg μ α hα hμα hμ1, nu_sum γ hγne μ hμ1,
    fun j₁ j₂ h s t => nu_pair γ hγne μ j₁ j₂ h (hμp j₁ j₂ h) s t, main_identity γ hγne μ⟩
