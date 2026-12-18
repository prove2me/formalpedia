-- Prove2me | solution 1 for NSWUGHard.MS.noise_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:57:23.911246+00:00
-- url     : https://prove2.me/submissions/fcab0f36-1299-4b08-bb6f-3a0c5c51e49e

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS
import Definitions.hex_2b.hex_56.Def_NSWUGHard_PEps

noncomputable section
open Classical
open Finset

namespace NSWUGHard.MS.NoiseFactor_pf

open NSWUGHard NSWUGHard.MS

def Nk (γ : ℝ) (s t : Fin 3) : ℝ := (1 - γ) * (if s = t then 1 else 0) + γ / (((2 : ℕ) : ℝ) + 1)

def Kinv (γ : ℝ) (s t : Fin 3) : ℝ := ((if s = t then 1 else 0) - γ / 3) / (1 - γ)

lemma kinv_N (γ : ℝ) (hγ : 1 - γ ≠ 0) (a c : Fin 3) :
    ∑ b, Kinv γ a b * Nk γ b c = if a = c then 1 else 0 := by
  fin_cases a <;> fin_cases c <;> simp [Kinv, Nk, Fin.sum_univ_three] <;> field_simp <;> ring

lemma kinv_sum' (γ : ℝ) (hγ : 1 - γ ≠ 0) (b : Fin 3) : ∑ a, Kinv γ a b = 1 := by
  fin_cases b <;> simp [Kinv, Fin.sum_univ_three] <;> field_simp <;> ring

lemma kinv_sum (γ : ℝ) (hγ : 1 - γ ≠ 0) (a : Fin 3) : ∑ b, Kinv γ a b = 1 := by
  fin_cases a <;> simp [Kinv, Fin.sum_univ_three] <;> field_simp <;> ring

lemma prod_ind {x c : Fin 4 → Fin 3} :
    (∏ j, (if x j = c j then (1 : ℝ) else 0)) = if x = c then 1 else 0 := by
  by_cases h : x = c
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma prod_two_ite {j₁ j₂ : Fin 4} (h : j₁ ≠ j₂) (A B : Fin 4 → ℝ) :
    (∏ j, (if j = j₁ then A j else if j = j₂ then B j else 1)) = A j₁ * B j₂ := by
  fin_cases j₁ <;> fin_cases j₂ <;> simp [Fin.prod_univ_four] at h ⊢ <;> ring

/-- Two-coordinate marginal of a product weight. -/
lemma pair_marg (k : Fin 4 → Fin 3 → ℝ) (hk : ∀ j, ∑ b, k j b = 1) {j₁ j₂ : Fin 4}
    (h : j₁ ≠ j₂) (G : Fin 3 → Fin 3 → ℝ) :
    ∑ w : Fin 4 → Fin 3, (∏ j, k j (w j)) * G (w j₁) (w j₂) =
      ∑ u, ∑ v, k j₁ u * k j₂ v * G u v := by
  have hG : ∀ w : Fin 4 → Fin 3, G (w j₁) (w j₂) =
      ∑ u, ∑ v, (if w j₁ = u then 1 else 0) * (if w j₂ = v then 1 else 0) * G u v := by
    intro w; simp [ite_mul, Finset.sum_ite_eq]
  let φ : Fin 3 → Fin 3 → Fin 4 → Fin 3 → ℝ := fun u v j b =>
    k j b * (if j = j₁ then (if b = u then 1 else 0) else if j = j₂ then (if b = v then 1 else 0) else 1)
  have hφ : ∀ u v (w : Fin 4 → Fin 3), (∏ j, φ u v j (w j)) =
      (∏ j, k j (w j)) * ((if w j₁ = u then 1 else 0) * (if w j₂ = v then 1 else 0)) := by
    intro u v w
    simp only [φ, Finset.prod_mul_distrib]
    congr 1
    exact prod_two_ite h (fun j => if w j = u then 1 else 0) (fun j => if w j = v then 1 else 0)
  have hφs : ∀ u v, ∑ w : Fin 4 → Fin 3, (∏ j, φ u v j (w j)) = k j₁ u * k j₂ v := by
    intro u v
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    have : ∀ j, ∑ b ∈ univ, φ u v j b =
        if j = j₁ then k j₁ u else if j = j₂ then k j₂ v else 1 := by
      intro j
      by_cases h1 : j = j₁
      · subst h1; simp [φ, mul_ite, Finset.sum_ite_eq']
      · by_cases h2 : j = j₂
        · subst h2; simp [φ, h1, mul_ite, Finset.sum_ite_eq']
        · simp [φ, h1, h2, hk j]
    rw [Finset.prod_congr rfl (fun j _ => this j)]
    exact prod_two_ite h (fun _ => k j₁ u) (fun _ => k j₂ v)
  calc ∑ w : Fin 4 → Fin 3, (∏ j, k j (w j)) * G (w j₁) (w j₂)
      = ∑ w : Fin 4 → Fin 3, ∑ u, ∑ v, G u v * ∏ j, φ u v j (w j) := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [hG w, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [hφ]; ring
    _ = ∑ u, ∑ v, G u v * ∑ w : Fin 4 → Fin 3, ∏ j, φ u v j (w j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ u, ∑ v, k j₁ u * k j₂ v * G u v := by
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
        rw [hφs]; ring

/-- Parametrization of `η`. -/
lemma eta_param (F : (Fin 4 → Fin 3) → ℝ) :
    ∑ x, eta x * F x = (1 / 9) * ∑ a : Fin 3, ∑ b : Fin 3, F ![a, b, a + b, a + 2 * b] := by
  let g : Fin 3 × Fin 3 → (Fin 4 → Fin 3) := fun p => ![p.1, p.2, p.1 + p.2, p.1 + 2 * p.2]
  have hinj : Function.Injective g := by
    intro p p' hp
    have h0 := congrFun hp 0
    have h1 := congrFun hp 1
    simp [g] at h0 h1
    exact Prod.ext h0 h1
  have himg : univ.filter (fun w : Fin 4 → Fin 3 => w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1) =
      univ.image g := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨(w 0, w 1), ?_⟩
      funext i; fin_cases i <;> simp [g, h2, h3]
    · rintro ⟨p, rfl⟩
      simp [g]
  have : ∑ x, eta x * F x =
      ∑ x ∈ univ.filter (fun w : Fin 4 → Fin 3 => w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1),
        (1 / 9) * F x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold eta; split_ifs <;> simp
  rw [this, himg, Finset.sum_image (fun p _ q _ h => hinj h), ← Finset.mul_sum,
    Fintype.sum_prod_type]

lemma eta_nonneg (w : Fin 4 → Fin 3) : 0 ≤ eta w := by
  unfold eta; split_ifs <;> norm_num

lemma eta_sum : ∑ w, eta w = 1 := by
  have := eta_param (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; simp; norm_num

lemma eta_pair {j₁ j₂ : Fin 4} (h : j₁ ≠ j₂) (H : Fin 3 → Fin 3 → ℝ) :
    ∑ x, eta x * H (x j₁) (x j₂) = (1 / 9) * ∑ u, ∑ v, H u v := by
  rw [eta_param (fun x => H (x j₁) (x j₂))]
  congr 1
  fin_cases j₁ <;> fin_cases j₂ <;> simp [Fin.sum_univ_three] at h ⊢ <;> ring

lemma unif_pair {j₁ j₂ : Fin 4} (h : j₁ ≠ j₂) (H : Fin 3 → Fin 3 → ℝ) :
    ∑ x : Fin 4 → Fin 3, H (x j₁) (x j₂) = 9 * ∑ u, ∑ v, H u v := by
  have := pair_marg (fun _ _ => 1 / 3) (by intro j; simp) h H
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [← Finset.mul_sum] at this
  have e : ∑ u : Fin 3, ∑ v : Fin 3, 1 / 3 * (1 / 3) * H u v = (1 / 9) * ∑ u, ∑ v, H u v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun v _ => ?_); ring
  rw [e] at this
  linarith

lemma etaPrime_pair (ε : ℝ) {j₁ j₂ : Fin 4} (h : j₁ ≠ j₂) (H : Fin 3 → Fin 3 → ℝ) :
    ∑ x, etaPrime ε x * H (x j₁) (x j₂) = (1 / 9) * ∑ u, ∑ v, H u v := by
  have e : ∀ x, etaPrime ε x * H (x j₁) (x j₂) =
      (1 - ε) * (eta x * H (x j₁) (x j₂)) + ε / 81 * H (x j₁) (x j₂) := by
    intro x; simp only [etaPrime, mu4]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, eta_pair h, unif_pair h]
  ring

def nu (ε : ℝ) (w : Fin 4 → Fin 3) : ℝ :=
  ∑ x : Fin 4 → Fin 3, (∏ j, Kinv (ε / 54) (x j) (w j)) * etaPrime ε x

lemma col_identity (ε : ℝ) (hγ : 1 - ε / 54 ≠ 0) (c : Fin 4 → Fin 3) :
    ∑ w, nu ε w * ∏ j, Nk (ε / 54) (w j) (c j) = etaPrime ε c := by
  simp only [nu, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ x : Fin 4 → Fin 3,
      ∑ w : Fin 4 → Fin 3, (∏ j, Kinv (ε / 54) (x j) (w j)) * etaPrime ε x *
        ∏ j, Nk (ε / 54) (w j) (c j) =
      etaPrime ε x * ∏ j, ∑ b, Kinv (ε / 54) (x j) b * Nk (ε / 54) b (c j) := by
    intro x
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.prod_mul_distrib]; ring
  rw [Finset.sum_congr rfl (fun x _ => key x)]
  simp only [kinv_N _ hγ, prod_ind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ,
    if_true]

lemma prod_lb (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (a : Fin 4 → ℝ)
    (ha : ∀ j, -c ≤ a j ∧ a j ≤ 1) : -c ≤ ∏ j, a j := by
  have := Finset.prod_induction (s := univ) a (fun y => -c ≤ y ∧ y ≤ 1)
    (by
      rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      constructor
      · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;> nlinarith
      · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;> nlinarith)
    (by constructor <;> linarith) (fun j _ => ha j)
  exact this.1

lemma nu_nonneg (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (w : Fin 4 → Fin 3) : 0 ≤ nu ε w := by
  set γ := ε / 54 with hγdef
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 / 54 := by rw [hγdef]; linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hA : 1 / 2 ≤ (1 - γ) ^ 4 := by
    have : (53 / 54 : ℝ) ≤ 1 - γ := by linarith
    have h4 : (53 / 54 : ℝ) ^ 4 ≤ (1 - γ) ^ 4 := pow_le_pow_left₀ (by norm_num) this 4
    nlinarith
  -- lower bound on the product of kernels
  have hprod : ∀ x : Fin 4 → Fin 3, -(γ / 3) / (1 - γ) ^ 4 ≤ ∏ j, Kinv γ (x j) (w j) := by
    intro x
    have e : (∏ j, Kinv γ (x j) (w j)) =
        (∏ j, ((if x j = w j then (1 : ℝ) else 0) - γ / 3)) / (1 - γ) ^ 4 := by
      simp only [Kinv, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply prod_lb (γ / 3) (by positivity) (by linarith)
    intro j; split_ifs <;> constructor <;> linarith
  have hsum1 : ∑ x : Fin 4 → Fin 3, (∏ j, Kinv γ (x j) (w j)) = 1 := by
    rw [show (∑ x : Fin 4 → Fin 3, ∏ j, Kinv γ (x j) (w j)) = ∏ j, ∑ a, Kinv γ a (w j) from by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]]
    simp [kinv_sum' γ (ne_of_gt h1γ)]
  have hsplit : nu ε w = (1 - ε) * ∑ x, (∏ j, Kinv γ (x j) (w j)) * eta x +
      ε / 81 * ∑ x : Fin 4 → Fin 3, (∏ j, Kinv γ (x j) (w j)) := by
    simp only [nu, ← hγdef, etaPrime, mu4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_); ring
  have hS1 : -(γ / 3) / (1 - γ) ^ 4 ≤ ∑ x, (∏ j, Kinv γ (x j) (w j)) * eta x := by
    calc -(γ / 3) / (1 - γ) ^ 4 = ∑ x, (-(γ / 3) / (1 - γ) ^ 4) * eta x := by
          rw [← Finset.mul_sum, eta_sum, mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hprod x) (eta_nonneg x))
  rw [hsplit, hsum1]
  have hc : (γ / 3) / (1 - γ) ^ 4 ≤ 2 * (γ / 3) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have : (1 - ε) * ((γ / 3) / (1 - γ) ^ 4) ≤ ε / 81 := by
    have h0 : 0 ≤ (γ / 3) / (1 - γ) ^ 4 := by positivity
    calc (1 - ε) * ((γ / 3) / (1 - γ) ^ 4) ≤ 1 * ((γ / 3) / (1 - γ) ^ 4) :=
          mul_le_mul_of_nonneg_right (by linarith) h0
      _ ≤ 2 * (γ / 3) := by linarith
      _ = ε / 81 := by rw [hγdef]; ring
  have h1ε : 0 ≤ 1 - ε := by linarith
  have := mul_le_mul_of_nonneg_left hS1 h1ε
  rw [neg_div, mul_neg] at this
  linarith

lemma nu_sum (ε : ℝ) (hγ : 1 - ε / 54 ≠ 0) : ∑ w, nu ε w = 1 := by
  simp only [nu]
  rw [Finset.sum_comm]
  have : ∀ x : Fin 4 → Fin 3, ∑ w : Fin 4 → Fin 3, (∏ j, Kinv (ε / 54) (x j) (w j)) * etaPrime ε x
      = etaPrime ε x := by
    intro x
    rw [← Finset.sum_mul]
    have h1 : ∑ w : Fin 4 → Fin 3, (∏ j, Kinv (ε / 54) (x j) (w j)) = 1 := by
      rw [show (∑ w : Fin 4 → Fin 3, ∏ j, Kinv (ε / 54) (x j) (w j)) =
          ∏ j, ∑ b, Kinv (ε / 54) (x j) b from by rw [Finset.prod_univ_sum, Fintype.piFinset_univ]]
      simp [kinv_sum _ hγ]
    rw [h1, one_mul]
  rw [Finset.sum_congr rfl (fun x _ => this x)]
  have := etaPrime_pair ε (j₁ := 0) (j₂ := 1) (by decide) (fun _ _ => 1)
  simp only [mul_one] at this
  rw [this]; simp; norm_num

lemma nu_pair (ε : ℝ) (hγ : 1 - ε / 54 ≠ 0) (j₁ j₂ : Fin 4) (h : j₁ ≠ j₂) (s t : Fin 3) :
    ∑ w ∈ univ.filter (fun w : Fin 4 → Fin 3 => w j₁ = s ∧ w j₂ = t), nu ε w = 1 / 9 := by
  rw [Finset.sum_filter]
  have hk : ∀ x : Fin 4 → Fin 3, ∀ j, ∑ b, Kinv (ε / 54) (x j) b = 1 := by
    intro x j; exact kinv_sum _ hγ _
  have e1 : ∀ w : Fin 4 → Fin 3, (if w j₁ = s ∧ w j₂ = t then nu ε w else 0) =
      ∑ x, etaPrime ε x * ((∏ j, Kinv (ε / 54) (x j) (w j)) *
        (fun u v => if u = s ∧ v = t then (1 : ℝ) else 0) (w j₁) (w j₂)) := by
    intro w
    simp only [nu]
    split_ifs with hw
    · refine Finset.sum_congr rfl (fun x _ => ?_); simp [hw]; ring
    · simp [hw]
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  simp only [fun x => pair_marg (fun j b => Kinv (ε / 54) (x j) b) (hk x) h
    (fun u v => if u = s ∧ v = t then (1 : ℝ) else 0)]
  have e2 : ∀ x : Fin 4 → Fin 3,
      (∑ u, ∑ v, Kinv (ε / 54) (x j₁) u * Kinv (ε / 54) (x j₂) v *
        (if u = s ∧ v = t then (1 : ℝ) else 0)) = Kinv (ε / 54) (x j₁) s * Kinv (ε / 54) (x j₂) t := by
    intro x
    simp only [ite_and, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq']
  simp only [e2]
  rw [etaPrime_pair ε h (fun a b => Kinv (ε / 54) a s * Kinv (ε / 54) b t)]
  have : ∑ u, ∑ v, Kinv (ε / 54) u s * Kinv (ε / 54) v t = 1 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, kinv_sum' _ hγ, mul_one]
  rw [this, mul_one]

lemma main_identity (ε : ℝ) (hγ : 1 - ε / 54 ≠ 0) (R : ℕ) (F : Fin 4 → Cube 2 R → ℝ) :
    ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x * ∏ j : Fin 4, F j (x j) =
      ∑ W : Fin R → Fin 4 → Fin 3,
        (∏ i : Fin R, nu ε (W i)) * ∏ j : Fin 4, noiseSmooth (ε / 54) (F j) (fun i => W i j) := by
  have hN : ∀ (W : Fin R → Fin 4 → Fin 3) (j : Fin 4),
      noiseSmooth (q := 2) (ε / 54) (F j) (fun i => W i j) =
        ∑ z : Cube 2 R, (∏ i, Nk (ε / 54) (W i j) (z i)) * F j z := by
    intro W j; rfl
  simp only [hN]
  have step1 : ∀ W : Fin R → Fin 4 → Fin 3,
      (∏ i : Fin R, nu ε (W i)) * ∏ j : Fin 4, ∑ z : Cube 2 R, (∏ i, Nk (ε / 54) (W i j) (z i)) * F j z
      = ∑ Z : Fin 4 → Cube 2 R, (∏ j, F j (Z j)) *
          ∏ i, (nu ε (W i) * ∏ j, Nk (ε / 54) (W i j) (Z j i)) := by
    intro W
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Z _ => ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_comm (s := univ) (t := univ)]
    ring
  simp only [step1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun Z _ => ?_)
  rw [← Finset.mul_sum, show (∑ W : Fin R → Fin 4 → Fin 3,
      ∏ i, (nu ε (W i) * ∏ j, Nk (ε / 54) (W i j) (Z j i))) =
      ∏ i, ∑ w : Fin 4 → Fin 3, (nu ε w * ∏ j, Nk (ε / 54) (w j) (Z j i)) from by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]]
  simp only [col_identity ε hγ]
  rw [mul_comm]
  rfl

end NSWUGHard.MS.NoiseFactor_pf

open NSWUGHard NSWUGHard.MS NSWUGHard.MS.NoiseFactor_pf in
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ ν : (Fin 4 → Fin 3) → ℝ, (∀ w, 0 ≤ ν w) ∧ ∑ w, ν w = 1 ∧
      (∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → ∀ s t : Fin 3,
        ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => w j₁ = s ∧ w j₂ = t), ν w = 1 / 9) ∧
      ∀ (R : ℕ) (F : Fin 4 → Cube 2 R → ℝ),
        ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x * ∏ j : Fin 4, F j (x j) =
          ∑ W : Fin R → Fin 4 → Fin 3,
            (∏ i : Fin R, ν (W i)) * ∏ j : Fin 4, noiseSmooth (ε / 54) (F j) (fun i => W i j) := by
  have hγ : 1 - ε / 54 ≠ 0 := by
    have : ε / 54 < 1 := by linarith
    linarith
  exact ⟨nu ε, nu_nonneg ε hε0 hε1, nu_sum ε hγ, nu_pair ε hγ, main_identity ε hγ⟩
