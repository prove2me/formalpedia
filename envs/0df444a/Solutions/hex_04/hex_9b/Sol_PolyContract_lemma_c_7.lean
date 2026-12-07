-- Prove2me | solution 1 for PolyContract.lemma_c_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T12:09:35.496674+00:00
-- url     : https://prove2.me/submissions/15083f77-ddff-4e40-944b-dcb551744dcb

import Mathlib
import Definitions.hex_8b.hex_35.Def_PolyContract_IsComb

open PolyContract

theorem PolyContract.selSum_zipWith (u v : List ℕ) (χ : List Bool) (h : u.length = v.length) :
    selSum (List.zipWith (· + ·) u v) χ = selSum u χ + selSum v χ := by
  induction u generalizing v χ with
  | nil =>
    cases v with
    | nil => simp [selSum]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      cases χ with
      | nil => simp [selSum]
      | cons b bs =>
        have := ih ys bs (by simpa using h)
        simp only [selSum, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons,
          List.sum_cons] at this ⊢
        rw [this]; cases b <;> simp <;> ring

theorem PolyContract.selSum_dvd (d : ℕ) (u : List ℕ) (χ : List Bool) (h : ∀ x ∈ u, d ∣ x) :
    d ∣ selSum u χ := by
  induction u generalizing χ with
  | nil => simp [selSum]
  | cons x xs ih =>
    cases χ with
    | nil => simp [selSum]
    | cons b bs =>
      have := ih bs (fun y hy => h y (by simp [hy]))
      simp only [selSum, List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
      refine dvd_add ?_ this
      cases b <;> simp [h x (by simp)]

theorem PolyContract.selSum_le (u : List ℕ) (χ : List Bool) : selSum u χ ≤ u.sum := by
  induction u generalizing χ with
  | nil => simp [selSum]
  | cons x xs ih =>
    cases χ with
    | nil => simp [selSum]
    | cons b bs =>
      have := ih bs
      simp only [selSum, List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
      cases b <;> simp <;> omega

theorem PolyContract.itemWeights_eq (a : List ℕ) :
    itemWeights a = List.zipWith (· + ·) (baseWeights a) a := by
  apply List.ext_getElem
  · simp [itemWeights, baseWeights]
  · intro i h1 h2
    simp [itemWeights, baseWeights]

theorem solution (a : List ℕ) (ha : a ≠ []) (hpos : ∀ x ∈ a, 0 < x) (T : ℤ) (hT0 : 0 ≤ T)
    (hT : T ≤ (a.sum : ℤ)) (N₀ : ℤ) (δ₁ : ℝ) (hδ : 0 < δ₁) :
    (∀ γ : ℝ, γ ∈ contacts δ₁ N₀ (itemWeights a) ∩ contacts δ₁ (N₀ + T) (baseWeights a) ↔
      ∃ χ : List Bool, χ.length = a.length ∧
        γ = δ₁ * ((N₀ : ℝ) + (selSum (itemWeights a) χ : ℝ)) ∧ (selSum a χ : ℤ) = T) ∧
    ((contacts δ₁ N₀ (itemWeights a) ∩ contacts δ₁ (N₀ + T) (baseWeights a)).Nonempty ↔
      IsYesInstance a T) ∧
    PerturbedPow8 (itemWeights a) ∧ PerturbedPow8 (baseWeights a) := by
  have hlenI : (itemWeights a).length = a.length := by simp [itemWeights]
  have hlenB : (baseWeights a).length = a.length := by simp [baseWeights]
  have hsplit : ∀ χ, selSum (itemWeights a) χ = selSum (baseWeights a) χ + selSum a χ := by
    intro χ; rw [itemWeights_eq]; exact selSum_zipWith _ _ _ hlenB
  have hdvd : ∀ χ, lemmaC7H a ∣ selSum (baseWeights a) χ := by
    intro χ; apply selSum_dvd
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp [baseWeights]
  have hmain : ∀ γ : ℝ, γ ∈ contacts δ₁ N₀ (itemWeights a) ∩ contacts δ₁ (N₀ + T) (baseWeights a) ↔
      ∃ χ : List Bool, χ.length = a.length ∧
        γ = δ₁ * ((N₀ : ℝ) + (selSum (itemWeights a) χ : ℝ)) ∧ (selSum a χ : ℤ) = T := by
    intro γ
    constructor
    · rintro ⟨⟨χ, hχ, rfl⟩, ⟨χ', hχ', heq⟩⟩
      refine ⟨χ, hχ.trans hlenI, rfl, ?_⟩
      have h1 : ((N₀ : ℝ) + (selSum (itemWeights a) χ : ℝ)) =
          (((N₀ + T : ℤ) : ℝ) + (selSum (baseWeights a) χ' : ℝ)) :=
        mul_left_cancel₀ hδ.ne' heq
      have h2 : (N₀ : ℤ) + (selSum (itemWeights a) χ : ℤ) =
          (N₀ + T) + (selSum (baseWeights a) χ' : ℤ) := by exact_mod_cast h1
      rw [hsplit] at h2
      obtain ⟨p, hp⟩ := hdvd χ
      obtain ⟨q, hq⟩ := hdvd χ'
      have hs := selSum_le a χ
      have hH : lemmaC7H a = 10 * a.sum + 1 := rfl
      rw [hp, hq] at h2
      push_cast at h2
      have hd : ((lemmaC7H a : ℤ)) * ((p : ℤ) - q) = T - selSum a χ := by linarith
      have hpq : (p : ℤ) - q = 0 := by
        by_contra hne
        have h3 : (lemmaC7H a : ℤ) ≤ |T - selSum a χ| := by
          rw [← hd, abs_mul, abs_of_nonneg (by positivity)]
          have : 1 ≤ |(p : ℤ) - q| := Int.one_le_abs hne
          nlinarith [show (0 : ℤ) ≤ lemmaC7H a by positivity]
        have hsZ : (selSum a χ : ℤ) ≤ (a.sum : ℤ) := by exact_mod_cast hs
        have hHZ : (lemmaC7H a : ℤ) = 10 * (a.sum : ℤ) + 1 := by rw [hH]; push_cast; ring
        have : |T - (selSum a χ : ℤ)| ≤ (a.sum : ℤ) := by
          rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg (selSum a χ) : (0:ℤ) ≤ _)]
        linarith [(Nat.cast_nonneg a.sum : (0:ℤ) ≤ _)]
      rw [hpq, mul_zero] at hd; linarith
    · rintro ⟨χ, hχ, rfl, hs⟩
      refine ⟨⟨χ, hχ.trans hlenI.symm, rfl⟩, ⟨χ, hχ.trans hlenB.symm, ?_⟩⟩
      rw [hsplit, ← hs]; push_cast; ring
  have hHpos : 1 ≤ lemmaC7H a := by simp [lemmaC7H]
  refine ⟨hmain, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨χ, hχ, -, hs⟩ := (hmain γ).1 hγ
      exact ⟨χ, hχ, hs⟩
    · rintro ⟨χ, hχ, hs⟩
      exact ⟨_, (hmain _).2 ⟨χ, hχ, rfl, hs⟩⟩
  · refine ⟨by simpa [itemWeights] using ha, ?_, lemmaC7H a, hHpos, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simp only [itemWeights, List.getElem_mapIdx]
      positivity
    · intro i h
      have hi : i < a.length := by simpa [itemWeights] using h
      simp only [itemWeights, List.getElem_mapIdx]
      have hle : a[i] ≤ a.sum := List.le_sum_of_mem (List.getElem_mem hi)
      have h8 : 1 ≤ 8 ^ i := Nat.one_le_pow _ _ (by norm_num)
      refine ⟨by omega, ?_⟩
      have : 10 * a[i] < lemmaC7H a * 8 ^ i := by
        calc 10 * a[i] < lemmaC7H a := by simp [lemmaC7H]; omega
          _ ≤ lemmaC7H a * 8 ^ i := Nat.le_mul_of_pos_right _ (by positivity)
      nlinarith
  · refine ⟨by simpa [baseWeights] using ha, ?_, lemmaC7H a, hHpos, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simp only [baseWeights, List.getElem_mapIdx]
      positivity
    · intro i h
      simp only [baseWeights, List.getElem_mapIdx]
      refine ⟨le_rfl, ?_⟩
      have : 0 < lemmaC7H a * 8 ^ i := by positivity
      nlinarith
