-- Prove2me | solution 1 for FoundationsML.MultiClass.ledoux_talagrand_convex_contraction_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:04:46.952208+00:00
-- url     : https://prove2.me/submissions/979ec65d-87df-4b5c-b6c7-d334ed5ab552

import Mathlib

open Finset

namespace LTCAux

/-- increments of a convex function increase with the base point -/
lemma incr {G : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ G) {α β L : ℝ} (hab : α ≤ β) (hL : 0 ≤ L) :
    G (α + L) - G α ≤ G (β + L) - G β := by
  rcases eq_or_lt_of_le (show 0 ≤ β + L - α by linarith) with hD | hD
  · have h1 : L = 0 := by linarith
    have h2 : β = α := by linarith
    subst h1; subst h2; simp
  set D := β + L - α with hDdef
  set θ := L / D with hθ
  have θ0 : 0 ≤ θ := div_nonneg hL hD.le
  have θ1 : θ ≤ 1 := by rw [hθ, div_le_one hD]; linarith
  have e1 : (1 - θ) • α + θ • (β + L) = α + L := by
    simp only [smul_eq_mul, hθ]; field_simp; rw [hDdef]; ring
  have e2 : θ • α + (1 - θ) • (β + L) = β := by
    simp only [smul_eq_mul, hθ]; field_simp; rw [hDdef]; ring
  have c1 := hc.2 (Set.mem_univ α) (Set.mem_univ (β + L)) (by linarith : 0 ≤ 1 - θ) θ0 (by ring)
  have c2 := hc.2 (Set.mem_univ α) (Set.mem_univ (β + L)) θ0 (by linarith : 0 ≤ 1 - θ) (by ring)
  rw [e1] at c1; rw [e2] at c2
  simp only [smul_eq_mul] at c1 c2
  linarith

/-- the two-point comparison -/
lemma two_point {G : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ G) (hm : Monotone G)
    (x y p q a b : ℝ) (h1 : y + q ≤ x + p) (h2 : x - p ≤ y - q)
    (hp : |p| ≤ |a|) (hq : |q| ≤ |b|) (hpq : |p - q| ≤ |a - b|) :
    G (x + p) + G (y - q) ≤ max (G (x + a) + G (y - b)) (G (y + b) + G (x - a)) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · -- a, b ≥ 0
    rw [abs_of_nonneg ha] at hp; rw [abs_of_nonneg hb] at hq
    obtain ⟨hp1, hp2⟩ := abs_le.1 hp; obtain ⟨hq1, hq2⟩ := abs_le.1 hq
    obtain ⟨hd1, hd2⟩ := abs_le.1 hpq
    rcases le_total b a with hab | hab
    · rw [abs_of_nonneg (by linarith : 0 ≤ a - b)] at hd1 hd2
      refine le_max_of_le_left ?_
      -- G(y-q) - G(y-b) ≤ G(x+p+(b-q)) - G(x+p) ≤ G(x+a) - G(x+p)
      have i1 := incr hc (show y - b ≤ x + p by linarith) (show 0 ≤ b - q by linarith)
      have i2 := hm (show x + p + (b - q) ≤ x + a by linarith)
      have e : y - b + (b - q) = y - q := by ring
      rw [e] at i1; linarith
    · rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at hd1 hd2
      refine le_max_of_le_right ?_
      have i1 := incr hc (show x - a ≤ y - q by linarith) (show 0 ≤ a + p by linarith)
      have i2 := hm (show y - q + (a + p) ≤ y + b by linarith)
      have e : x - a + (a + p) = x + p := by ring
      rw [e] at i1; linarith
  · -- a ≥ 0 ≥ b
    rw [abs_of_nonneg ha] at hp; rw [abs_of_nonpos hb] at hq
    refine le_max_of_le_left ?_
    have := hm (show x + p ≤ x + a by linarith [(abs_le.1 hp).2])
    have := hm (show y - q ≤ y - b by linarith [(abs_le.1 hq).1])
    linarith
  · -- a ≤ 0 ≤ b
    rw [abs_of_nonpos ha] at hp; rw [abs_of_nonneg hb] at hq
    refine le_max_of_le_right ?_
    have := hm (show x + p ≤ x - a by linarith [(abs_le.1 hp).2])
    have := hm (show y - q ≤ y + b by linarith [(abs_le.1 hq).1])
    linarith
  · -- a, b ≤ 0
    rw [abs_of_nonpos ha] at hp; rw [abs_of_nonpos hb] at hq
    obtain ⟨hp1, hp2⟩ := abs_le.1 hp; obtain ⟨hq1, hq2⟩ := abs_le.1 hq
    obtain ⟨hd1, hd2⟩ := abs_le.1 hpq
    rcases le_total a b with hab | hab
    · rw [abs_of_nonpos (by linarith : a - b ≤ 0)] at hd1 hd2
      refine le_max_of_le_right ?_
      have i1 := incr hc (show y + b ≤ x + p by linarith) (show 0 ≤ -q - b by linarith)
      have i2 := hm (show x + p + (-q - b) ≤ x - a by linarith)
      have e : y + b + (-q - b) = y - q := by ring
      rw [e] at i1; linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ a - b)] at hd1 hd2
      refine le_max_of_le_left ?_
      have i1 := incr hc (show x + a ≤ y - q by linarith) (show 0 ≤ p - a by linarith)
      have i2 := hm (show y - q + (p - a) ≤ y - b by linarith)
      have e : x + a + (p - a) = x + p := by ring
      rw [e] at i1; linarith

/-- the two-point comparison for suprema -/
lemma two_point_sup {ι : Type*} [Fintype ι] [Nonempty ι] {G : ℝ → ℝ}
    (hc : ConvexOn ℝ Set.univ G) (hm : Monotone G) (φ : ℝ → ℝ)
    (hφ : ∀ a b, |φ a - φ b| ≤ |a - b|) (hφ0 : φ 0 = 0) (A u : ι → ℝ) :
    G (univ.sup' univ_nonempty fun j => A j + φ (u j)) +
      G (univ.sup' univ_nonempty fun j => A j - φ (u j)) ≤
    G (univ.sup' univ_nonempty fun j => A j + u j) +
      G (univ.sup' univ_nonempty fun j => A j - u j) := by
  obtain ⟨s, -, hs⟩ := exists_max_image univ (fun j => A j + φ (u j)) univ_nonempty
  obtain ⟨t, -, ht⟩ := exists_max_image univ (fun j => A j - φ (u j)) univ_nonempty
  have e1 : univ.sup' univ_nonempty (fun j => A j + φ (u j)) = A s + φ (u s) :=
    le_antisymm (sup'_le _ _ fun j _ => hs j (mem_univ _)) (le_sup' (fun j => A j + φ (u j)) (mem_univ s))
  have e2 : univ.sup' univ_nonempty (fun j => A j - φ (u j)) = A t - φ (u t) :=
    le_antisymm (sup'_le _ _ fun j _ => ht j (mem_univ _)) (le_sup' (fun j => A j - φ (u j)) (mem_univ t))
  rw [e1, e2]
  have hp : |φ (u s)| ≤ |u s| := by simpa [hφ0] using hφ (u s) 0
  have hq : |φ (u t)| ≤ |u t| := by simpa [hφ0] using hφ (u t) 0
  have key := two_point hc hm (A s) (A t) (φ (u s)) (φ (u t)) (u s) (u t)
    (hs t (mem_univ _)) (by linarith [ht s (mem_univ _)]) hp hq (hφ _ _)
  have r1 : G (A s + u s) + G (A t - u t) ≤ G (univ.sup' univ_nonempty fun j => A j + u j) +
      G (univ.sup' univ_nonempty fun j => A j - u j) :=
    add_le_add (hm (le_sup' (fun j => A j + u j) (mem_univ s)))
      (hm (le_sup' (fun j => A j - u j) (mem_univ t)))
  have r2 : G (A t + u t) + G (A s - u s) ≤ G (univ.sup' univ_nonempty fun j => A j + u j) +
      G (univ.sup' univ_nonempty fun j => A j - u j) :=
    add_le_add (hm (le_sup' (fun j => A j + u j) (mem_univ t)))
      (hm (le_sup' (fun j => A j - u j) (mem_univ s)))
  exact key.trans (max_le r1 (by linarith))

end LTCAux

open LTCAux

theorem solution {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → Fin n → ℝ)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i a b, |φ i a - φ i b| ≤ |a - b|) (hφ0 : ∀ i, φ i 0 = 0)
    (G : ℝ → ℝ) (hc : ConvexOn ℝ Set.univ G) (hm : Monotone G) :
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        G (univ.sup' univ_nonempty fun j => ∑ i, (if s i then 1 else -1) * φ i (t j i)) ≤
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        G (univ.sup' univ_nonempty fun j => ∑ i, (if s i then 1 else -1) * t j i) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- mixed processes: coordinates in `S` are contracted
  let c : Finset (Fin n) → ι → Fin n → ℝ := fun S j i => if i ∈ S then φ i (t j i) else t j i
  let M : Finset (Fin n) → (Fin n → Bool) → ℝ := fun S s =>
    G (univ.sup' univ_nonempty fun j => ∑ i, (if s i then 1 else -1) * c S j i)
  suffices h : ∀ S, ∑ s, M S s ≤ ∑ s, M ∅ s by
    have := h univ
    simpa [M, c] using this
  intro S
  induction S using Finset.induction_on with
  | empty => exact le_rfl
  | insert k S hk ih =>
    refine le_trans ?_ ih
    -- the flip of coordinate k
    let fl : (Fin n → Bool) → (Fin n → Bool) := fun s => Function.update s k (!s k)
    have hfl : Function.Involutive fl := by
      intro s; funext i
      by_cases h : i = k
      · subst h; simp [fl]
      · simp [fl, Function.update_of_ne h]
    have hsum : ∀ F : (Fin n → Bool) → ℝ, ∑ s, F (fl s) = ∑ s, F s := fun F =>
      Fintype.sum_equiv hfl.toPerm _ _ (fun _ => rfl)
    -- pointwise pair inequality
    have hpair : ∀ s, M (insert k S) s + M (insert k S) (fl s) ≤ M S s + M S (fl s) := by
      intro s
      set A : ι → ℝ := fun j => ∑ i ∈ univ.erase k, (if s i then 1 else -1) * c S j i with hA
      have hsplit : ∀ (T : Finset (Fin n)) (s' : Fin n → Bool) (j : ι),
          (∀ i, i ≠ k → s' i = s i) → (∀ i, i ≠ k → (i ∈ T ↔ i ∈ S)) →
          ∑ i, (if s' i then 1 else -1) * c T j i =
            (if s' k then 1 else -1) * c T j k + A j := by
        intro T s' j hs' hT
        rw [← add_sum_erase _ _ (mem_univ k)]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        have hik := ne_of_mem_erase hi
        simp only [c, hs' i hik]
        rw [if_congr (hT i hik) rfl rfl]
      have hflk : fl s k = !s k := by simp [fl]
      have hflo : ∀ i, i ≠ k → fl s i = s i := fun i h => by simp [fl, Function.update_of_ne h]
      have hT1 : ∀ i, i ≠ k → (i ∈ insert k S ↔ i ∈ S) := fun i h => by simp [h]
      have hT2 : ∀ i, i ≠ k → (i ∈ S ↔ i ∈ S) := fun _ _ => Iff.rfl
      have ck1 : ∀ j, c (insert k S) j k = φ k (t j k) := fun j => by simp [c]
      have ck2 : ∀ j, c S j k = t j k := fun j => by simp [c, hk]
      simp only [M]
      simp_rw [hsplit (insert k S) s _ (fun _ _ => rfl) hT1, hsplit (insert k S) (fl s) _ hflo hT1,
        hsplit S s _ (fun _ _ => rfl) hT2, hsplit S (fl s) _ hflo hT2, ck1, ck2, hflk]
      have tp := two_point_sup hc hm (φ k) (hφ k) (hφ0 k) A (fun j => t j k)
      cases hsk : s k
      · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
        have e1 : ∀ x : ℝ, -1 * x = -x := fun x => by ring
        simp only [e1, one_mul]
        have e2 : ∀ (f : ι → ℝ) , (fun j => -f j + A j) = fun j => A j - f j :=
          fun f => funext fun j => by ring
        have e3 : ∀ (f : ι → ℝ), (fun j => f j + A j) = fun j => A j + f j :=
          fun f => funext fun j => by ring
        rw [e2 (fun j => φ k (t j k)), e3 (fun j => φ k (t j k)), e2 (fun j => t j k),
          e3 (fun j => t j k)]
        linarith
      · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
        have e1 : ∀ x : ℝ, -1 * x = -x := fun x => by ring
        simp only [e1, one_mul]
        have e2 : ∀ (f : ι → ℝ) , (fun j => -f j + A j) = fun j => A j - f j :=
          fun f => funext fun j => by ring
        have e3 : ∀ (f : ι → ℝ), (fun j => f j + A j) = fun j => A j + f j :=
          fun f => funext fun j => by ring
        rw [e2 (fun j => φ k (t j k)), e3 (fun j => φ k (t j k)), e2 (fun j => t j k),
          e3 (fun j => t j k)]
        linarith
    have h1 := sum_le_sum fun s (_ : s ∈ univ) => hpair s
    rw [sum_add_distrib, sum_add_distrib, hsum (M (insert k S)), hsum (M S)] at h1
    linarith
