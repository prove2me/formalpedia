-- Prove2me | solution 1 for FoundationsML.MultiClass.deep_boosting_surrogate_objective_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:28:31.281191+00:00
-- url     : https://prove2.me/submissions/6032faff-1cf0-446a-9460-757151257102

import Mathlib

open Finset in
theorem solution {X L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {m N : ℕ}
    (x : Fin m → X) (y : Fin m → L) (h : Fin N → X → L → ℝ) (Λ : Fin N → ℝ)
    (Φ : ℝ → ℝ) (hΦm : Monotone Φ) (hΦ : ∀ u, (if u ≤ 0 then (1 : ℝ) else 0) ≤ Φ (-u)) :
    let g : (Fin N → ℝ) → Fin m → L → ℝ := fun α i l => ∑ j, α j * (h j (x i) (y i) - h j (x i) l)
    let ρf : (Fin N → ℝ) → Fin m → ℝ := fun α i => ∑ j, α j * h j (x i) (y i) -
      (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty (fun l => ∑ j, α j * h j (x i) l)
    let ρh : Fin N → Fin m → ℝ := fun j i =>
      (univ.erase (y i)).inf' univ_nontrivial.erase_nonempty (fun l => h j (x i) (y i) - h j (x i) l)
    let Fmax : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty (fun l => Φ (1 - g α i l))) + ∑ j, Λ j * α j
    let Fsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      ∑ l ∈ univ.erase (y i), Φ (1 - g α i l)) + ∑ j, Λ j * α j
    let Fmaxsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      Φ (1 - ∑ j, α j * ρh j i)) + ∑ j, Λ j * α j
    (∀ α i, Φ (1 - ρf α i) =
      (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty (fun l => Φ (1 - g α i l))) ∧
    (∀ α, (1 / m) * ((univ.filter fun i => ρf α i ≤ 1).card : ℝ) + ∑ j, Λ j * α j ≤ Fmax α) ∧
    (ConvexOn ℝ Set.univ Φ → ConvexOn ℝ Set.univ Fmax) ∧
    (∀ α, Fmax α ≤ Fsum α) ∧
    (∀ α, (∀ j, 0 ≤ α j) → Fmax α ≤ Fmaxsum α) ∧
    (∀ Φ₁ Φ₂ : ℝ → ℝ, Monotone Φ₁ → (∀ u, 0 ≤ Φ₂ u) → (∀ u, Φ u = Φ₁ (Φ₂ u)) →
      ∀ α, Fmax α ≤ (1 / m) * (∑ i, Φ₁ (∑ l ∈ univ.erase (y i), Φ₂ (1 - g α i l))) + ∑ j, Λ j * α j) ∧
    (Fintype.card L = 2 → ∀ α, Fmax α = Fsum α ∧ Fmax α = Fmaxsum α) := by
  intro g ρf ρh Fmax Fsum Fmaxsum
  have hΦ0 : ∀ u, 0 ≤ Φ u := by
    intro u; have := hΦ (-u); rw [neg_neg] at this; split_ifs at this <;> linarith
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have hne : ∀ i, (univ.erase (y i)).Nonempty := fun i => univ_nontrivial.erase_nonempty
  -- monotone maps commute with sup' after a shift
  have hshift : ∀ (s : Finset L) (H : s.Nonempty) (ψ : ℝ → ℝ), Monotone ψ → ∀ (c : ℝ) (B : L → ℝ),
      ψ (c + s.sup' H B) = s.sup' H (fun l => ψ (c + B l)) := by
    intro s H ψ hψ c B
    apply le_antisymm
    · obtain ⟨l0, hl0, hl0e⟩ := exists_mem_eq_sup' H B
      rw [hl0e]; exact le_sup' (fun l => ψ (c + B l)) hl0
    · exact sup'_le H _ (fun l hl => hψ (by linarith [le_sup' B hl]))
  have h1 : ∀ α i, Φ (1 - ρf α i) =
      (univ.erase (y i)).sup' (hne i) (fun l => Φ (1 - g α i l)) := by
    intro α i
    have e1 : 1 - ρf α i = (1 - ∑ j, α j * h j (x i) (y i)) +
        (univ.erase (y i)).sup' (hne i) (fun l => ∑ j, α j * h j (x i) l) := by
      simp only [ρf]; ring
    have e2 : ∀ l, 1 - g α i l = (1 - ∑ j, α j * h j (x i) (y i)) + ∑ j, α j * h j (x i) l := by
      intro l; simp only [g, mul_sub, sum_sub_distrib]; ring
    rw [e1, hshift _ _ Φ hΦm]
    simp_rw [e2]
  -- singleton sup'/inf'
  have hsing : ∀ (s : Finset L) (H : s.Nonempty) (a : L), s = {a} → ∀ F : L → ℝ,
      s.sup' H F = F a ∧ s.inf' H F = F a ∧ ∑ l ∈ s, F l = F a := by
    intro s H a hs F
    have ha : a ∈ s := by rw [hs]; exact mem_singleton_self a
    have hb : ∀ b ∈ s, b = a := by intro b hb; rw [hs] at hb; exact mem_singleton.mp hb
    refine ⟨le_antisymm (sup'_le H _ (fun b hb' => by rw [hb b hb'])) (le_sup' F ha),
      le_antisymm (inf'_le F ha) (le_inf' H _ (fun b hb' => by rw [hb b hb'])), ?_⟩
    rw [hs, sum_singleton]
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- empirical margin loss
    intro α
    simp only [Fmax]
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ hm0
    rw [natCast_card_filter]
    apply sum_le_sum
    intro i _
    rw [← h1]
    have := hΦ (ρf α i - 1)
    rw [neg_sub] at this
    split_ifs at this ⊢ with H1 H2 H2
    · exact this
    · exact absurd (by linarith) H2
    · exact hΦ0 _
    · exact hΦ0 _
  · -- convexity
    intro hconv
    refine ⟨convex_univ, ?_⟩
    intro α _ β _ a b ha hb hab
    have hg : ∀ i l, 1 - g (a • α + b • β) i l = a * (1 - g α i l) + b * (1 - g β i l) := by
      intro i l
      have : g (a • α + b • β) i l = a * g α i l + b * g β i l := by
        simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
        rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; ring
      rw [this]; have : a + b = 1 := hab; nlinarith
    have hterm : ∀ i, (univ.erase (y i)).sup' (hne i) (fun l => Φ (1 - g (a • α + b • β) i l)) ≤
        a * (univ.erase (y i)).sup' (hne i) (fun l => Φ (1 - g α i l)) +
        b * (univ.erase (y i)).sup' (hne i) (fun l => Φ (1 - g β i l)) := by
      intro i
      apply sup'_le
      intro l hl
      rw [hg]
      have hc := hconv.2 (Set.mem_univ (1 - g α i l)) (Set.mem_univ (1 - g β i l)) ha hb hab
      simp only [smul_eq_mul] at hc
      have := le_sup' (fun l => Φ (1 - g α i l)) hl
      have := le_sup' (fun l => Φ (1 - g β i l)) hl
      nlinarith [mul_le_mul_of_nonneg_left (le_sup' (fun l => Φ (1 - g α i l)) hl) ha,
        mul_le_mul_of_nonneg_left (le_sup' (fun l => Φ (1 - g β i l)) hl) hb]
    simp only [Fmax, smul_eq_mul]
    have hlin : ∑ j, Λ j * (a • α + b • β) j = a * ∑ j, Λ j * α j + b * ∑ j, Λ j * β j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; ring
    rw [hlin]
    have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin m))) => hterm i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
    have := mul_le_mul_of_nonneg_left hs hm0
    nlinarith
  · -- Fmax ≤ Fsum
    intro α
    simp only [Fmax, Fsum]
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ hm0
    apply sum_le_sum
    intro i _
    exact sup'_le _ _ (fun l hl => single_le_sum (fun l _ => hΦ0 (1 - g α i l)) hl)
  · -- Fmax ≤ Fmaxsum
    intro α hα
    simp only [Fmax, Fmaxsum]
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ hm0
    apply sum_le_sum
    intro i _
    apply sup'_le
    intro l hl
    apply hΦm
    have : ∑ j, α j * ρh j i ≤ g α i l := by
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (inf'_le (fun l => h j (x i) (y i) - h j (x i) l) hl) (hα j)
    linarith
  · -- Fcompsum
    intro Φ₁ Φ₂ hΦ₁ hΦ₂ hcomp α
    simp only [Fmax]
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ hm0
    apply sum_le_sum
    intro i _
    apply sup'_le
    intro l hl
    rw [hcomp]
    exact hΦ₁ (single_le_sum (fun l _ => hΦ₂ (1 - g α i l)) hl)
  · -- binary case
    intro hcard α
    have hone : ∀ i, ∃ a, univ.erase (y i) = {a} := by
      intro i; apply card_eq_one.mp
      rw [card_erase_of_mem (mem_univ _), card_univ, hcard]
    choose a ha using hone
    have hrow : ∀ i, (univ.erase (y i)).sup' (hne i) (fun l => Φ (1 - g α i l)) =
        Φ (1 - g α i (a i)) := fun i => (hsing _ (hne i) (a i) (ha i) _).1
    constructor
    · simp only [Fmax, Fsum]
      congr 2
      apply sum_congr rfl; intro i _
      rw [hrow, (hsing _ (hne i) (a i) (ha i) _).2.2]
    · simp only [Fmax, Fmaxsum]
      congr 2
      apply sum_congr rfl; intro i _
      rw [hrow]
      congr 2
      apply sum_congr rfl; intro j _
      simp only [ρh]
      rw [(hsing _ (hne i) (a i) (ha i) _).2.1]
