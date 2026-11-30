-- Prove2me | solution 1 for RecGaussColoring.Main.DN.distinct_nbrs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:23:29.0203+00:00
-- url     : https://prove2.me/submissions/c370788a-1a64-461a-8399-26e66cac78b1

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN3

open RecGaussColoring.Main RecGaussColoring.Main.DN

/-- Bonferroni-type lower bound for the neighbourhood of a set. -/
lemma bonf (I : Graph3) (Ψ : ℕ) (hcn : ∀ u v : Fin I.n, u ≠ v → (nb I u ∩ nb I v).card ≤ Ψ)
    (U A : Finset (Fin I.n)) :
    (∑ a ∈ A, (deg I U a : ℝ)) - (A.card : ℝ) * ((A.card : ℝ) - 1) / 2 * Ψ
      ≤ ((nbSetIn I U A).card : ℝ) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    have hset : nbSetIn I U (insert a A) = nbSetIn I U A ∪ nbIn I U a := by
      ext y
      simp only [nbSetIn, nbIn, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hy, x, hx, hxy⟩
        rcases hx with rfl | hx
        · exact Or.inr ⟨hy, hxy⟩
        · exact Or.inl ⟨hy, x, hx, hxy⟩
      · rintro (⟨hy, x, hx, hxy⟩ | ⟨hy, hxy⟩)
        · exact ⟨hy, x, Or.inr hx, hxy⟩
        · exact ⟨hy, a, Or.inl rfl, hxy⟩
    have hsub : nbSetIn I U A ∩ nbIn I U a ⊆ A.biUnion (fun b => nb I a ∩ nb I b) := by
      intro y hy
      simp only [nbSetIn, nbIn, Finset.mem_inter, Finset.mem_filter] at hy
      obtain ⟨⟨_, b, hb, hby⟩, _, hay⟩ := hy
      simp only [Finset.mem_biUnion, nb, nbIn, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨b, hb, hay, hby⟩
    have hinter : ((nbSetIn I U A ∩ nbIn I U a).card : ℝ) ≤ A.card * Ψ := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_biUnion_le (s := A) (t := fun b => nb I a ∩ nb I b)
      have h3 : ∑ b ∈ A, (nb I a ∩ nb I b).card ≤ ∑ _b ∈ A, Ψ := by
        apply Finset.sum_le_sum
        intro b hb
        exact hcn a b (fun h => ha (h ▸ hb))
      simp only [Finset.sum_const, smul_eq_mul] at h3
      have : (nbSetIn I U A ∩ nbIn I U a).card ≤ A.card * Ψ := le_trans h1 (le_trans h2 h3)
      exact_mod_cast this
    have hcard := Finset.card_union_add_card_inter (nbSetIn I U A) (nbIn I U a)
    have hcardR : ((nbSetIn I U A ∪ nbIn I U a).card : ℝ) + (nbSetIn I U A ∩ nbIn I U a).card
        = (nbSetIn I U A).card + (nbIn I U a).card := by exact_mod_cast hcard
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hset]
    have hdeg : (deg I U a : ℝ) = (nbIn I U a).card := rfl
    have hk : ((A.card : ℝ) + 1) * (((A.card : ℝ) + 1) - 1) / 2 * Ψ
        = (A.card : ℝ) * ((A.card : ℝ) - 1) / 2 * Ψ + A.card * Ψ := by ring
    push_cast
    rw [hk]
    linarith

/-- Among `m ≤ |Z|` elements one can choose `m` whose `f`-sum is at least `m/|Z|` of the total. -/
lemma exists_sub_avg {α : Type} [DecidableEq α] (f : α → ℝ) :
    ∀ (k : ℕ) (Z : Finset α) (m : ℕ), Z.card = m + k →
      ∃ A ⊆ Z, A.card = m ∧ (m : ℝ) * (∑ z ∈ Z, f z) ≤ (Z.card : ℝ) * ∑ a ∈ A, f a := by
  intro k
  induction k with
  | zero =>
    intro Z m hZ
    refine ⟨Z, subset_refl _, by simpa using hZ, ?_⟩
    rw [hZ]; simp
  | succ k ih =>
    intro Z m hZ
    have hne : Z.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨z0, hz0, hmin⟩ := Finset.exists_min_image Z f hne
    have hcard' : (Z.erase z0).card = m + k := by
      rw [Finset.card_erase_of_mem hz0]; omega
    obtain ⟨A, hA, hAc, hAs⟩ := ih (Z.erase z0) m hcard'
    refine ⟨A, hA.trans (Finset.erase_subset _ _), hAc, ?_⟩
    have hsum : ∑ z ∈ Z, f z = ∑ z ∈ Z.erase z0, f z + f z0 := by
      rw [← Finset.sum_erase_add _ _ hz0]
    have h2 : ((m + k : ℕ) : ℝ) * f z0 ≤ ∑ z ∈ Z.erase z0, f z := by
      have := Finset.card_nsmul_le_sum (Z.erase z0) f (f z0)
        (fun z hz => hmin z (Finset.mem_of_mem_erase hz))
      rw [hcard', nsmul_eq_mul] at this
      exact this
    rw [hcard'] at hAs
    rw [hsum, hZ]
    push_cast at hAs h2 ⊢
    set S' := ∑ z ∈ Z.erase z0, f z
    set SA := ∑ a ∈ A, f a
    have hm : (0 : ℝ) ≤ m := by positivity
    rcases Nat.eq_zero_or_pos (m + k) with h0 | hpos
    · have hm0 : m = 0 := by omega
      subst hm0
      have hk0 : k = 0 := by omega
      subst hk0
      have : A = ∅ := Finset.card_eq_zero.mp hAc
      subst this
      simp [SA]
    · have hpos' : (0 : ℝ) < (m : ℝ) + k := by exact_mod_cast hpos
      have e1 := mul_le_mul_of_nonneg_left h2 hm
      have e2 := mul_le_mul_of_nonneg_left hAs (by positivity : (0 : ℝ) ≤ (m : ℝ) + k + 1)
      have key : ((m : ℝ) + k) * ((m : ℝ) * (S' + f z0)) ≤ ((m : ℝ) + k) * (((m : ℝ) + k + 1) * SA) := by
        nlinarith
      have := le_of_mul_le_mul_left key hpos'
      linarith

end RecGaussColoring.Main.DN3

open RecGaussColoring.Main RecGaussColoring.Main.DN RecGaussColoring.Main.DN3

theorem solution (I : Graph3) (Ψ : ℕ)
    (hcn : ∀ u v : Fin I.n, u ≠ v → (nb I u ∩ nb I v).card ≤ Ψ)
    (Z U : Finset (Fin I.n)) (hZ : Z.Nonempty) :
    min ((∑ z ∈ Z, (deg I U z : ℝ)) / Z.card / Ψ) (Z.card : ℝ) *
        ((∑ z ∈ Z, (deg I U z : ℝ)) / Z.card) / 2 ≤ ((nbSetIn I U Z).card : ℝ) := by
  set D := ∑ z ∈ Z, (deg I U z : ℝ) with hD
  have hc : (0 : ℝ) < Z.card := by exact_mod_cast Finset.card_pos.mpr hZ
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun _ _ => by positivity)
  set d := D / Z.card with hd
  have hd0 : 0 ≤ d := div_nonneg hD0 hc.le
  set x := min (d / Ψ) (Z.card : ℝ) with hx
  have hcard0 : (0 : ℝ) ≤ (nbSetIn I U Z).card := by positivity
  rcases le_or_gt x 0 with hx0 | hx0
  · have : x * d / 2 ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hx0 hd0
      linarith
    linarith
  · have hΨ : (0 : ℝ) < Ψ := by
      rcases Nat.eq_zero_or_pos Ψ with h | h
      · exfalso
        have : x ≤ 0 := by
          rw [hx]; simp [h]
        linarith
      · exact_mod_cast h
    set m := ⌈x⌉₊ with hm
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [hm, Nat.ceil_eq_zero] at h; linarith)
    have hmZ : m ≤ Z.card := Nat.ceil_le.mpr (min_le_right _ _)
    have hmx : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
    have hxm : x ≤ (m : ℝ) := Nat.le_ceil x
    obtain ⟨A, hAZ, hAc, hAs⟩ :=
      exists_sub_avg (fun z => (deg I U z : ℝ)) (Z.card - m) Z m (by omega)
    have hSA : (m : ℝ) * d ≤ ∑ a ∈ A, (deg I U a : ℝ) := by
      rw [hd, mul_div_assoc']
      rw [div_le_iff₀ hc]
      linarith
    have hb := bonf I Ψ hcn U A
    rw [hAc] at hb
    have hmono : (nbSetIn I U A).card ≤ (nbSetIn I U Z).card := by
      apply Finset.card_le_card
      intro y hy
      simp only [nbSetIn, Finset.mem_filter] at hy ⊢
      obtain ⟨hy, x, hx, hxy⟩ := hy
      exact ⟨hy, x, hAZ hx, hxy⟩
    have hmonoR : ((nbSetIn I U A).card : ℝ) ≤ (nbSetIn I U Z).card := by exact_mod_cast hmono
    have hxd : x ≤ d / Ψ := min_le_left _ _
    have hmΨ : ((m : ℝ) - 1) * Ψ ≤ d := by
      have : (m : ℝ) - 1 ≤ d / Ψ := by linarith
      calc ((m : ℝ) - 1) * Ψ ≤ d / Ψ * Ψ := mul_le_mul_of_nonneg_right this hΨ.le
        _ = d := div_mul_cancel₀ d hΨ.ne'
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have hpair : (m : ℝ) * ((m : ℝ) - 1) / 2 * Ψ ≤ m * d / 2 := by
      have := mul_le_mul_of_nonneg_left hmΨ hm0
      nlinarith
    have hfin : x * d / 2 ≤ m * d / 2 := by
      have := mul_le_mul_of_nonneg_right hxm hd0
      linarith
    linarith
