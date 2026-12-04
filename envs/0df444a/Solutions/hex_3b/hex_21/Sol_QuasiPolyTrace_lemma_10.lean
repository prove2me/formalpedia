-- Prove2me | solution 1 for QuasiPolyTrace.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:14:23.223265+00:00
-- url     : https://prove2.me/submissions/eaf13275-d2c0-4e28-b6b9-28269a19d036

import Mathlib

open scoped Real

namespace QPTLemma10

/-- Among `γ - 2` consecutive integers some `c` has all four shifts `c + sᵢ` in `S`. -/
lemma exists_avoid {γ : ℕ} {S : Finset ℤ}
    (hc : 4 * ((Finset.Icc (-(γ : ℤ)) γ) \ S).card + 4 ≤ γ)
    (lo s1 s2 s3 s4 : ℤ)
    (h1 : -(γ : ℤ) ≤ lo + s1 ∧ lo + γ - 3 + s1 ≤ γ) (h2 : -(γ : ℤ) ≤ lo + s2 ∧ lo + γ - 3 + s2 ≤ γ)
    (h3 : -(γ : ℤ) ≤ lo + s3 ∧ lo + γ - 3 + s3 ≤ γ) (h4 : -(γ : ℤ) ≤ lo + s4 ∧ lo + γ - 3 + s4 ≤ γ) :
    ∃ c, lo ≤ c ∧ c ≤ lo + γ - 3 ∧ c + s1 ∈ S ∧ c + s2 ∈ S ∧ c + s3 ∈ S ∧ c + s4 ∈ S := by
  by_contra hne
  push Not at hne
  set M := (Finset.Icc (-(γ : ℤ)) γ) \ S with hM
  have hsub : Finset.Icc lo (lo + γ - 3) ⊆
      M.image (· - s1) ∪ M.image (· - s2) ∪ M.image (· - s3) ∪ M.image (· - s4) := by
    intro c hc'
    rw [Finset.mem_Icc] at hc'
    simp only [Finset.mem_union, Finset.mem_image, hM, Finset.mem_sdiff, Finset.mem_Icc]
    by_cases a1 : c + s1 ∈ S
    · by_cases a2 : c + s2 ∈ S
      · by_cases a3 : c + s3 ∈ S
        · exact Or.inr ⟨c + s4, ⟨⟨by omega, by omega⟩, hne c hc'.1 hc'.2 a1 a2 a3⟩, by ring⟩
        · exact Or.inl (Or.inr ⟨c + s3, ⟨⟨by omega, by omega⟩, a3⟩, by ring⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨c + s2, ⟨⟨by omega, by omega⟩, a2⟩, by ring⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨c + s1, ⟨⟨by omega, by omega⟩, a1⟩, by ring⟩))
  have hle := Finset.card_le_card hsub
  have hI : (Finset.Icc lo (lo + γ - 3)).card = γ - 2 := by
    rw [Int.card_Icc]; omega
  have u1 := Finset.card_union_le (M.image (· - s1) ∪ M.image (· - s2) ∪ M.image (· - s3))
    (M.image (· - s4))
  have u2 := Finset.card_union_le (M.image (· - s1) ∪ M.image (· - s2)) (M.image (· - s3))
  have u3 := Finset.card_union_le (M.image (· - s1)) (M.image (· - s2))
  have i1 := Finset.card_image_le (s := M) (f := (· - s1))
  have i2 := Finset.card_image_le (s := M) (f := (· - s2))
  have i3 := Finset.card_image_le (s := M) (f := (· - s3))
  have i4 := Finset.card_image_le (s := M) (f := (· - s4))
  omega

end QPTLemma10

open QPTLemma10 in
theorem solution (γ : ℕ) (hγ : 0 < γ) (S : Finset ℤ) (hS : S ⊆ Finset.Icc (-(γ : ℤ)) γ)
    (hcount : (((Finset.Icc (-(γ : ℤ)) γ) \ S).card : ℝ) ≤ (γ : ℝ) / 4 - 1)
    (δ : ℝ) (hδ : 0 < δ) (H : ℤ → AddCircle (2 * π))
    (hH : ∀ x y : ℤ, x ∈ S → y ∈ S → x + y ∈ S → ‖H x + H y - H (x + y)‖ ≤ δ) :
    ∃ α : ℝ, ∀ x ∈ S, |(x : ℝ)| ≤ (γ : ℝ) / 2 →
      ‖H x - ((α * x : ℝ) : AddCircle (2 * π))‖ ≤ 12 * γ * δ := by
  have hc : 4 * ((Finset.Icc (-(γ : ℤ)) γ) \ S).card + 4 ≤ γ := by
    have : ((4 * ((Finset.Icc (-(γ : ℤ)) γ) \ S).card + 4 : ℕ) : ℝ) ≤ γ := by
      push_cast; linarith
    exact_mod_cast this
  have mem : ∀ {z : ℤ}, z ∈ S → -(γ : ℤ) ≤ z ∧ z ≤ γ := fun hz => Finset.mem_Icc.mp (hS hz)
  -- transfer: the difference over a step `K` is nearly the same at two base points
  have transfer : ∀ c c' K : ℤ, c ∈ S → c + K ∈ S → c' ∈ S → c' + K ∈ S → c + c' + K ∈ S →
      ‖(H (c + K) - H c) - (H (c' + K) - H c')‖ ≤ 2 * δ := by
    intro c c' K h1 h2 h3 h4 h5
    have e1 := hH (c + K) c' h2 h3 (by rwa [show c + K + c' = c + c' + K by ring])
    have e2 := hH c (c' + K) h1 h4 (by rwa [show c + (c' + K) = c + c' + K by ring])
    rw [show c + K + c' = c + c' + K by ring] at e1
    rw [show c + (c' + K) = c + c' + K by ring] at e2
    calc ‖(H (c + K) - H c) - (H (c' + K) - H c')‖
        = ‖(H (c + K) + H c' - H (c + c' + K)) - (H c + H (c' + K) - H (c + c' + K))‖ := by
          congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 * δ := by linarith
  -- base pair `a0, a0 + 1` with `a0 ≤ -1`
  obtain ⟨a0', -, ha0le, ha0, ha1, -, -⟩ := exists_avoid hc (-(γ : ℤ)) 0 1 0 1
    (by omega) (by omega) (by omega) (by omega)
  rw [add_zero] at ha0
  set A := H (a0' + 1) - H a0' with hA
  have L2 : ∀ c : ℤ, c ≤ -1 → c ∈ S → c + 1 ∈ S → ‖(H (c + 1) - H c) - A‖ ≤ 4 * δ := by
    intro c hcle h0 h1
    obtain ⟨c', -, -, g0, g1, g2, g3⟩ := exists_avoid hc (-1) 0 1 (c + 1) (a0' + 1)
      (by omega) (by omega) (by have := mem h0; omega) (by have := mem ha0; omega)
    rw [add_zero] at g0
    have t1 := transfer c c' 1 h0 h1 g0 g1 (by rwa [show c + c' + 1 = c' + (c + 1) by ring])
    have t2 := transfer c' a0' 1 g0 g1 ha0 ha1 (by rwa [show c' + a0' + 1 = c' + (a0' + 1) by ring])
    calc ‖(H (c + 1) - H c) - A‖
        = ‖((H (c + 1) - H c) - (H (c' + 1) - H c')) + ((H (c' + 1) - H c') - A)‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ 4 * δ := by rw [hA]; linarith
  have Q1 : ∀ c : ℤ, c ∈ S → c + 1 ∈ S → ‖(H (c + 1) - H c) - A‖ ≤ 6 * δ := by
    intro c h0 h1
    rcases le_or_gt c (-1) with hcle | hcpos
    · linarith [L2 c hcle h0 h1]
    obtain ⟨c', -, hc'le, g0, g1, g2, -⟩ := exists_avoid hc (-(γ : ℤ)) 0 1 (c + 1) (c + 1)
      (by omega) (by omega) (by have := mem h1; omega) (by have := mem h1; omega)
    rw [add_zero] at g0
    have t1 := transfer c c' 1 h0 h1 g0 g1 (by rwa [show c + c' + 1 = c' + (c + 1) by ring])
    have t2 := L2 c' (by omega) g0 g1
    calc ‖(H (c + 1) - H c) - A‖
        = ‖((H (c + 1) - H c) - (H (c' + 1) - H c')) + ((H (c' + 1) - H c') - A)‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ 6 * δ := by linarith
  have Q : ∀ k : ℕ, k ≤ γ → ∀ c : ℤ, c ∈ S → c + k ∈ S →
      ‖(H (c + k) - H c) - (k : ℤ) • A‖ ≤ 8 * k * δ := by
    intro k
    induction k with
    | zero => intro _ c _ _; simp
    | succ k ih =>
      intro hk c h0 h1
      push_cast at h1 ⊢
      obtain ⟨c', -, -, g0, g1, g2, g3⟩ := exists_avoid hc (min (-((k : ℤ) + 1)) (-(c + (k + 1))))
        0 k (k + 1) (c + (k + 1))
        (by have := mem h0; have := mem h1; omega) (by have := mem h0; have := mem h1; omega)
        (by have := mem h0; have := mem h1; omega) (by have := mem h0; have := mem h1; omega)
      rw [add_zero] at g0
      have t1 := transfer c c' ((k : ℤ) + 1) h0 h1 g0 g2
        (by rwa [show c + c' + ((k : ℤ) + 1) = c' + (c + (k + 1)) by ring])
      have t2 := ih (by omega) c' g0 g1
      have t3 := Q1 (c' + k) g1 (by rwa [add_assoc])
      calc ‖(H (c + (k + 1)) - H c) - ((k : ℤ) + 1) • A‖
          = ‖((H (c + (k + 1)) - H c) - (H (c' + (k + 1)) - H c'))
              + ((H (c' + k) - H c') - (k : ℤ) • A) + ((H (c' + k + 1) - H (c' + k)) - A)‖ := by
            rw [show c' + ((k : ℤ) + 1) = c' + k + 1 by ring, add_zsmul, one_zsmul]; congr 1; abel
        _ ≤ _ := norm_add₃_le
        _ ≤ 8 * ((k : ℝ) + 1) * δ := by linarith
  obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective A
  refine ⟨α, fun x hx hxle => ?_⟩
  have hcoe : ((α * x : ℝ) : AddCircle (2 * π)) = x • A := by
    rw [← hα, show α * (x : ℝ) = x • α by rw [zsmul_eq_mul]; ring]
    rfl
  rw [hcoe]
  have h2x : 2 * |x| ≤ γ := by
    have : ((2 * |x| : ℤ) : ℝ) ≤ ((γ : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hxm := mem hx
  obtain ⟨c, -, -, g0, g1, -, -⟩ := exists_avoid hc (min 0 (-x)) 0 x 0 x
    (by omega) (by omega) (by omega) (by omega)
  rw [add_zero] at g0
  have e := hH x c hx g0 (by rwa [add_comm])
  have hγ1 : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  rcases le_or_gt 0 x with hx0 | hx0
  · have q := Q x.toNat (by omega) c g0 (by rwa [Int.toNat_of_nonneg hx0])
    rw [Int.toNat_of_nonneg hx0] at q
    have hk : ((x.toNat : ℕ) : ℝ) * 2 ≤ γ := by
      have : ((x.toNat : ℤ) : ℝ) * 2 ≤ γ := by
        rw [Int.toNat_of_nonneg hx0]
        have : ((2 * x : ℤ) : ℝ) ≤ ((γ : ℤ) : ℝ) := by
          exact_mod_cast (by rw [abs_of_nonneg hx0] at h2x; exact h2x)
        push_cast at this ⊢; linarith
      exact_mod_cast this
    calc ‖H x - x • A‖
        = ‖(H x + H c - H (x + c)) + ((H (c + x) - H c) - x • A)‖ := by
          rw [add_comm c x]; congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ 12 * γ * δ := by nlinarith
  · have q := Q (-x).toNat (by omega) (c + x) g1
      (by rw [Int.toNat_of_nonneg (by omega)]; rwa [show c + x + -x = c by ring])
    rw [Int.toNat_of_nonneg (by omega), show c + x + -x = c by ring] at q
    have hk : (((-x).toNat : ℕ) : ℝ) * 2 ≤ γ := by
      have : (((-x).toNat : ℤ) : ℝ) * 2 ≤ γ := by
        rw [Int.toNat_of_nonneg (by omega)]
        have : ((2 * -x : ℤ) : ℝ) ≤ ((γ : ℤ) : ℝ) := by
          exact_mod_cast (by rw [abs_of_neg hx0] at h2x; exact h2x)
        push_cast at this ⊢; linarith
      exact_mod_cast this
    calc ‖H x - x • A‖
        = ‖(H x + H c - H (x + c)) - ((H c - H (c + x)) - (-x) • A)‖ := by
          rw [add_comm c x, neg_zsmul]; congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 12 * γ * δ := by nlinarith
