-- Prove2me | solution 1 for RobotMP.W1Hard.lemma_9_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:35:30.30355+00:00
-- url     : https://prove2.me/submissions/cc350b94-a49d-4665-86ce-0e5258c59e56

import Mathlib
import Definitions.hex_fa.hex_30.Def_RobotMP_W1Hard_Bimonotone

open Set RobotMP.W1Hard

namespace Lemma94Aux

abbrev R (T : Set (ℤ × ℤ)) (a b : ℤ × ℤ) : Prop := a ∈ T ∧ b ∈ T ∧ IsUnitStep a b

lemma unit_step {a b : ℤ × ℤ} (h : IsUnitStep a b) :
    ((b.1 = a.1 + 1 ∨ b.1 = a.1 - 1) ∧ b.2 = a.2) ∨
      (b.1 = a.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1)) := by
  unfold IsUnitStep at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_eq (by norm_num)] at h1; omega
  · rw [abs_eq (by norm_num)] at h2; omega

lemma R_symm (T : Set (ℤ × ℤ)) (a b : ℤ × ℤ) (h : R T a b) : R T b a := by
  obtain ⟨ha, hb, h⟩ := h
  refine ⟨hb, ha, ?_⟩
  unfold IsUnitStep at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [abs_sub_comm]; exact h1, h2.symm⟩
  · exact Or.inr ⟨h1.symm, by rw [abs_sub_comm]; exact h2⟩

/-- Discrete intermediate value theorem along a unit-step path. -/
lemma ivt (T : Set (ℤ × ℤ)) (f : ℤ × ℤ → ℤ)
    (hf : ∀ a b, IsUnitStep a b → f b ≤ f a + 1 ∧ f a ≤ f b + 1)
    (p q : ℤ × ℤ) (hp : p ∈ T) (h : Relation.ReflTransGen (R T) p q)
    (h0 : 0 ≤ f p) (h1 : f q ≤ 0) : ∃ r ∈ T, f r = 0 := by
  induction h with
  | refl => exact ⟨p, hp, by omega⟩
  | @tail b c _ hbc ih =>
    by_cases hb : f b ≤ 0
    · exact ih hb
    · obtain ⟨_, hc, hs⟩ := hbc
      have := hf _ _ hs
      exact ⟨c, hc, by omega⟩

lemma line_conn (T : Set (ℤ × ℤ)) (g : ℤ → ℤ × ℤ) (hg : ∀ k, IsUnitStep (g k) (g (k + 1)))
    (lo hi : ℤ) (hle : lo ≤ hi) (hT : ∀ k, lo ≤ k → k ≤ hi → g k ∈ T) :
    Relation.ReflTransGen (R T) (g lo) (g hi) := by
  induction hi, hle using Int.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ n hn ih =>
    exact (ih fun k h1 h2 => hT k h1 (by omega)).tail
      ⟨hT n hn (by omega), hT (n + 1) (by omega) le_rfl, hg n⟩

lemma line_conn' (T : Set (ℤ × ℤ)) (g : ℤ → ℤ × ℤ) (hg : ∀ k, IsUnitStep (g k) (g (k + 1)))
    (u v : ℤ) (hT : ∀ k, min u v ≤ k → k ≤ max u v → g k ∈ T) :
    Relation.ReflTransGen (R T) (g u) (g v) := by
  rcases le_total u v with h | h
  · exact line_conn T g hg u v h fun k h1 h2 => hT k (by omega) (by omega)
  · have := (line_conn T g hg v u h fun k h1 h2 => hT k (by omega) (by omega)).swap
    exact Relation.ReflTransGen.mono (fun a b hab => R_symm T b a hab) _ _ this

/-- A unit-step path from the `(s,t)`-quadrant of `(x,y)` to the opposite one meets column `x`
on the `t`-side or row `y` on the `s`-side. -/
lemma cross (S : Set (ℤ × ℤ)) (x y s t : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (q q' : ℤ × ℤ) (hq : q ∈ S) (h : Relation.ReflTransGen (R S) q q')
    (h0 : 0 ≤ s * (q.1 - x)) (h0' : 0 ≤ t * (q.2 - y))
    (h1 : s * (q'.1 - x) ≤ 0) (h1' : t * (q'.2 - y) ≤ 0) :
    (∃ c, 0 ≤ t * (c - y) ∧ (x, c) ∈ S) ∨ (∃ c, 0 ≤ s * (c - x) ∧ (c, y) ∈ S) := by
  obtain ⟨⟨r1, r2⟩, hr, he⟩ := ivt S (fun r => min (s * (r.1 - x)) (t * (r.2 - y)))
    (fun a b hab => by have := unit_step hab; rcases hs with rfl | rfl <;>
      rcases ht with rfl | rfl <;> omega)
    q q' hq h (by omega) (by omega)
  simp only at he
  by_cases h1 : r1 = x
  · subst h1; exact Or.inl ⟨r2, by omega, hr⟩
  · have h2 : r2 = y := by rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> omega
    subst h2; exact Or.inr ⟨r1, by omega, hr⟩

end Lemma94Aux

open Lemma94Aux in
theorem solution (a₁ b₁ a₂ b₂ : ℤ) (S : Set (ℤ × ℤ)) (hS : S ⊆ Icc a₁ b₁ ×ˢ Icc a₂ b₂)
    (hconn : IsGridConnected S) :
    IsBimonotone (Icc a₁ b₁) (Icc a₂ b₂) S ↔
      ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂,
        IsGridConnected (({x} ×ˢ Icc a₂ b₂) ∩ S) ∧ IsGridConnected ((Icc a₁ b₁ ×ˢ {y}) ∩ S) := by
  constructor
  · intro hB x _ y _
    have hsub := hB.symm.subset
    have key : ∀ p : ℤ × ℤ, ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁.1 ≤ p.1 → p.1 ≤ q₂.1 → q₁.2 ≤ p.2 →
        p.2 ≤ q₂.2 → (q₁.1 = q₂.1 ∨ q₁.2 = q₂.2) → p ∈ S := by
      intro p q₁ h₁ q₂ h₂ hx1 hx2 hy1 hy2 hline
      have m1 := hS h₁
      have m2 := hS h₂
      simp only [mem_prod, mem_Icc] at m1 m2
      have hI : p.1 ∈ Icc a₁ b₁ ∧ p.2 ∈ Icc a₂ b₂ := ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      apply hsub
      rcases hline with h | h
      · exact ⟨⟨⟨⟨hI.1, hI.2, q₂, h₂, hx2, hy2⟩, ⟨hI.1, hI.2, q₁, h₁, by omega, hy1⟩⟩,
          ⟨hI.1, hI.2, q₂, h₂, by omega, hy2⟩⟩, ⟨hI.1, hI.2, q₁, h₁, hx1, hy1⟩⟩
      · exact ⟨⟨⟨⟨hI.1, hI.2, q₂, h₂, hx2, hy2⟩, ⟨hI.1, hI.2, q₂, h₂, hx2, by omega⟩⟩,
          ⟨hI.1, hI.2, q₁, h₁, hx1, by omega⟩⟩, ⟨hI.1, hI.2, q₁, h₁, hx1, hy1⟩⟩
    constructor
    · rintro ⟨px, py⟩ ⟨⟨hpx, -⟩, hp⟩ ⟨qx, qy⟩ ⟨⟨hqx, -⟩, hq⟩
      simp only [mem_singleton_iff] at hpx hqx
      rw [hpx] at hp ⊢
      rw [hqx] at hq ⊢
      refine line_conn' (({x} ×ˢ Icc a₂ b₂) ∩ S) (fun k => (x, k))
        (fun k => Or.inr ⟨rfl, by simp⟩) py qy fun k h1 h2 => ?_
      have hk : (x, k) ∈ S := by
        rcases le_total py qy with h | h
        · exact key (x, k) _ hp _ hq le_rfl le_rfl (by omega) (by omega) (Or.inl rfl)
        · exact key (x, k) _ hq _ hp le_rfl le_rfl (by omega) (by omega) (Or.inl rfl)
      exact ⟨⟨mem_singleton x, (hS hk).2⟩, hk⟩
    · rintro ⟨px, py⟩ ⟨⟨-, hpy⟩, hp⟩ ⟨qx, qy⟩ ⟨⟨-, hqy⟩, hq⟩
      simp only [mem_singleton_iff] at hpy hqy
      rw [hpy] at hp ⊢
      rw [hqy] at hq ⊢
      refine line_conn' ((Icc a₁ b₁ ×ˢ {y}) ∩ S) (fun k => (k, y))
        (fun k => Or.inl ⟨by simp, rfl⟩) px qx fun k h1 h2 => ?_
      have hk : (k, y) ∈ S := by
        rcases le_total px qx with h | h
        · exact key (k, y) _ hp _ hq (by omega) (by omega) le_rfl le_rfl (Or.inr rfl)
        · exact key (k, y) _ hq _ hp (by omega) (by omega) le_rfl le_rfl (Or.inr rfl)
      exact ⟨⟨(hS hk).1, mem_singleton y⟩, hk⟩
  · intro hrc
    apply Subset.antisymm
    · intro p hp
      have m := hS hp
      exact ⟨⟨⟨⟨m.1, m.2, p, hp, le_rfl, le_rfl⟩, ⟨m.1, m.2, p, hp, le_rfl, le_rfl⟩⟩,
        ⟨m.1, m.2, p, hp, le_rfl, le_rfl⟩⟩, ⟨m.1, m.2, p, hp, le_rfl, le_rfl⟩⟩
    rintro ⟨x, y⟩ ⟨⟨⟨⟨hx, hy, q₁, h₁, a1, b1⟩, ⟨-, -, q₂, h₂, a2, b2⟩⟩, ⟨-, -, q₃, h₃, a3, b3⟩⟩,
      ⟨-, -, q₄, h₄, a4, b4⟩⟩
    simp only at a1 b1 a2 b2 a3 b3 a4 b4
    have col : ∀ c d : ℤ, (x, c) ∈ S → (x, d) ∈ S → y ≤ c → d ≤ y → (x, y) ∈ S := by
      intro c d hc hd h1 h2
      obtain ⟨r, ⟨⟨hr1, -⟩, hr⟩, hr2⟩ := ivt (({x} ×ˢ Icc a₂ b₂) ∩ S) (fun r => r.2 - y)
        (fun a b hab => by have := unit_step hab; omega) (x, c) (x, d) ⟨⟨mem_singleton x, (hS hc).2⟩, hc⟩
        ((hrc x hx y hy).1 _ ⟨⟨mem_singleton x, (hS hc).2⟩, hc⟩ _ ⟨⟨mem_singleton x, (hS hd).2⟩, hd⟩)
        (by omega) (by omega)
      simp only [mem_singleton_iff] at hr1
      have : r = (x, y) := Prod.ext hr1 (by omega)
      exact this ▸ hr
    have row : ∀ c d : ℤ, (c, y) ∈ S → (d, y) ∈ S → x ≤ c → d ≤ x → (x, y) ∈ S := by
      intro c d hc hd h1 h2
      obtain ⟨r, ⟨⟨-, hr1⟩, hr⟩, hr2⟩ := ivt ((Icc a₁ b₁ ×ˢ {y}) ∩ S) (fun r => r.1 - x)
        (fun a b hab => by have := unit_step hab; omega) (c, y) (d, y) ⟨⟨(hS hc).1, mem_singleton y⟩, hc⟩
        ((hrc x hx y hy).2 _ ⟨⟨(hS hc).1, mem_singleton y⟩, hc⟩ _ ⟨⟨(hS hd).1, mem_singleton y⟩, hd⟩)
        (by omega) (by omega)
      simp only [mem_singleton_iff] at hr1
      have : r = (x, y) := Prod.ext (by omega) hr1
      exact this ▸ hr
    have A := cross S x y 1 1 (Or.inl rfl) (Or.inl rfl) q₁ q₄ h₁ (hconn _ h₁ _ h₄)
      (by omega) (by omega) (by omega) (by omega)
    have B := cross S x y (-1) (-1) (Or.inr rfl) (Or.inr rfl) q₄ q₁ h₄ (hconn _ h₄ _ h₁)
      (by omega) (by omega) (by omega) (by omega)
    have C := cross S x y 1 (-1) (Or.inl rfl) (Or.inr rfl) q₂ q₃ h₂ (hconn _ h₂ _ h₃)
      (by omega) (by omega) (by omega) (by omega)
    have D := cross S x y (-1) 1 (Or.inr rfl) (Or.inl rfl) q₃ q₂ h₃ (hconn _ h₃ _ h₂)
      (by omega) (by omega) (by omega) (by omega)
    by_cases hU : ∃ c, y ≤ c ∧ (x, c) ∈ S
    · obtain ⟨c, hc, mc⟩ := hU
      by_cases hD : ∃ d, d ≤ y ∧ (x, d) ∈ S
      · obtain ⟨d, hd, md⟩ := hD
        exact col c d mc md hc hd
      · obtain ⟨l, hl, ml⟩ : ∃ d, d ≤ x ∧ (d, y) ∈ S := by
          rcases B with ⟨d, h, m⟩ | ⟨d, h, m⟩
          · exact absurd ⟨d, by omega, m⟩ hD
          · exact ⟨d, by omega, m⟩
        obtain ⟨r, hr, mr⟩ : ∃ d, x ≤ d ∧ (d, y) ∈ S := by
          rcases C with ⟨d, h, m⟩ | ⟨d, h, m⟩
          · exact absurd ⟨d, by omega, m⟩ hD
          · exact ⟨d, by omega, m⟩
        exact row r l mr ml hr hl
    · obtain ⟨r, hr, mr⟩ : ∃ d, x ≤ d ∧ (d, y) ∈ S := by
        rcases A with ⟨d, h, m⟩ | ⟨d, h, m⟩
        · exact absurd ⟨d, by omega, m⟩ hU
        · exact ⟨d, by omega, m⟩
      obtain ⟨l, hl, ml⟩ : ∃ d, d ≤ x ∧ (d, y) ∈ S := by
        rcases D with ⟨d, h, m⟩ | ⟨d, h, m⟩
        · exact absurd ⟨d, by omega, m⟩ hU
        · exact ⟨d, by omega, m⟩
      exact row r l mr ml hr hl
