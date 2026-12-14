-- Prove2me | solution 1 for FiniteGroupTesting.LinearQuery.Supplement.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:22:25.811922+00:00
-- url     : https://prove2.me/submissions/166c6259-a06d-4711-8be0-ff235cbd1dd3

import Definitions.hex_7e.hex_9f.Def_FiniteGroupTesting_LinearQuery_Supplement_Dictionary

set_option autoImplicit false

open FiniteGroupTesting.LinearQuery.Supplement

namespace P2M_18f07a37

open FiniteGroupTesting.LinearQuery.Supplement

theorem powerValue_eq_pow {G : Type*} [Monoid G] (s : G) :
    ∀ q : ℕ, 1 ≤ q → powerValue (· * ·) s q = s ^ q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    rw [powerValue]
    split_ifs with h1 h2
    · have : q = 1 := by omega
      subst this; simp
    · have := ih (q / 2) (by omega) (by omega)
      simp only [this]
      rw [← pow_add]; congr 1; omega
    · have := ih (q / 2) (by omega) (by omega)
      simp only [this]
      rw [← pow_add, ← pow_succ]; congr 1; omega

theorem powerValue_card_sub_one {G : Type*} [Group G] [Fintype G] (s : G) :
    powerValue (· * ·) s (Fintype.card G - 1) = s⁻¹ := by
  rcases Nat.lt_or_ge (Fintype.card G) 2 with h | h
  · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim _ _
  · rw [powerValue_eq_pow s _ (by omega)]
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    rw [Nat.sub_add_cancel (by omega)]
    exact pow_card_eq_one

theorem theta_visible {G H : Type*} [Group G] [Fintype G] [Group H] {k : ℕ}
    (s : Fin k → G) (θ : G ≃* H) (j : Signed k) :
    θ (visibleSigned (· * ·) (Fintype.card G) s j) = signedMark (fun i => θ (s i)) j := by
  obtain ⟨i, b⟩ := j
  cases b <;> simp [visibleSigned, signedMark, powerValue_card_sub_one]

theorem walk_map {G H : Type*} [Group G] [Group H] {k : ℕ} (u : Signed k → G)
    (v : Signed k → H) (θ : G ≃* H)
    (huv : ∀ j, θ (u j) = v j) (d₀ : G) (ξ : List (Signed k)) :
    walk (· * ·) v (θ d₀) ξ = (walk (· * ·) u d₀ ξ).map θ := by
  induction ξ generalizing d₀ with
  | nil => simp [walk]
  | cons j l ih =>
    simp only [walk, List.scanl_cons, List.map_cons] at ih ⊢
    rw [← huv j, ← map_mul, ih]

theorem equalityPattern_map {G H : Type*} (ds : List G) (θ : G → H)
    (hθ : Function.Injective θ) :
    equalityPattern ds (ds.map θ) := by
  refine ⟨by simp, ?_⟩
  intro r s
  simp [hθ.eq_iff]

theorem firstHit_spec {G : Type*} [Group G] [DecidableEq G] {k : ℕ} (u : Signed k → G)
    (D : List G) :
    ∀ (w : List (Signed k)) (x d : G) (word : List (Signed k)),
      firstHit (· * ·) u D x w = some (d, word) →
      d ∈ D ∧ d = x * (word.map u).prod := by
  intro w
  induction w with
  | nil =>
    intro x d word h
    simp only [firstHit] at h
    split_ifs at h with hx
    · simp at h; obtain ⟨rfl, rfl⟩ := h; simp [hx]
  | cons j rest ih =>
    intro x d word h
    simp only [firstHit] at h
    split_ifs at h with hx
    · simp at h; obtain ⟨rfl, rfl⟩ := h; simp [hx]
    · obtain ⟨⟨d', word'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      simp at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨hd, hd'⟩ := ih _ _ _ h1
      refine ⟨hd, ?_⟩
      simp [hd', mul_assoc]

theorem mem_zip_map {G H : Type*} (ds : List G) (θ : G → H) :
    ∀ p ∈ ds.zip (ds.map θ), p.2 = θ p.1 := by
  induction ds with
  | nil => simp
  | cons x l ih =>
    intro p hp
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih p hp

theorem dictionaryValue_map {G H : Type*} [DecidableEq G] (ds : List G) (θ : G → H)
    (d : G) (h : H) :
    dictionaryValue ds (ds.map θ) d = some h → h = θ d := by
  intro hd
  unfold dictionaryValue at hd
  obtain ⟨⟨d', h'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hd
  simp at h2
  subst h2
  have hmem := List.mem_of_find?_eq_some h1
  have hpred := List.find?_some h1
  simp at hpred
  have := mem_zip_map ds θ _ hmem
  simp at this
  rw [this, hpred]

end P2M_18f07a37

open P2M_18f07a37

theorem solution {G H : Type} [Group G] [Fintype G] [DecidableEq G]
    [Group H] [DecidableEq H] {k : ℕ} (s : Fin k → G) (d₀ : G)
    (ξ σ : List (Signed k)) (θ : G ≃* H) :
    let u := visibleSigned (· * ·) (Fintype.card G) s
    let a := fun i => θ (s i)
    let ds := walk (· * ·) u d₀ ξ
    let hs := walk (· * ·) (signedMark a) (θ d₀) ξ
    equalityPattern ds hs ∧
      ∀ x h, locator (· * ·) u ds hs a σ x = some h → h = θ x := by
  intro u a ds hs
  have huv : ∀ j, θ (u j) = signedMark a j := fun j => theta_visible s θ j
  have hhs : hs = ds.map θ := walk_map u (signedMark a) θ huv d₀ ξ
  refine ⟨?_, ?_⟩
  · rw [hhs]; exact equalityPattern_map ds θ θ.injective
  · intro x h hloc
    have key : ∀ hit, firstHit (· * ·) u ds x σ = hit →
        interpretHit ds hs a hit = some h → h = θ x := by
      intro hit hhit hint
      match hit with
      | none => simp [interpretHit] at hint
      | some (d, word) =>
        simp only [interpretHit] at hint
        obtain ⟨h', hdict, rfl⟩ := Option.map_eq_some_iff.mp hint
        rw [hhs] at hdict
        have hh' := dictionaryValue_map ds θ d h' hdict
        obtain ⟨_, hdeq⟩ := firstHit_spec u ds σ x d word hhit
        subst hh'
        rw [hdeq]
        have hprod : (word.map (signedMark a)).prod = θ (word.map u).prod := by
          rw [map_list_prod, List.map_map]
          congr 1
          apply List.map_congr_left
          intro j _
          simp [huv]
        rw [hprod, map_mul, mul_inv_cancel_right]
    exact key _ rfl hloc

