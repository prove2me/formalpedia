-- Prove2me | solution 1 for CitySigma.or_complete
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:25:13.867486+00:00
-- url     : https://prove2.me/submissions/abcc5a51-c613-4ddb-b431-badb2a3c2e2d

import Mathlib
import Definitions.hex_13.hex_71.Def_CitySigma

-- ===== SigmaLemmas =====

namespace CitySigma

theorem prob_eq_natCard {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (Nat.card {x // E x} : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  unfold prob
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

theorem prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun ω => E (e ω)) = prob E := by
  rw [prob_eq_natCard, prob_eq_natCard, Fintype.card_congr e,
    Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))]

theorem prob_prod {α β : Type*} [Fintype α] [Fintype β] (E : α → Prop) (F : β → Prop) :
    prob (fun p : α × β => E p.1 ∧ F p.2) = prob E * prob F := by
  rw [prob_eq_natCard, prob_eq_natCard, prob_eq_natCard,
    Nat.card_congr (Equiv.subtypeProdEquivProd (p := E) (q := F)), Nat.card_prod,
    Fintype.card_prod]
  push_cast
  rw [div_mul_div_comm]

theorem prob_true {α : Type*} [Fintype α] [Nonempty α] :
    prob (fun _ : α => True) = 1 := by
  rw [prob_eq_natCard, Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),
    Nat.card_eq_fintype_card]
  have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  exact div_self this.ne'

theorem prob_eq_const {α : Type*} [Fintype α] (c₀ : α) :
    prob (fun d : α => d = c₀) = 1 / (Fintype.card α : ℝ) := by
  rw [prob_eq_natCard]
  congr 1
  simp

theorem prob_prod3 {α₁ α₂ α₃ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (E₁ : α₁ → Prop) (E₂ : α₂ → Prop) (E₃ : α₃ → Prop) :
    prob (fun p : α₁ × α₂ × α₃ => E₁ p.1 ∧ E₂ p.2.1 ∧ E₃ p.2.2) =
      prob E₁ * prob E₂ * prob E₃ := by
  have h1 := prob_prod E₁ (fun q : α₂ × α₃ => E₂ q.1 ∧ E₃ q.2)
  have h2 := prob_prod E₂ E₃
  rw [h1, h2]; ring

theorem prob_prod5 {α₁ α₂ α₃ α₄ α₅ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [Fintype α₄] [Fintype α₅]
    (E₁ : α₁ → Prop) (E₂ : α₂ → Prop) (E₃ : α₃ → Prop) (E₄ : α₄ → Prop) (E₅ : α₅ → Prop) :
    prob (fun p : α₁ × α₂ × α₃ × α₄ × α₅ =>
      E₁ p.1 ∧ E₂ p.2.1 ∧ E₃ p.2.2.1 ∧ E₄ p.2.2.2.1 ∧ E₅ p.2.2.2.2) =
      prob E₁ * prob E₂ * prob E₃ * prob E₄ * prob E₅ := by
  have h1 := prob_prod E₁ (fun q : α₂ × α₃ × α₄ × α₅ =>
    E₂ q.1 ∧ E₃ q.2.1 ∧ E₄ q.2.2.1 ∧ E₅ q.2.2.2)
  have h2 := prob_prod3 E₂ E₃ (fun q : α₄ × α₅ => E₄ q.1 ∧ E₅ q.2)
  have h3 := prob_prod E₄ E₅
  rw [h1, h2, h3]; ring

end CitySigma

-- ===== SigmaOr =====

namespace CitySigma

theorem or_complete {Ch : Type} [Fintype Ch] [AddCommGroup Ch] (S₁ S₂ : SigmaProtocol Ch)
    (hc₁ : S₁.Complete) (hc₂ : S₂.Complete) (hs₁ : S₁.SimAccepts) (hs₂ : S₂.SimAccepts) :
    (orSigma S₁ S₂).Complete ∧ (orSigma S₁ S₂).SimAccepts := by
  refine ⟨?_, ?_⟩
  · intro x w hw ρ c
    cases w with
    | inl w₁ =>
      have hw₁ : S₁.Rel x.1 w₁ := hw
      simp only [orSigma, Bool.and_eq_true, sub_sub_cancel]
      exact ⟨hc₁ _ _ hw₁ _ _, hs₂ _ _ _⟩
    | inr w₂ =>
      have hw₂ : S₂.Rel x.2 w₂ := hw
      simp only [orSigma, Bool.and_eq_true]
      exact ⟨hs₁ _ _ _, hc₂ _ _ hw₂ _ _⟩
  · intro x c s
    simp only [orSigma, Bool.and_eq_true]
    exact ⟨hs₁ _ _ _, hs₂ _ _ _⟩

theorem or_special_sound {Ch : Type} [Fintype Ch] [AddCommGroup Ch] (S₁ S₂ : SigmaProtocol Ch)
    (h₁ : S₁.SpecialSound) (h₂ : S₂.SpecialSound) :
    (orSigma S₁ S₂).SpecialSound := by
  intro (x : S₁.X × S₂.X) (a : S₁.A × S₂.A) c (z : Ch × S₁.Z × S₂.Z) c'
    (z' : Ch × S₁.Z × S₂.Z) hne hv hv'
  simp only [orSigma, Bool.and_eq_true] at hv hv'
  by_cases hz : z.1 = z'.1
  · have hne' : c - z'.1 ≠ c' - z'.1 := by
      intro h; exact hne (sub_left_inj.mp h)
    rw [hz] at hv
    simp only [orSigma, hz, ne_eq, not_true_eq_false, if_false, Sum.elim_inr]
    exact h₂ _ _ _ _ _ _ hne' hv.2 hv'.2
  · simp only [orSigma, hz, ne_eq, not_false_eq_true, if_true, Sum.elim_inl]
    exact h₁ _ _ _ _ _ _ hz hv.1 hv'.1

theorem or_shvzk {Ch : Type} [Fintype Ch] [AddCommGroup Ch] (S₁ S₂ : SigmaProtocol Ch)
    (h₁ : S₁.SHVZK) (h₂ : S₂.SHVZK) :
    (orSigma S₁ S₂).SHVZK := by
  intro (x : S₁.X × S₂.X) w hw c (t : (S₁.A × S₂.A) × (Ch × S₁.Z × S₂.Z))
  have R : prob (fun s : (orSigma S₁ S₂).SR => (orSigma S₁ S₂).sim x c s = t) =
      prob (fun p : Ch × S₁.SR × S₂.SR => p.1 = t.2.1 ∧
        S₁.sim x.1 t.2.1 p.2.1 = (t.1.1, t.2.2.1) ∧
        S₂.sim x.2 (c - t.2.1) p.2.2 = (t.1.2, t.2.2.2)) := by
    apply prob_congr
    rintro ⟨d, s₁, s₂⟩
    obtain ⟨⟨a₁, a₂⟩, c₁, z₁, z₂⟩ := t
    simp only [orSigma, Prod.ext_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      subst h3
      exact ⟨rfl, ⟨h1, h4⟩, h2, h5⟩
    · rintro ⟨h3, ⟨h1, h4⟩, h2, h5⟩
      subst h3
      exact ⟨⟨h1, h2⟩, rfl, h4, h5⟩
  have R3 := prob_prod3 (fun d : Ch => d = t.2.1)
    (fun s => S₁.sim x.1 t.2.1 s = (t.1.1, t.2.2.1))
    (fun s => S₂.sim x.2 (c - t.2.1) s = (t.1.2, t.2.2.2))
  beta_reduce at R3
  rw [R, R3, prob_eq_const]
  cases w with
  | inl w₁ =>
    have hw₁ : S₁.Rel x.1 w₁ := hw
    have L : prob (fun ρ : (orSigma S₁ S₂).Rho =>
        ((orSigma S₁ S₂).commit x (Sum.inl w₁) ρ,
          (orSigma S₁ S₂).respond x (Sum.inl w₁) ρ c) = t) =
        prob (fun p : S₁.Rho × S₂.Rho × Ch × S₁.SR × S₂.SR =>
          (S₁.commit x.1 w₁ p.1, S₁.respond x.1 w₁ p.1 t.2.1) = (t.1.1, t.2.2.1) ∧ True ∧
          p.2.2.1 = c - t.2.1 ∧ True ∧
          S₂.sim x.2 p.2.2.1 p.2.2.2.2 = (t.1.2, t.2.2.2)) := by
      apply prob_congr
      rintro ⟨ρ₁, ρ₂, d, s₁, s₂⟩
      obtain ⟨⟨a₁, a₂⟩, c₁, z₁, z₂⟩ := t
      simp only [orSigma, Prod.ext_iff, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
        subst h3
        exact ⟨⟨h1, h4⟩, by simp, h2, h5⟩
      · rintro ⟨⟨h1, h4⟩, h3, h2, h5⟩
        subst h3
        simp only [sub_sub_cancel] at h4 ⊢
        exact ⟨⟨h1, h2⟩, trivial, h4, h5⟩
    have L' : prob (fun p : S₁.Rho × S₂.Rho × Ch × S₁.SR × S₂.SR =>
          (S₁.commit x.1 w₁ p.1, S₁.respond x.1 w₁ p.1 t.2.1) = (t.1.1, t.2.2.1) ∧ True ∧
          p.2.2.1 = c - t.2.1 ∧ True ∧
          S₂.sim x.2 p.2.2.1 p.2.2.2.2 = (t.1.2, t.2.2.2)) =
        prob (fun p : S₁.Rho × S₂.Rho × Ch × S₁.SR × S₂.SR =>
          (S₁.commit x.1 w₁ p.1, S₁.respond x.1 w₁ p.1 t.2.1) = (t.1.1, t.2.2.1) ∧ True ∧
          p.2.2.1 = c - t.2.1 ∧ True ∧
          S₂.sim x.2 (c - t.2.1) p.2.2.2.2 = (t.1.2, t.2.2.2)) := by
      apply prob_congr
      rintro ⟨ρ₁, ρ₂, d, s₁, s₂⟩
      constructor
      · rintro ⟨h1, -, h3, -, h5⟩; subst h3; exact ⟨h1, trivial, rfl, trivial, h5⟩
      · rintro ⟨h1, -, h3, -, h5⟩; subst h3; exact ⟨h1, trivial, rfl, trivial, h5⟩
    have L5 := prob_prod5
      (fun ρ => (S₁.commit x.1 w₁ ρ, S₁.respond x.1 w₁ ρ t.2.1) = (t.1.1, t.2.2.1))
      (fun _ : S₂.Rho => True) (fun d : Ch => d = c - t.2.1) (fun _ : S₁.SR => True)
      (fun s => S₂.sim x.2 (c - t.2.1) s = (t.1.2, t.2.2.2))
    beta_reduce at L5
    rw [L, L', L5, prob_true, prob_true, prob_eq_const, h₁ _ _ hw₁ t.2.1 (t.1.1, t.2.2.1)]
    ring
  | inr w₂ =>
    have hw₂ : S₂.Rel x.2 w₂ := hw
    have L : prob (fun ρ : (orSigma S₁ S₂).Rho =>
        ((orSigma S₁ S₂).commit x (Sum.inr w₂) ρ,
          (orSigma S₁ S₂).respond x (Sum.inr w₂) ρ c) = t) =
        prob (fun p : S₁.Rho × S₂.Rho × Ch × S₁.SR × S₂.SR => True ∧
          (S₂.commit x.2 w₂ p.2.1, S₂.respond x.2 w₂ p.2.1 (c - t.2.1)) =
            (t.1.2, t.2.2.2) ∧
          p.2.2.1 = t.2.1 ∧ S₁.sim x.1 t.2.1 p.2.2.2.1 = (t.1.1, t.2.2.1) ∧ True) := by
      apply prob_congr
      rintro ⟨ρ₁, ρ₂, d, s₁, s₂⟩
      obtain ⟨⟨a₁, a₂⟩, c₁, z₁, z₂⟩ := t
      simp only [orSigma, Prod.ext_iff, true_and, and_true]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
        subst h3
        exact ⟨⟨h2, h5⟩, rfl, h1, h4⟩
      · rintro ⟨⟨h2, h5⟩, h3, h1, h4⟩
        subst h3
        exact ⟨⟨h1, h2⟩, rfl, h4, h5⟩
    have L5 := prob_prod5 (fun _ : S₁.Rho => True)
      (fun ρ => (S₂.commit x.2 w₂ ρ, S₂.respond x.2 w₂ ρ (c - t.2.1)) = (t.1.2, t.2.2.2))
      (fun d : Ch => d = t.2.1) (fun s => S₁.sim x.1 t.2.1 s = (t.1.1, t.2.2.1))
      (fun _ : S₂.SR => True)
    beta_reduce at L5
    rw [L, L5, prob_true, prob_true, prob_eq_const, h₂ _ _ hw₂ (c - t.2.1) (t.1.2, t.2.2.2)]
    ring

end CitySigma

open CitySigma in
theorem solution {Ch : Type} [Fintype Ch] [AddCommGroup Ch] (S₁ S₂ : SigmaProtocol Ch)
    (hc₁ : S₁.Complete) (hc₂ : S₂.Complete) (hs₁ : S₁.SimAccepts) (hs₂ : S₂.SimAccepts) :
    (orSigma S₁ S₂).Complete ∧ (orSigma S₁ S₂).SimAccepts := by
  apply CitySigma.or_complete <;> assumption
