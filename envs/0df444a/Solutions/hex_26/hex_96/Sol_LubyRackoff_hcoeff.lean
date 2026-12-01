-- Prove2me | solution 1 for LubyRackoff.hcoeff
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:53:27.90415+00:00
-- url     : https://prove2.me/submissions/5b1885f6-28bd-43b8-9837-03d335e0b39e

import Definitions.hex_f6.hex_f4.Def_LubyRackoff


namespace LubyRackoff

open Finset

section Prob
variable {Ω : Type*} [Fintype Ω]

lemma prob_def (P : Ω → Prop) [DecidablePred P] :
    prob P = ((univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 3; ext; simp

lemma prob_nonneg (P : Ω → Prop) : 0 ≤ prob P := by
  classical
  rw [prob_def]; positivity

lemma prob_le_one (P : Ω → Prop) : prob P ≤ 1 := by
  classical
  rw [prob_def]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (card_filter_le _ _).trans (by simp)

lemma prob_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : prob P ≤ prob Q := by
  classical
  rw [prob_def, prob_def]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (monotone_filter_right _ (fun ω _ hp => h ω hp))

lemma prob_congr {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) : prob P = prob Q := by
  have : P = Q := funext fun ω => propext (h ω)
  rw [this]

lemma prob_not [Nonempty Ω] (P : Ω → Prop) : prob (fun ω => ¬ P ω) = 1 - prob P := by
  classical
  rw [prob_def, prob_def, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity)]
  have := card_filter_add_card_filter_not (s := (univ : Finset Ω)) P
  rw [card_univ] at this
  rw [add_comm]; exact_mod_cast this

/-- Splitting an event along the values of a map into a finite set. -/
lemma prob_eq_sum {β : Type*} [DecidableEq β] (P : Ω → Prop) (f : Ω → β)
    (s : Finset β) (hs : ∀ ω, P ω → f ω ∈ s) :
    prob P = ∑ b ∈ s, prob (fun ω => P ω ∧ f ω = b) := by
  classical
  rw [prob_def]
  simp_rw [prob_def, ← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := f) (t := s) (fun ω hω => hs ω (by simpa using hω))]
  push_cast
  refine sum_congr rfl fun b _ => ?_
  congr 2; ext ω; simp

lemma sum_prob_le {β : Type*} [DecidableEq β] (P : Ω → Prop) (f : Ω → β) (s : Finset β) :
    ∑ b ∈ s, prob (fun ω => P ω ∧ f ω = b) ≤ prob P := by
  classical
  rw [prob_eq_sum (fun ω => P ω) (fun ω => if f ω ∈ s then some (f ω) else none)
    (s.image some ∪ {none}) (by intro ω _; split_ifs with h <;> simp [h])]
  rw [sum_union (by simp), sum_image (by simp)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun b hb => le_of_eq ?_) (sum_nonneg fun _ _ => prob_nonneg _)
  apply prob_congr; intro ω
  constructor
  · rintro ⟨h1, rfl⟩; simp [h1, hb]
  · rintro ⟨h1, h2⟩; split_ifs at h2 with h <;> simp_all

end Prob

namespace OComp
variable {X Y α : Type}

/-- Running `c` against any oracle consistent with a transcript of `c` reproduces it. -/
lemma transcript_eq_iff (c : OComp X Y α) (O O' : X → Y) :
    c.transcript O = c.transcript O' ↔ ∀ p ∈ c.transcript O', O p.1 = p.2 := by
  induction c with
  | ret a => simp [transcript]
  | query x k ih =>
    simp only [transcript, List.cons.injEq, Prod.mk.injEq, true_and, List.mem_cons,
      forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1] at h2
      exact (ih _).1 h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1]; exact (ih _).2 h2

lemma eval_eq_of_transcript_eq (c : OComp X Y α) (O O' : X → Y)
    (h : c.transcript O = c.transcript O') : c.eval O = c.eval O' := by
  induction c with
  | ret a => rfl
  | query x k ih =>
    simp only [transcript, List.cons.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := h
    simp only [eval]
    rw [h1] at h2 ⊢
    exact ih _ h2

end OComp

/-- The H-coefficient lemma. -/
theorem hcoeff_proof {X Y Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (D : Dist X Y) (O₁ : Ω₁ → X → Y) (O₂ : Ω₂ → X → Y) (good : List (X × Y) → Prop)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁)
    (hgood : ∀ ω₂ : Ω₂, good (D.transcript (O₂ ω₂)) →
      (1 - ε₁) * prob (fun ω : Ω₂ => ∀ p ∈ D.transcript (O₂ ω₂), O₂ ω p.1 = p.2)
        ≤ prob (fun ω : Ω₁ => ∀ p ∈ D.transcript (O₂ ω₂), O₁ ω p.1 = p.2))
    (hbad : prob (fun ω : Ω₂ => ¬ good (D.transcript (O₂ ω))) ≤ ε₂) :
    adv D O₁ O₂ ≤ ε₁ + ε₂ := by
  classical
  -- one-sided bound for each output value
  have key : ∀ b : Bool, prob (fun ω => D.eval (O₂ ω) = b) - prob (fun ω => D.eval (O₁ ω) = b)
      ≤ ε₁ + ε₂ := by
    intro b
    set S := (univ.filter (fun ω => D.eval (O₂ ω) = b)).image (fun ω => D.transcript (O₂ ω))
      with hS
    have hmem : ∀ τ ∈ S, ∃ ω₂, D.transcript (O₂ ω₂) = τ ∧ D.eval (O₂ ω₂) = b := by
      intro τ hτ; simp only [hS, mem_image, mem_filter, mem_univ, true_and] at hτ
      obtain ⟨ω, h1, h2⟩ := hτ; exact ⟨ω, h2, h1⟩
    have h2 : prob (fun ω => D.eval (O₂ ω) = b)
        = ∑ τ ∈ S, prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ) :=
      prob_eq_sum _ (fun ω => D.transcript (O₂ ω)) S (fun ω h => by
        simp only [hS, mem_image, mem_filter, mem_univ, true_and]; exact ⟨ω, h, rfl⟩)
    have h1 : ∑ τ ∈ S, prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)
        ≤ prob (fun ω => D.eval (O₁ ω) = b) := sum_prob_le _ _ _
    -- per-transcript probabilities
    have p2eq : ∀ τ ∈ S, prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
        = prob (fun ω : Ω₂ => ∀ p ∈ τ, O₂ ω p.1 = p.2) := by
      intro τ hτ
      obtain ⟨ω₂, rfl, hb⟩ := hmem τ hτ
      apply prob_congr; intro ω
      rw [← OComp.transcript_eq_iff]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨(OComp.eval_eq_of_transcript_eq _ _ _ h).trans hb, h⟩
    have p1eq : ∀ τ ∈ S, prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)
        = prob (fun ω : Ω₁ => ∀ p ∈ τ, O₁ ω p.1 = p.2) := by
      intro τ hτ
      obtain ⟨ω₂, rfl, hb⟩ := hmem τ hτ
      apply prob_congr; intro ω
      rw [← OComp.transcript_eq_iff]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨(OComp.eval_eq_of_transcript_eq _ _ _ h).trans hb, h⟩
    -- bad part
    have hbadS : ∑ τ ∈ S, (if good τ then 0 else
        prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)) ≤ ε₂ := by
      refine le_trans ?_ hbad
      calc _ = ∑ τ ∈ S, prob (fun ω => (D.eval (O₂ ω) = b ∧ ¬ good (D.transcript (O₂ ω)))
                ∧ D.transcript (O₂ ω) = τ) := by
              refine sum_congr rfl fun τ _ => ?_
              split_ifs with hg
              · symm
                have : ∀ ω, ¬ ((D.eval (O₂ ω) = b ∧ ¬ good (D.transcript (O₂ ω)))
                    ∧ D.transcript (O₂ ω) = τ) := by
                  rintro ω ⟨⟨_, hn⟩, rfl⟩; exact hn hg
                rw [prob_def]; simp [this]
              · apply prob_congr; intro ω
                constructor
                · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hg⟩, rfl⟩
                · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        _ ≤ prob (fun ω => D.eval (O₂ ω) = b ∧ ¬ good (D.transcript (O₂ ω))) := sum_prob_le _ _ _
        _ ≤ _ := prob_mono fun ω h => h.2
    have hgoodS : ∀ τ ∈ S,
        prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          - prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)
        ≤ ε₁ * prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          + (if good τ then 0 else
              prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)) := by
      intro τ hτ
      rw [p1eq τ hτ, p2eq τ hτ]
      have hp1 := prob_nonneg (fun ω : Ω₁ => ∀ p ∈ τ, O₁ ω p.1 = p.2)
      have hp2 := prob_nonneg (fun ω : Ω₂ => ∀ p ∈ τ, O₂ ω p.1 = p.2)
      split_ifs with hg
      · obtain ⟨ω₂, rfl, _⟩ := hmem τ hτ
        have := hgood ω₂ hg
        linarith
      · nlinarith
    have hsum2 : ∑ τ ∈ S, prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ) ≤ 1 :=
      h2 ▸ prob_le_one _
    calc prob (fun ω => D.eval (O₂ ω) = b) - prob (fun ω => D.eval (O₁ ω) = b)
        ≤ ∑ τ ∈ S, (prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          - prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)) := by
          rw [sum_sub_distrib, h2]; linarith
      _ ≤ ∑ τ ∈ S, (ε₁ * prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          + (if good τ then 0 else
              prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ))) :=
          sum_le_sum hgoodS
      _ ≤ ε₁ * 1 + ε₂ := by
          rw [sum_add_distrib, ← mul_sum]
          exact add_le_add (mul_le_mul_of_nonneg_left hsum2 hε₁) hbadS
      _ = ε₁ + ε₂ := by ring
  have ht := key true
  have hf := key false
  have e1 : prob (fun ω => D.eval (O₁ ω) = false) = 1 - prob (fun ω => D.eval (O₁ ω) = true) := by
    rw [← prob_not]; exact prob_congr fun ω => by simp
  have e2 : prob (fun ω => D.eval (O₂ ω) = false) = 1 - prob (fun ω => D.eval (O₂ ω) = true) := by
    rw [← prob_not]; exact prob_congr fun ω => by simp
  unfold adv
  rw [abs_le]
  constructor <;> linarith

end LubyRackoff

open LubyRackoff

theorem solution {X Y Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (D : Dist X Y) (O₁ : Ω₁ → X → Y) (O₂ : Ω₂ → X → Y) (good : List (X × Y) → Prop)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁)
    (hgood : ∀ ω₂ : Ω₂, good (D.transcript (O₂ ω₂)) →
      (1 - ε₁) * prob (fun ω : Ω₂ => ∀ p ∈ D.transcript (O₂ ω₂), O₂ ω p.1 = p.2)
        ≤ prob (fun ω : Ω₁ => ∀ p ∈ D.transcript (O₂ ω₂), O₁ ω p.1 = p.2))
    (hbad : prob (fun ω : Ω₂ => ¬ good (D.transcript (O₂ ω))) ≤ ε₂) :
    adv D O₁ O₂ ≤ ε₁ + ε₂ :=
  hcoeff_proof D O₁ O₂ good ε₁ ε₂ hε₁ hgood hbad
