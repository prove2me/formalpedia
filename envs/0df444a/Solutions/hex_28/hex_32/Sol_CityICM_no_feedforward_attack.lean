-- Prove2me | solution 1 for CityICM.no_feedforward_attack
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:46:40.863829+00:00
-- url     : https://prove2.me/submissions/b3bfc9cd-5b38-458b-a87f-b19cdf1b2349

import Mathlib
import Definitions.hex_45.hex_0b.Def_CityICM

-- ===== Easy =====
namespace CityICM

theorem dm_fixed_point_proof {K B : Type} [AddCommGroup B] :
    ∃ A : K → OComp (Query K B) B B, (∀ m, (A m).Bounded 1) ∧
      ∀ (E : Cipher K B) (m : K),
        dm E ((A m).eval (icO E), m) = (A m).eval (icO E) := by
  refine ⟨fun m => .query (.inr (m, 0)) (fun h => .ret h), fun m => ?_, fun E m => ?_⟩
  · simp [OComp.Bounded]
  · simp [OComp.eval, icO, dm]

theorem no_feedforward_attack_proof {K B : Type} [AddCommGroup B] (ψ : K → B) :
    (∀ k k' : K, k ≠ k' →
      ∃ A : OComp (Query K B) B ((K × B) × (K × B)), A.Bounded 2 ∧
        ∀ E : Cipher K B, (A.eval (icO E)).1 ≠ (A.eval (icO E)).2 ∧
          noFF ψ E (A.eval (icO E)).1 = noFF ψ E (A.eval (icO E)).2) ∧
    (∀ (k : K) (σ : B),
      ∃ A : OComp (Query K B) B (K × B), A.Bounded 1 ∧
        ∀ E : Cipher K B, (A.eval (icO E)).1 = k ∧ noFF ψ E (A.eval (icO E)) = σ) := by
  refine ⟨fun k k' hk => ?_, fun k σ => ?_⟩
  · refine ⟨.query (.inr (k, -ψ k)) (fun x => .query (.inr (k', -ψ k')) (fun x' =>
      .ret ((k, x), (k', x')))), ?_, fun E => ?_⟩
    · simp [OComp.Bounded]
    · refine ⟨?_, ?_⟩
      · simp only [OComp.eval, ne_eq, Prod.mk.injEq, not_and]
        intro h; exact absurd h hk
      · simp [OComp.eval, icO, noFF]
  · refine ⟨.query (.inr (k, σ - ψ k)) (fun x => .ret (k, x)), ?_, fun E => ?_⟩
    · simp [OComp.Bounded]
    · simp [OComp.eval, icO, noFF]

/-! ## Merkle–Damgård extraction -/

section MD

variable {S M : Type}

lemma mdInputs_append (f : S × M → S) (h : S) (as bs : List M) :
    mdInputs f h (as ++ bs) = mdInputs f h as ++ mdInputs f (mdHash f h as) bs := by
  induction as generalizing h with
  | nil => simp [mdInputs, mdHash]
  | cons a as ih => simp [mdInputs, mdHash, ih]

lemma mdInputs_snd (f : S × M → S) (h : S) (bs : List M) :
    (mdInputs f h bs).map Prod.snd = bs := by
  induction bs generalizing h with
  | nil => simp [mdInputs]
  | cons a as ih => simp [mdInputs, ih]

/-- Reversed chain of compression calls ending in the value `h`. -/
def RevChain (f : S × M → S) (iv : S) : List (S × M) → S → Prop
  | [], h => h = iv
  | p :: r, h => f p = h ∧ RevChain f iv r p.1

lemma revChain_mdInputs (f : S × M → S) (iv : S) (bs : List M) :
    RevChain f iv (mdInputs f iv bs).reverse (mdHash f iv bs) := by
  induction bs using List.reverseRecOn with
  | nil => simp [mdInputs, mdHash, RevChain]
  | append_singleton bs m ih =>
    rw [mdInputs_append]
    simp [mdInputs, mdHash, RevChain] at ih ⊢
    exact ih

lemma extractRev_spec [DecidableEq S] [DecidableEq M] (f : S × M → S) (iv : S) :
    ∀ (r r' : List (S × M)) (h : S), RevChain f iv r h → RevChain f iv r' h →
      r = r' ∨ ∃ p p', extractRev r r' = some (p, p') ∧ p ∈ r ++ r' ∧ p' ∈ r ++ r' ∧
        CompWin f iv p p' := by
  intro r
  induction r with
  | nil =>
    intro r' h h1 h2
    cases r' with
    | nil => exact Or.inl rfl
    | cons p' s' =>
      right
      simp only [RevChain] at h1 h2
      refine ⟨p', p', by simp [extractRev], by simp, by simp, Or.inr ?_⟩
      rw [h2.1, h1]
  | cons p s ih =>
    intro r' h h1 h2
    cases r' with
    | nil =>
      right
      simp only [RevChain] at h1 h2
      refine ⟨p, p, by simp [extractRev], by simp, by simp, Or.inr ?_⟩
      rw [h1.1, h2]
    | cons p' s' =>
      simp only [RevChain] at h1 h2
      by_cases hp : p = p'
      · subst hp
        rcases ih s' p.1 h1.2 h2.2 with h | ⟨a, a', h3, h4, h5, h6⟩
        · left; rw [h]
        · right
          refine ⟨a, a', by simp [extractRev, h3], ?_, ?_, h6⟩
          · simp only [List.mem_append, List.mem_cons] at h4 ⊢; tauto
          · simp only [List.mem_append, List.mem_cons] at h5 ⊢; tauto
      · right
        refine ⟨p, p', by simp [extractRev, hp], by simp, by simp, Or.inl ⟨hp, ?_⟩⟩
        rw [h1.1, h2.1]

theorem md_extract_proof [DecidableEq S] [DecidableEq M] (f : S × M → S) (iv : S)
    (bs bs' : List M) (hne : bs ≠ bs') (heq : mdHash f iv bs = mdHash f iv bs') :
    ∃ p p', mdExtract f iv bs bs' = some (p, p') ∧
      p ∈ mdInputs f iv bs ++ mdInputs f iv bs' ∧
      p' ∈ mdInputs f iv bs ++ mdInputs f iv bs' ∧
      CompWin f iv p p' := by
  have h1 := revChain_mdInputs f iv bs
  have h2 := revChain_mdInputs f iv bs'
  rw [← heq] at h2
  rcases extractRev_spec f iv _ _ _ h1 h2 with h | ⟨p, p', h3, h4, h5, h6⟩
  · exfalso; apply hne
    have := congrArg (fun l => l.reverse.map Prod.snd) h
    simpa [mdInputs_snd] using this
  · refine ⟨p, p', h3, ?_, ?_, h6⟩
    · simpa [List.mem_append] using h4
    · simpa [List.mem_append] using h5

end MD

end CityICM

open CityICM in
theorem solution {K B : Type} [AddCommGroup B] (ψ : K → B) :
    (∀ k k' : K, k ≠ k' →
      ∃ A : OComp (Query K B) B ((K × B) × (K × B)), A.Bounded 2 ∧
        ∀ E : Cipher K B, (A.eval (icO E)).1 ≠ (A.eval (icO E)).2 ∧
          noFF ψ E (A.eval (icO E)).1 = noFF ψ E (A.eval (icO E)).2) ∧
    (∀ (k : K) (σ : B),
      ∃ A : OComp (Query K B) B (K × B), A.Bounded 1 ∧
        ∀ E : Cipher K B, (A.eval (icO E)).1 = k ∧ noFF ψ E (A.eval (icO E)) = σ) :=
  CityICM.no_feedforward_attack_proof ψ
