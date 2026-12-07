-- Prove2me | solution 1 for DarkKnights.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:33:39.49364+00:00
-- url     : https://prove2.me/submissions/75e8432b-5d17-4f48-98d2-7f19edddc306

import Mathlib
import Definitions.hex_51.hex_f3.Def_DarkKnights_Primitives
import Definitions.hex_1c.hex_9a.Def_DarkKnights_ActiveSellerModel

open DarkKnights

lemma dkl3_act_rep {a d r : ℝ} (hd : d ≤ a) (h : r ≤ a → d ≤ r) :
    defaultAction a d r = Action.repay := by
  unfold defaultAction
  rw [if_pos]
  exact ⟨by linarith, fun hr => by linarith [h hr]⟩

lemma dkl3_act_liq {a d r : ℝ} (har : a < r) (had : a < d) :
    defaultAction a d r = Action.liquidate := by
  unfold defaultAction
  rw [if_neg, if_neg]
  · rintro ⟨h1, -⟩; linarith
  · rintro ⟨h1, -⟩; linarith

lemma dkl3_act_reneg {a d r : ℝ} (hra : r ≤ a) (hrd : r < d) :
    defaultAction a d r = Action.renegotiate := by
  unfold defaultAction
  rw [if_neg, if_pos]
  · exact ⟨hra, by linarith⟩
  · rintro ⟨-, h2⟩; linarith [h2 hra]

lemma dkl3_not_liq {a d r : ℝ} (hra : r ≤ a) : defaultAction a d r ≠ Action.liquidate := by
  unfold defaultAction
  split_ifs with h1 h2
  · nofun
  · nofun
  · exact absurd ⟨hra, by linarith⟩ h2

lemma dkl3_eq_ra {a d r : ℝ} (hra : r ≤ a) (hrd : r ≤ d) : equityPayoff a d r = a - r := by
  rcases eq_or_lt_of_le hrd with h | h
  · subst h
    simp [equityPayoff, dkl3_act_rep hra (fun _ => le_refl r)]
  · simp [equityPayoff, dkl3_act_reneg hra h]

/-- The dealer's payoff from any feasible offer is at most `U`. -/
lemma dkl3_upper (a b h : ℝ) (hb : 0 ≤ b) (hh : 1 / 2 < h) (hh1 : h ≤ 1)
    (o : ℝ × ℝ) (ho : o ∈ offerSet b) :
    dealerPayoff a b h o ≤
      (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) := by
  obtain ⟨bn, θ⟩ := o
  obtain ⟨⟨hbn0, hbnb⟩, ⟨hθ0, hθ1⟩⟩ := ho
  simp only at hbn0 hbnb hθ0 hθ1
  have hrb : h * b ≤ b := by nlinarith
  have hbr : b - h * b ≤ h * b := by nlinarith
  have hr0 : 0 ≤ h * b := by nlinarith
  have hU : -(h * b) ≤ (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) := by
    split_ifs <;> linarith
  unfold dealerPayoff faceValue stake injection
  by_cases hacc : accepts a b h (bn, θ)
  · have hacc' := hacc
    unfold accepts at hacc'
    have hE0 : equityPayoff a b (h * b) = if a < h * b then 0 else a - h * b := by
      split_ifs with har
      · simp [equityPayoff, dkl3_act_liq har (lt_of_lt_of_le har hrb)]
      · exact dkl3_eq_ra (not_lt.1 har) hrb
    rw [hE0] at hacc'
    simp only [if_pos hacc]
    simp only at hacc'
    by_cases hbnr : bn ≤ h * b
    · by_cases hbna : bn ≤ a
      · have hact := dkl3_act_rep (r := h * b) hbna (fun _ => hbnr)
        simp only [equityPayoff, liqInd, hact, reduceCtorEq, ↓reduceIte] at hacc' ⊢
        by_cases har : a < h * b
        · have : θ * (a - bn) ≤ a - bn := by nlinarith
          split_ifs <;> linarith
        · push Not at har
          rw [if_neg (not_lt.2 har)] at hacc'
          have hU0 : (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) = 0 := by
            rw [if_neg (by linarith), if_neg (by linarith)]
          rw [hU0]
          nlinarith
      · push Not at hbna
        have hact := dkl3_act_liq (lt_of_lt_of_le hbna hbnr) hbna
        simp only [equityPayoff, liqInd, hact, ↓reduceIte]
        linarith
    · push Not at hbnr
      by_cases har : a < h * b
      · have hact := dkl3_act_liq har (lt_trans har hbnr)
        simp only [equityPayoff, liqInd, hact, ↓reduceIte]
        linarith
      · push Not at har
        have hact := dkl3_act_reneg har hbnr
        rw [if_neg (not_lt.2 har)] at hacc'
        simp only [equityPayoff, liqInd, hact, reduceCtorEq, ↓reduceIte] at hacc' ⊢
        have hU0 : (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) = 0 := by
          rw [if_neg (by linarith), if_neg (by linarith)]
        rw [hU0]
        nlinarith
  · simp only [if_neg hacc]
    by_cases har : a < h * b
    · simp only [liqInd, equityPayoff, dkl3_act_liq har (lt_of_lt_of_le har hrb), ↓reduceIte]
      linarith
    · push Not at har
      have hU0 : (if a < b - h * b then -(h * b) else if a < h * b then a - b else 0) = 0 := by
        rw [if_neg (by linarith), if_neg (by linarith)]
      rw [hU0]
      simp only [liqInd, if_neg (dkl3_not_liq har)]
      simp

theorem solution (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 1 / 2 < h) (hh1 : h ≤ 1) :
    let bn : ℝ := if a < b - h * b then b else if a < h * b then a else b
    let θ : ℝ :=
      if bn ≤ h * b then (if h * b ≤ a then 1 - (a - h * b) / (a - bn) else 1)
      else (if h * b ≤ a then 0 else 1)
    (bn, θ) ∈ DarkKnights.offerSet b ∧
      (∀ o ∈ DarkKnights.offerSet b,
        DarkKnights.dealerPayoff a b h o ≤ DarkKnights.dealerPayoff a b h (bn, θ)) ∧
      (a < b - h * b →
        DarkKnights.defaultAction a (DarkKnights.faceValue a b h (bn, θ)) (h * b)
          = DarkKnights.Action.liquidate) ∧
      (b - h * b ≤ a → a < h * b →
        DarkKnights.defaultAction a (DarkKnights.faceValue a b h (bn, θ)) (h * b)
          = DarkKnights.Action.repay) ∧
      (h * b ≤ a → h * b < b →
        DarkKnights.defaultAction a (DarkKnights.faceValue a b h (bn, θ)) (h * b)
          = DarkKnights.Action.renegotiate) ∧
      (h * b ≤ a → h * b = b →
        DarkKnights.defaultAction a (DarkKnights.faceValue a b h (bn, θ)) (h * b)
          = DarkKnights.Action.repay) := by
  intro bn θ
  have hrb : h * b ≤ b := by nlinarith
  have hbr : b - h * b ≤ h * b := by nlinarith
  have hr0 : 0 ≤ h * b := by nlinarith
  set U : ℝ := if a < b - h * b then -(h * b) else if a < h * b then a - b else 0 with hU
  suffices H : (bn, θ) ∈ offerSet b ∧ dealerPayoff a b h (bn, θ) = U ∧
      (a < b - h * b → defaultAction a (faceValue a b h (bn, θ)) (h * b) = Action.liquidate) ∧
      (b - h * b ≤ a → a < h * b →
        defaultAction a (faceValue a b h (bn, θ)) (h * b) = Action.repay) ∧
      (h * b ≤ a → h * b < b →
        defaultAction a (faceValue a b h (bn, θ)) (h * b) = Action.renegotiate) ∧
      (h * b ≤ a → h * b = b → defaultAction a (faceValue a b h (bn, θ)) (h * b) = Action.repay) by
    obtain ⟨h1, h2, h3⟩ := H
    exact ⟨h1, fun o ho => h2 ▸ dkl3_upper a b h hb hh hh1 o ho, h3⟩
  by_cases h1 : a < b - h * b
  · have hbn : bn = b := by simp only [bn]; rw [if_pos h1]
    have hθ : θ = 1 := by
      simp only [θ]; rw [hbn, if_neg (by linarith : ¬ h * b ≤ a)]; split_ifs <;> first | rfl | (exfalso; linarith)
    clear_value bn θ
    subst hbn hθ
    have hliq := dkl3_act_liq (lt_of_lt_of_le h1 hbr) (by linarith : a < bn)
    have hacc : accepts a bn h (bn, 1) := by
      unfold accepts; simp [equityPayoff, hliq]
    have hfv : faceValue a bn h (bn, 1) = bn := by simp [faceValue, hacc]
    refine ⟨⟨⟨hb, le_refl _⟩, ⟨zero_le_one, le_refl _⟩⟩, ?_, fun _ => by rw [hfv]; exact hliq,
      fun h' => absurd h' (not_le.2 h1), fun h' => absurd h' (by linarith),
      fun h' => absurd h' (by linarith)⟩
    rw [hU, if_pos h1]
    simp [dealerPayoff, hfv, stake, injection, hacc, equityPayoff, liqInd, hliq]
  by_cases h2 : a < h * b
  · have hbn : bn = a := by simp only [bn]; rw [if_neg h1, if_pos h2]
    have hθ : θ = 1 := by
      simp only [θ]; rw [hbn, if_pos h2.le, if_neg (not_le.2 h2)]
    clear_value bn θ
    subst hbn hθ
    have hliq := dkl3_act_liq h2 (lt_of_lt_of_le h2 hrb)
    have hrep := dkl3_act_rep (r := h * b) (le_refl bn) (fun h' => absurd h' (not_le.2 h2))
    have hacc : accepts bn b h (bn, 1) := by
      unfold accepts; simp [equityPayoff, hliq]
    have hfv : faceValue bn b h (bn, 1) = bn := by simp [faceValue, hacc]
    refine ⟨⟨⟨ha, by linarith⟩, ⟨zero_le_one, le_refl _⟩⟩, ?_, fun h' => absurd h' h1,
      fun _ _ => by rw [hfv]; exact hrep, fun h' => absurd h' (not_le.2 h2),
      fun h' => absurd h' (not_le.2 h2)⟩
    rw [hU, if_neg h1, if_pos h2]
    simp [dealerPayoff, hfv, stake, injection, hacc, equityPayoff, liqInd, hrep]
  · push Not at h2
    have hbn : bn = b := by simp only [bn]; rw [if_neg h1, if_neg (not_lt.2 h2)]
    have hθ : θ = 0 ∨ (θ = 1 ∧ a = b ∧ h * b = b) := by
      simp only [θ]; rw [hbn]
      split_ifs with h3
      · have hb' : h * b = b := le_antisymm hrb h3
        rw [hb']
        rcases eq_or_ne (a - b) 0 with h4 | h4
        · right; rw [h4]; exact ⟨by norm_num, by linarith, rfl⟩
        · left; rw [div_self h4]; ring
      · left; rfl
    clear_value bn θ
    subst hbn
    have hE := dkl3_eq_ra (d := bn) h2 hrb
    have hnl := dkl3_not_liq (d := bn) h2
    have hθ' : θ * (a - h * bn) = 0 ∧ 0 ≤ θ ∧ θ ≤ 1 := by
      rcases hθ with h3 | ⟨h3, h4, h5⟩
      · subst h3; norm_num
      · subst h3; rw [h5, h4]; norm_num
    have hacc : accepts a bn h (bn, θ) := by
      unfold accepts; rw [hE]; nlinarith
    have hfv : faceValue a bn h (bn, θ) = bn := by simp [faceValue, hacc]
    refine ⟨⟨⟨hb, le_refl _⟩, ⟨hθ'.2.1, hθ'.2.2⟩⟩, ?_, fun h' => absurd h' (by linarith),
      fun _ h' => absurd h' (not_lt.2 h2), fun _ h' => by rw [hfv]; exact dkl3_act_reneg h2 h',
      fun _ h' => by rw [hfv]; exact dkl3_act_rep (by linarith) (fun _ => h'.ge)⟩
    rw [hU, if_neg h1, if_neg (not_lt.2 h2)]
    simp only [dealerPayoff, hfv, stake, injection, if_pos hacc, hE, liqInd, if_neg hnl]
    rw [hθ'.1]; ring
