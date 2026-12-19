-- Prove2me | solution 1 for ProperEqExtensive.Christmas.unique_proper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:47:57.21305+00:00
-- url     : https://prove2.me/submissions/952488f8-7fba-4862-9ca9-7e433a650c99

import Mathlib
import Definitions.hex_62.hex_be.Def_ProperEqExtensive_Christmas
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2

namespace ProperEqExtensive.Christmas
open ProperEqExtensive

lemma erase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
lemma erase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide

lemma uvec0 (x : game.Profile) : game.uvec 0 x =
    ![0, 0, 0, -(2 * x 1 1 + x 1 2), -(x 1 3), -(x 1 1 + 2 * x 1 2), -(x 1 4)] := by
  funext σ
  fin_cases σ <;> simp [EFG.uvec, erase0, List.filter, leaf, sq] <;> ring

lemma uvec1 (x : game.Profile) : game.uvec 1 x =
    ![0, 2 * x 0 3 + x 0 5, x 0 3 + 2 * x 0 5, x 0 4, x 0 6] := by
  funext σ
  fin_cases σ <;> simp [EFG.uvec, erase1, List.filter, leaf, sq] <;> ring

lemma acts1_0 : p1.acts 0 = {1, 2} := by decide
lemma acts1_1 : p1.acts 1 = {3, 4} := by decide
lemma acts1_2 : p1.acts 2 = {5, 6} := by decide
lemma acts2_0 : p2.acts 0 = {1, 2} := by decide
lemma acts2_1 : p2.acts 1 = {3, 4} := by decide

lemma seq1 (x : Fin 7 → ℝ) : x ∈ p1.seqPoly ↔
    x 0 = 1 ∧ x 0 = x 1 + x 2 ∧ x 1 = x 3 + x 4 ∧ x 2 = x 5 + x 6 ∧ ∀ σ, 0 ≤ x σ := by
  constructor
  · rintro ⟨h0, hj, hnn⟩
    have e0 := hj 0
    have e1 := hj 1
    have e2 := hj 2
    rw [acts1_0] at e0
    rw [acts1_1] at e1
    rw [acts1_2] at e2
    simp [Finset.sum_pair] at e0 e1 e2
    exact ⟨h0, e0, e1, e2, hnn⟩
  · rintro ⟨h0, e0, e1, e2, hnn⟩
    refine ⟨h0, fun j => ?_, hnn⟩
    match j with
    | 0 => rw [acts1_0]; simpa [Finset.sum_pair] using e0
    | 1 => rw [acts1_1]; simpa [Finset.sum_pair] using e1
    | 2 => rw [acts1_2]; simpa [Finset.sum_pair] using e2

lemma seq2 (y : Fin 5 → ℝ) : y ∈ p2.seqPoly ↔
    y 0 = 1 ∧ y 0 = y 1 + y 2 ∧ y 0 = y 3 + y 4 ∧ ∀ σ, 0 ≤ y σ := by
  constructor
  · rintro ⟨h0, hj, hnn⟩
    have e0 := hj 0
    have e1 := hj 1
    rw [acts2_0] at e0
    rw [acts2_1] at e1
    simp [Finset.sum_pair] at e0 e1
    exact ⟨h0, e0, e1, hnn⟩
  · rintro ⟨h0, e0, e1, hnn⟩
    refine ⟨h0, fun j => ?_, hnn⟩
    match j with
    | 0 => rw [acts2_0]; simpa [Finset.sum_pair] using e0
    | 1 => rw [acts2_1]; simpa [Finset.sum_pair] using e1

lemma ip7 (u x : Fin 7 → ℝ) : ip u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 + u 4 * x 4 +
    u 5 * x 5 + u 6 * x 6 := by
  simp [ip, Fin.sum_univ_succ]; ring

lemma ip5 (u x : Fin 5 → ℝ) : ip u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 + u 4 * x 4 := by
  simp [ip, Fin.sum_univ_succ]; ring


lemma ustar_eq_of (T : TFDP) (u : Fin T.m → ℝ) (σ : Fin T.m) (v : ℝ) (pt : Fin T.m → ℝ)
    (hpt : pt ∈ T.seqPoly) (hσ : pt σ = 1) (hv : ip u pt = v)
    (hub : ∀ x ∈ T.seqPoly, x σ = 1 → ip u x ≤ v) : T.ustar u σ = v := by
  unfold TFDP.ustar
  apply IsGreatest.csSup_eq
  refine ⟨⟨pt, ⟨hpt, hσ⟩, hv⟩, ?_⟩
  rintro _ ⟨x, ⟨hx, hxσ⟩, rfl⟩
  exact hub x hx hxσ

/-! Pure strategies of player 1. -/
abbrev pHG : Fin 7 → ℝ := ![1, 1, 0, 1, 0, 0, 0]
abbrev pHN : Fin 7 → ℝ := ![1, 1, 0, 0, 1, 0, 0]
abbrev pTG : Fin 7 → ℝ := ![1, 0, 1, 0, 0, 1, 0]
abbrev pTN : Fin 7 → ℝ := ![1, 0, 1, 0, 0, 0, 1]

lemma mem_of_vals (x : Fin 7 → ℝ) (h0 : x 0 = 1) (e0 : x 0 = x 1 + x 2) (e1 : x 1 = x 3 + x 4)
    (e2 : x 2 = x 5 + x 6) (hnn : ∀ σ, 0 ≤ x σ) : x ∈ p1.seqPoly :=
  (seq1 x).2 ⟨h0, e0, e1, e2, hnn⟩

lemma pHG_mem : pHG ∈ p1.seqPoly := mem_of_vals _ (by simp) (by simp) (by simp) (by simp)
  (fun σ => by fin_cases σ <;> simp)
lemma pHN_mem : pHN ∈ p1.seqPoly := mem_of_vals _ (by simp) (by simp) (by simp) (by simp)
  (fun σ => by fin_cases σ <;> simp)
lemma pTG_mem : pTG ∈ p1.seqPoly := mem_of_vals _ (by simp) (by simp) (by simp) (by simp)
  (fun σ => by fin_cases σ <;> simp)
lemma pTN_mem : pTN ∈ p1.seqPoly := mem_of_vals _ (by simp) (by simp) (by simp) (by simp)
  (fun σ => by fin_cases σ <;> simp)

section U1
variable (A B C D : ℝ)

abbrev U1 : Fin 7 → ℝ := ![0, 0, 0, A, B, C, D]

lemma ipU1 (x : Fin 7 → ℝ) : ip (U1 A B C D) x = A * x 3 + B * x 4 + C * x 5 + D * x 6 := by
  rw [ip7]; simp

lemma us1_3 : p1.ustar (U1 A B C D) 3 = A := by
  refine ustar_eq_of p1 _ 3 A pHG pHG_mem (by simp) (by rw [ipU1]; simp) ?_
  intro x hx h3
  obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
  have h4 : x 4 = 0 := by linarith [hnn 4, hnn 2]
  have h2 : x 2 = 0 := by linarith [hnn 4, hnn 2]
  have h5 : x 5 = 0 := by linarith [hnn 5, hnn 6]
  have h6 : x 6 = 0 := by linarith [hnn 5, hnn 6]
  rw [ipU1, h3, h4, h5, h6]; ring_nf; rfl

lemma us1_4 : p1.ustar (U1 A B C D) 4 = B := by
  refine ustar_eq_of p1 _ 4 B pHN pHN_mem (by simp) (by rw [ipU1]; simp) ?_
  intro x hx h4
  obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
  have h3 : x 3 = 0 := by linarith [hnn 3, hnn 2]
  have h5 : x 5 = 0 := by linarith [hnn 5, hnn 6, hnn 3, hnn 2]
  have h6 : x 6 = 0 := by linarith [hnn 5, hnn 6, hnn 3, hnn 2]
  rw [ipU1, h3, h4, h5, h6]; ring_nf; rfl

lemma us1_5 : p1.ustar (U1 A B C D) 5 = C := by
  refine ustar_eq_of p1 _ 5 C pTG pTG_mem (by simp) (by rw [ipU1]; simp) ?_
  intro x hx h5
  obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
  have h6 : x 6 = 0 := by linarith [hnn 6, hnn 1]
  have h3 : x 3 = 0 := by linarith [hnn 3, hnn 4, hnn 6, hnn 1]
  have h4 : x 4 = 0 := by linarith [hnn 3, hnn 4, hnn 6, hnn 1]
  rw [ipU1, h3, h4, h5, h6]; ring_nf; rfl

lemma us1_6 : p1.ustar (U1 A B C D) 6 = D := by
  refine ustar_eq_of p1 _ 6 D pTN pTN_mem (by simp) (by rw [ipU1]; simp) ?_
  intro x hx h6
  obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
  have h5 : x 5 = 0 := by linarith [hnn 5, hnn 1]
  have h3 : x 3 = 0 := by linarith [hnn 3, hnn 4, hnn 5, hnn 1]
  have h4 : x 4 = 0 := by linarith [hnn 3, hnn 4, hnn 5, hnn 1]
  rw [ipU1, h3, h4, h5, h6]; ring_nf; rfl

lemma us1_1 : p1.ustar (U1 A B C D) 1 = max A B := by
  have hub : ∀ x ∈ p1.seqPoly, x 1 = 1 → ip (U1 A B C D) x ≤ max A B := by
    intro x hx h1
    obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
    have h5 : x 5 = 0 := by linarith [hnn 5, hnn 6]
    have h6 : x 6 = 0 := by linarith [hnn 5, hnn 6]
    rw [ipU1, h5, h6]
    have := mul_le_mul_of_nonneg_right (le_max_left A B) (hnn 3)
    have := mul_le_mul_of_nonneg_right (le_max_right A B) (hnn 4)
    have hs : max A B * x 3 + max A B * x 4 = max A B := by rw [← mul_add, ← e1, h1, mul_one]
    linarith
  rcases le_total A B with h | h
  · exact ustar_eq_of p1 _ 1 _ pHN pHN_mem (by simp) (by rw [ipU1, max_eq_right h]; simp) hub
  · exact ustar_eq_of p1 _ 1 _ pHG pHG_mem (by simp) (by rw [ipU1, max_eq_left h]; simp) hub

lemma us1_2 : p1.ustar (U1 A B C D) 2 = max C D := by
  have hub : ∀ x ∈ p1.seqPoly, x 2 = 1 → ip (U1 A B C D) x ≤ max C D := by
    intro x hx h2
    obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
    have h3 : x 3 = 0 := by linarith [hnn 3, hnn 4]
    have h4 : x 4 = 0 := by linarith [hnn 3, hnn 4]
    rw [ipU1, h3, h4]
    have := mul_le_mul_of_nonneg_right (le_max_left C D) (hnn 5)
    have := mul_le_mul_of_nonneg_right (le_max_right C D) (hnn 6)
    have hs : max C D * x 5 + max C D * x 6 = max C D := by rw [← mul_add, ← e2, h2, mul_one]
    linarith
  rcases le_total C D with h | h
  · exact ustar_eq_of p1 _ 2 _ pTN pTN_mem (by simp) (by rw [ipU1, max_eq_right h]; simp) hub
  · exact ustar_eq_of p1 _ 2 _ pTG pTG_mem (by simp) (by rw [ipU1, max_eq_left h]; simp) hub

lemma us1_0 : p1.ustar (U1 A B C D) 0 = max (max A B) (max C D) := by
  have hub : ∀ x ∈ p1.seqPoly, x 0 = 1 → ip (U1 A B C D) x ≤ max (max A B) (max C D) := by
    intro x hx _
    obtain ⟨h0, e0, e1, e2, hnn⟩ := (seq1 x).1 hx
    rw [ipU1]
    set M := max (max A B) (max C D)
    have hA : A ≤ M := le_trans (le_max_left A B) (le_max_left _ _)
    have hB : B ≤ M := le_trans (le_max_right A B) (le_max_left _ _)
    have hC : C ≤ M := le_trans (le_max_left C D) (le_max_right _ _)
    have hD : D ≤ M := le_trans (le_max_right C D) (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right hA (hnn 3)
    have := mul_le_mul_of_nonneg_right hB (hnn 4)
    have := mul_le_mul_of_nonneg_right hC (hnn 5)
    have := mul_le_mul_of_nonneg_right hD (hnn 6)
    have hs : M * x 3 + M * x 4 + (M * x 5 + M * x 6) = M := by
      rw [← mul_add, ← mul_add, ← e1, ← e2, ← mul_add, ← e0, h0, mul_one]
    linarith
  rcases le_total (max A B) (max C D) with h | h
  · rw [max_eq_right h]
    rcases le_total C D with h' | h'
    · exact ustar_eq_of p1 _ 0 _ pTN pTN_mem (by simp)
        (by rw [ipU1, max_eq_right h']; simp) (by rw [← max_eq_right h]; exact hub)
    · exact ustar_eq_of p1 _ 0 _ pTG pTG_mem (by simp)
        (by rw [ipU1, max_eq_left h']; simp) (by rw [← max_eq_right h]; exact hub)
  · rw [max_eq_left h]
    rcases le_total A B with h' | h'
    · exact ustar_eq_of p1 _ 0 _ pHN pHN_mem (by simp)
        (by rw [ipU1, max_eq_right h']; simp) (by rw [← max_eq_left h]; exact hub)
    · exact ustar_eq_of p1 _ 0 _ pHG pHG_mem (by simp)
        (by rw [ipU1, max_eq_left h']; simp) (by rw [← max_eq_left h]; exact hub)

end U1


lemma mem2_of_vals (y : Fin 5 → ℝ) (h0 : y 0 = 1) (e0 : y 0 = y 1 + y 2) (e1 : y 0 = y 3 + y 4)
    (hnn : ∀ σ, 0 ≤ y σ) : y ∈ p2.seqPoly :=
  (seq2 y).2 ⟨h0, e0, e1, hnn⟩

/-- Pure strategies of player 2: `q a b` plays `a` after Gift and `b` after NoGift
(`true` = Heads). -/
abbrev q (a b : Bool) : Fin 5 → ℝ :=
  ![1, if a then 1 else 0, if a then 0 else 1, if b then 1 else 0, if b then 0 else 1]

lemma q_mem (a b : Bool) : q a b ∈ p2.seqPoly := by
  cases a <;> cases b <;>
    exact mem2_of_vals _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)

section U2
variable (P Q R S : ℝ)

abbrev U2 : Fin 5 → ℝ := ![0, P, Q, R, S]

lemma ipU2 (y : Fin 5 → ℝ) : ip (U2 P Q R S) y = P * y 1 + Q * y 2 + R * y 3 + S * y 4 := by
  rw [ip5]; simp

lemma half_le (P Q a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P * a + Q * b ≤ max P Q := by
  have := mul_le_mul_of_nonneg_right (le_max_left P Q) ha
  have := mul_le_mul_of_nonneg_right (le_max_right P Q) hb
  have hs : max P Q * a + max P Q * b = max P Q := by rw [← mul_add, hab, mul_one]
  linarith

lemma ipU2_le (y : Fin 5 → ℝ) (hy : y ∈ p2.seqPoly) :
    P * y 1 + Q * y 2 ≤ max P Q ∧ R * y 3 + S * y 4 ≤ max R S := by
  obtain ⟨h0, e0, e1, hnn⟩ := (seq2 y).1 hy
  exact ⟨half_le P Q _ _ (hnn 1) (hnn 2) (by linarith), half_le R S _ _ (hnn 3) (hnn 4) (by linarith)⟩

lemma valq (a b : Bool) : ip (U2 P Q R S) (q a b) =
    (if a then P else Q) + (if b then R else S) := by
  rw [ipU2]; cases a <;> cases b <;> simp

lemma us2_1 : p2.ustar (U2 P Q R S) 1 = P + max R S := by
  have hub : ∀ y ∈ p2.seqPoly, y 1 = 1 → ip (U2 P Q R S) y ≤ P + max R S := by
    intro y hy h1
    obtain ⟨h0, e0, e1, hnn⟩ := (seq2 y).1 hy
    have h2 : y 2 = 0 := by linarith
    have := (ipU2_le P Q R S y hy).2
    rw [ipU2, h1, h2]; linarith
  rcases le_total R S with h | h
  · exact ustar_eq_of p2 _ 1 _ (q true false) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_right h]; simp) hub
  · exact ustar_eq_of p2 _ 1 _ (q true true) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_left h]; simp) hub

lemma us2_2 : p2.ustar (U2 P Q R S) 2 = Q + max R S := by
  have hub : ∀ y ∈ p2.seqPoly, y 2 = 1 → ip (U2 P Q R S) y ≤ Q + max R S := by
    intro y hy h2
    obtain ⟨h0, e0, e1, hnn⟩ := (seq2 y).1 hy
    have h1 : y 1 = 0 := by linarith
    have := (ipU2_le P Q R S y hy).2
    rw [ipU2, h1, h2]; linarith
  rcases le_total R S with h | h
  · exact ustar_eq_of p2 _ 2 _ (q false false) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_right h]; simp) hub
  · exact ustar_eq_of p2 _ 2 _ (q false true) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_left h]; simp) hub

lemma us2_3 : p2.ustar (U2 P Q R S) 3 = R + max P Q := by
  have hub : ∀ y ∈ p2.seqPoly, y 3 = 1 → ip (U2 P Q R S) y ≤ R + max P Q := by
    intro y hy h3
    obtain ⟨h0, e0, e1, hnn⟩ := (seq2 y).1 hy
    have h4 : y 4 = 0 := by linarith
    have := (ipU2_le P Q R S y hy).1
    rw [ipU2, h3, h4]; linarith
  rcases le_total P Q with h | h
  · exact ustar_eq_of p2 _ 3 _ (q false true) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_right h]; simp; ring) hub
  · exact ustar_eq_of p2 _ 3 _ (q true true) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_left h]; simp; ring) hub

lemma us2_4 : p2.ustar (U2 P Q R S) 4 = S + max P Q := by
  have hub : ∀ y ∈ p2.seqPoly, y 4 = 1 → ip (U2 P Q R S) y ≤ S + max P Q := by
    intro y hy h4
    obtain ⟨h0, e0, e1, hnn⟩ := (seq2 y).1 hy
    have h3 : y 3 = 0 := by linarith
    have := (ipU2_le P Q R S y hy).1
    rw [ipU2, h3, h4]; linarith
  rcases le_total P Q with h | h
  · exact ustar_eq_of p2 _ 4 _ (q false false) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_right h]; simp; ring) hub
  · exact ustar_eq_of p2 _ 4 _ (q true false) (q_mem _ _) (by simp)
      (by rw [valq, max_eq_left h]; simp; ring) hub

lemma us2_0 : p2.ustar (U2 P Q R S) 0 = max P Q + max R S := by
  have hub : ∀ y ∈ p2.seqPoly, y 0 = 1 → ip (U2 P Q R S) y ≤ max P Q + max R S := by
    intro y hy _
    have := ipU2_le P Q R S y hy
    rw [ipU2]; linarith [this.1, this.2]
  have key : ∀ a b : Bool, (if a then P else Q) = max P Q → (if b then R else S) = max R S →
      p2.ustar (U2 P Q R S) 0 = max P Q + max R S := fun a b ha hb =>
    ustar_eq_of p2 _ 0 _ (q a b) (q_mem _ _) (by simp) (by rw [valq, ha, hb]) hub
  rcases le_total P Q with h | h <;> rcases le_total R S with h' | h'
  · exact key false false (by simp [max_eq_right h]) (by simp [max_eq_right h'])
  · exact key false true (by simp [max_eq_right h]) (by simp [max_eq_left h'])
  · exact key true false (by simp [max_eq_left h]) (by simp [max_eq_right h'])
  · exact key true true (by simp [max_eq_left h]) (by simp [max_eq_left h'])

end U2


lemma classify (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (x : game.Profile)
    (h : game.IsEpsSeqProperEq ε x) :
    x 1 1 = 1 / 2 ∧ x 1 2 = 1 / 2 ∧ x 1 3 = 1 / 2 ∧ x 1 4 = 1 / 2 ∧ x 0 4 = x 0 6 ∧
      x 0 3 ≤ ε * x 0 4 ∧ x 0 5 ≤ ε * x 0 6 ∧ x 0 ∈ p1.seqPoly ∧ (∀ σ, 0 < x 0 σ) := by
  have h1 : p1.IsSeqProperBR (game.uvec 0 x) ε (x 0) := h 0
  have h2 : p2.IsSeqProperBR (game.uvec 1 x) ε (x 1) := h 1
  rw [uvec0] at h1
  rw [uvec1] at h2
  obtain ⟨hX, hXp, hXo⟩ := h1
  obtain ⟨hY, hYp, hYo⟩ := h2
  have hXo' : ∀ σ σ', p1.ustar (U1 (-(2 * x 1 1 + x 1 2)) (-(x 1 3)) (-(x 1 1 + 2 * x 1 2))
      (-(x 1 4))) σ < p1.ustar (U1 (-(2 * x 1 1 + x 1 2)) (-(x 1 3)) (-(x 1 1 + 2 * x 1 2))
      (-(x 1 4))) σ' → x 0 σ ≤ ε * x 0 σ' := hXo
  have hYo' : ∀ σ σ', p2.ustar (U2 (2 * x 0 3 + x 0 5) (x 0 3 + 2 * x 0 5) (x 0 4) (x 0 6)) σ <
      p2.ustar (U2 (2 * x 0 3 + x 0 5) (x 0 3 + 2 * x 0 5) (x 0 4) (x 0 6)) σ' →
      x 1 σ ≤ ε * x 1 σ' := hYo
  obtain ⟨X0, E0, E1, E2, Xnn⟩ := (seq1 (x 0)).1 hX
  obtain ⟨Y0, F0, F1, Ynn⟩ := (seq2 (x 1)).1 hY
  have hY1 := hYp 1
  have hY2 := hYp 2
  have hY3 := hYp 3
  have hY4 := hYp 4
  have hX1 := hXp 1
  have hX2 := hXp 2
  have hX4 := hXp 4
  have hX5 := hXp 5
  have hX6 := hXp 6
  -- F1: gifts are dominated
  have g3 : x 0 3 ≤ ε * x 0 4 := hXo' 3 4 (by rw [us1_3, us1_4]; linarith)
  have g5 : x 0 5 ≤ ε * x 0 6 := hXo' 5 6 (by rw [us1_5, us1_6]; linarith)
  have mAB : max (-(2 * x 1 1 + x 1 2)) (-(x 1 3)) = -(x 1 3) := max_eq_right (by linarith)
  have mCD : max (-(x 1 1 + 2 * x 1 2)) (-(x 1 4)) = -(x 1 4) := max_eq_right (by linarith)
  have u1v : p1.ustar (U1 (-(2 * x 1 1 + x 1 2)) (-(x 1 3)) (-(x 1 1 + 2 * x 1 2)) (-(x 1 4))) 1
      = -(x 1 3) := by rw [us1_1, mAB]
  have u2v : p1.ustar (U1 (-(2 * x 1 1 + x 1 2)) (-(x 1 3)) (-(x 1 1 + 2 * x 1 2)) (-(x 1 4))) 2
      = -(x 1 4) := by rw [us1_2, mCD]
  have hεε : ε * (1 + ε) ≤ 5 / 16 := by nlinarith [mul_le_mul hε hε hε0.le (by norm_num : (0:ℝ) ≤ 1/4)]
  -- F2: equal NoGift masses
  have e46 : x 0 4 = x 0 6 := by
    rcases lt_trichotomy (x 0 4) (x 0 6) with hl | he | hg
    · exfalso
      have hy : x 1 3 ≤ ε * x 1 4 := hYo' 3 4 (by rw [us2_3, us2_4]; linarith)
      have := mul_lt_mul_of_pos_right (show ε < 1 by linarith) hY4
      have hy' : x 1 3 < x 1 4 := by linarith
      have hx : x 0 2 ≤ ε * x 0 1 := hXo' 2 1 (by rw [u1v, u2v]; linarith)
      have : ε * x 0 1 ≤ ε * ((1 + ε) * x 0 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hε0.le
      have := mul_le_mul_of_nonneg_right hεε hX4.le
      have := Xnn 5
      linarith
    · exact he
    · exfalso
      have hy : x 1 4 ≤ ε * x 1 3 := hYo' 4 3 (by rw [us2_3, us2_4]; linarith)
      have := mul_lt_mul_of_pos_right (show ε < 1 by linarith) hY3
      have hy' : x 1 4 < x 1 3 := by linarith
      have hx : x 0 1 ≤ ε * x 0 2 := hXo' 1 2 (by rw [u1v, u2v]; linarith)
      have : ε * x 0 2 ≤ ε * ((1 + ε) * x 0 6) :=
        mul_le_mul_of_nonneg_left (by linarith) hε0.le
      have := mul_le_mul_of_nonneg_right hεε hX6.le
      have := Xnn 3
      linarith
  -- F3: uniform after NoGift
  have hX3 := Xnn 3
  have hX5' := Xnn 5
  have hε1 : ε < 1 := by linarith
  have e34 : x 1 3 = x 1 4 := by
    rcases lt_trichotomy (x 1 3) (x 1 4) with hl | he | hg
    · exfalso
      have hx : x 0 2 ≤ ε * x 0 1 := hXo' 2 1 (by rw [u1v, u2v]; linarith)
      have b1 : x 0 1 ≤ (1 + ε) * x 0 4 := by linarith
      have b2 : (1 + ε) * x 0 4 ≤ (1 + ε) * x 0 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have : ε * x 0 1 ≤ ε * ((1 + ε) * x 0 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hε0.le
      have := mul_le_mul_of_nonneg_right hεε hX2.le
      linarith
    · exact he
    · exfalso
      have hx : x 0 1 ≤ ε * x 0 2 := hXo' 1 2 (by rw [u1v, u2v]; linarith)
      have b1 : x 0 2 ≤ (1 + ε) * x 0 6 := by linarith
      have b2 : (1 + ε) * x 0 6 ≤ (1 + ε) * x 0 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have : ε * x 0 2 ≤ ε * ((1 + ε) * x 0 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hε0.le
      have := mul_le_mul_of_nonneg_right hεε hX1.le
      linarith
  -- F4: uniform after Gift
  have e12 : x 1 1 = x 1 2 := by
    rcases lt_trichotomy (x 1 1) (x 1 2) with hl | he | hg
    · exfalso
      have hx : x 0 5 ≤ ε * x 0 3 := hXo' 5 3 (by rw [us1_3, us1_5]; linarith)
      have := mul_lt_mul_of_pos_right hε1 (hXp 3)
      have hx' : x 0 5 < x 0 3 := by linarith
      have hy : x 1 2 ≤ ε * x 1 1 := hYo' 2 1 (by rw [us2_1, us2_2]; linarith)
      have := mul_lt_mul_of_pos_right hε1 hY1
      linarith
    · exact he
    · exfalso
      have hx : x 0 3 ≤ ε * x 0 5 := hXo' 3 5 (by rw [us1_3, us1_5]; linarith)
      have := mul_lt_mul_of_pos_right hε1 hX5
      have hx' : x 0 3 < x 0 5 := by linarith
      have hy : x 1 1 ≤ ε * x 1 2 := hYo' 1 2 (by rw [us2_1, us2_2]; linarith)
      have := mul_lt_mul_of_pos_right hε1 hY2
      linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, e46, g3, g5, hX, hXp⟩


open Filter Topology

lemma lim_eq {f g : ℕ → ℝ} {a b : ℝ} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (h : ∀ᶠ t in atTop, f t = g t) : a = b :=
  tendsto_nhds_unique (hf.congr' h) hg

lemma unique_of_seqProper (x : game.Profile) (h : game.IsSeqProperEq x) : x = xstar := by
  obtain ⟨xt, εt, hpos, hε, hx, hall⟩ := h
  have hev : ∀ᶠ t in atTop, εt t ≤ 1 / 4 := hε.eventually (ge_mem_nhds (by norm_num))
  have hcl := hev.mono fun t ht => classify (εt t) (hpos t) ht (xt t) (hall t)
  have hc : ∀ i σ, Tendsto (fun t => xt t i σ) atTop (𝓝 (x i σ)) := fun i σ =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hx i) σ
  have hsq : ∀ᶠ t in atTop, xt t 0 0 = 1 ∧ xt t 0 0 = xt t 0 1 + xt t 0 2 ∧
      xt t 0 1 = xt t 0 3 + xt t 0 4 ∧ xt t 0 2 = xt t 0 5 + xt t 0 6 ∧ (∀ σ, 0 ≤ xt t 0 σ) :=
    hcl.mono fun t ht => (seq1 _).1 ht.2.2.2.2.2.2.2.1
  have hY : ∀ᶠ t in atTop, (xt t 1 : Fin 5 → ℝ) ∈ p2.seqPoly :=
    Eventually.of_forall fun t => (hall t 1).1
  -- player 2
  have y0 : x 1 0 = 1 := lim_eq (hc 1 0) tendsto_const_nhds (hY.mono fun t ht => ((seq2 _).1 ht).1)
  have y1 : x 1 1 = 1 / 2 := lim_eq (hc 1 1) tendsto_const_nhds (hcl.mono fun t ht => ht.1)
  have y2 : x 1 2 = 1 / 2 := lim_eq (hc 1 2) tendsto_const_nhds (hcl.mono fun t ht => ht.2.1)
  have y3 : x 1 3 = 1 / 2 := lim_eq (hc 1 3) tendsto_const_nhds (hcl.mono fun t ht => ht.2.2.1)
  have y4 : x 1 4 = 1 / 2 := lim_eq (hc 1 4) tendsto_const_nhds (hcl.mono fun t ht => ht.2.2.2.1)
  -- player 1
  have x0 : x 0 0 = 1 := lim_eq (hc 0 0) tendsto_const_nhds (hsq.mono fun t ht => ht.1)
  have x46 : x 0 4 = x 0 6 := lim_eq (hc 0 4) (hc 0 6) (hcl.mono fun t ht => ht.2.2.2.2.1)
  have x012 : x 0 0 = x 0 1 + x 0 2 :=
    lim_eq (hc 0 0) ((hc 0 1).add (hc 0 2)) (hsq.mono fun t ht => ht.2.1)
  have x134 : x 0 1 = x 0 3 + x 0 4 :=
    lim_eq (hc 0 1) ((hc 0 3).add (hc 0 4)) (hsq.mono fun t ht => ht.2.2.1)
  have x256 : x 0 2 = x 0 5 + x 0 6 :=
    lim_eq (hc 0 2) ((hc 0 5).add (hc 0 6)) (hsq.mono fun t ht => ht.2.2.2.1)
  have small : ∀ k j : Fin 7, (∀ᶠ t in atTop, xt t 0 k ≤ εt t * xt t 0 j) → x 0 k = 0 := by
    intro k j hk
    have hup : ∀ᶠ t in atTop, xt t 0 k ≤ εt t := by
      filter_upwards [hk, hsq] with t h1 h2
      obtain ⟨a0, a1, a2, a3, ann⟩ := h2
      have hj : xt t 0 j ≤ 1 := by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          linarith [ann 0, ann 1, ann 2, ann 3, ann 4, ann 5, ann 6]
      have := mul_le_mul_of_nonneg_left hj (hpos t).le
      linarith
    have hlo : ∀ᶠ t in atTop, 0 ≤ xt t 0 k := hsq.mono fun t ht => ht.2.2.2.2 k
    have : Tendsto (fun t => xt t 0 k) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε hlo hup
    exact tendsto_nhds_unique (hc 0 k) this
  have x3 : x 0 3 = 0 := small 3 4 (hcl.mono fun t ht => ht.2.2.2.2.2.1)
  have x5 : x 0 5 = 0 := small 5 6 (hcl.mono fun t ht => ht.2.2.2.2.2.2.1)
  funext i σ
  fin_cases i
  · fin_cases σ <;> simp <;> linarith
  · fin_cases σ <;> simp <;> linarith


/-- The `ε`-sequentially proper equilibria used for existence. -/
noncomputable abbrev prof (ε : ℝ) : game.Profile
  | 0 => ![1, 1 / 2, 1 / 2, ε / (2 * (1 + ε)), 1 / (2 * (1 + ε)), ε / (2 * (1 + ε)), 1 / (2 * (1 + ε))]
  | 1 => ![1, 1 / 2, 1 / 2, 1 / 2, 1 / 2]

lemma prof_eq (ε : ℝ) (hε0 : 0 < ε) : game.IsEpsSeqProperEq ε (prof ε) := by
  set c := ε / (2 * (1 + ε)) with hc
  set hh := 1 / (2 * (1 + ε)) with hhh
  have hc0 : 0 < c := by positivity
  have hh0 : 0 < hh := by positivity
  have hch : c + hh = 1 / 2 := by rw [hc, hhh]; field_simp; ring
  have hceh : c = ε * hh := by rw [hc, hhh]; field_simp
  have hh1 : hh ≤ 1 / 2 := by linarith
  have hp0 : prof ε 0 = ![1, 1 / 2, 1 / 2, c, hh, c, hh] := rfl
  have hp1 : prof ε 1 = ![1, 1 / 2, 1 / 2, 1 / 2, 1 / 2] := rfl
  intro i
  fin_cases i
  · show p1.IsSeqProperBR (game.uvec 0 (prof ε)) ε (prof ε 0)
    have hu : game.uvec 0 (prof ε) = U1 (-(3 / 2)) (-(1 / 2)) (-(3 / 2)) (-(1 / 2)) := by
      rw [uvec0, hp1]; funext σ; fin_cases σ <;> simp <;> norm_num
    rw [hu, hp0]
    have hv : ∀ σ : Fin 7, p1.ustar (U1 (-(3 / 2)) (-(1 / 2)) (-(3 / 2)) (-(1 / 2))) σ =
        (![-(1 / 2), -(1 / 2), -(1 / 2), -(3 / 2), -(1 / 2), -(3 / 2), -(1 / 2)] : Fin 7 → ℝ) σ := by
      intro σ
      match σ with
      | 0 => rw [us1_0]; norm_num
      | 1 => rw [us1_1]; norm_num
      | 2 => rw [us1_2]; show _ = (-(1 / 2) : ℝ); norm_num
      | 3 => rw [us1_3]; show _ = (-(3 / 2) : ℝ); norm_num
      | 4 => rw [us1_4]; show _ = (-(1 / 2) : ℝ); norm_num
      | 5 => rw [us1_5]; show _ = (-(3 / 2) : ℝ); norm_num
      | 6 => rw [us1_6]; show _ = (-(1 / 2) : ℝ); norm_num
    refine ⟨mem_of_vals _ (by simp) (by simp; norm_num) (by simp; linarith)
      (by simp; linarith) (fun σ => by fin_cases σ <;> simp <;> positivity), ?_, ?_⟩
    · intro σ; fin_cases σ <;> simp <;> positivity
    · intro σ σ' hlt
      rw [hv σ, hv σ'] at hlt
      fin_cases σ <;> fin_cases σ' <;> simp at hlt ⊢ <;>
        (try norm_num at hlt ⊢) <;> nlinarith [hceh, hh1, hε0, hc0]
  · show p2.IsSeqProperBR (game.uvec 1 (prof ε)) ε (prof ε 1)
    have hu : game.uvec 1 (prof ε) = U2 (3 * c) (3 * c) hh hh := by
      rw [uvec1, hp0]; funext σ; fin_cases σ <;> simp <;> ring
    rw [hu, hp1]
    have hv : ∀ σ : Fin 5, p2.ustar (U2 (3 * c) (3 * c) hh hh) σ = 3 * c + hh := by
      intro σ
      match σ with
      | 0 => rw [us2_0]; simp
      | 1 => rw [us2_1]; simp
      | 2 => rw [us2_2]; simp
      | 3 => rw [us2_3]; simp; ring
      | 4 => rw [us2_4]; simp; ring
    refine ⟨mem2_of_vals _ (by simp) (by simp; norm_num) (by simp; norm_num)
      (fun σ => by fin_cases σ <;> simp <;> norm_num), ?_, ?_⟩
    · intro σ; fin_cases σ <;> simp <;> norm_num
    · intro σ σ' hlt
      rw [hv σ, hv σ'] at hlt
      exact absurd hlt (lt_irrefl _)


theorem unique_proper' (x : game.Profile) : game.IsNFProperEqPoint x ↔ x = xstar := by
  rw [← (theorem_4_2.2 game x)]
  constructor
  · exact unique_of_seqProper x
  · rintro rfl
    set e : ℕ → ℝ := fun t => 1 / 4 * (1 / ((t : ℝ) + 1)) with he
    have he0 : ∀ t, 0 < e t := fun t => by positivity
    have het : Tendsto e atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4 : ℝ)
      rw [mul_zero] at this; exact this
    have h1 : Tendsto (fun t => 1 + e t) atTop (𝓝 1) := by simpa using het.const_add 1
    have hcT : Tendsto (fun t => e t / (2 * (1 + e t))) atTop (𝓝 0) := by
      have := het.div (h1.const_mul 2) (by norm_num)
      rw [zero_div] at this; exact this
    have hhT : Tendsto (fun t => 1 / (2 * (1 + e t))) atTop (𝓝 (1 / 2)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).div (h1.const_mul 2) (by norm_num)
      rw [mul_one] at this; exact this
    refine ⟨fun t => prof (e t), e, he0, het, ?_, fun t => prof_eq (e t) (he0 t)⟩
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun σ => ?_
    fin_cases i
    · fin_cases σ
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact hcT
      · exact hhT
      · exact hcT
      · exact hhT
    · fin_cases σ <;> exact tendsto_const_nhds

end ProperEqExtensive.Christmas

open ProperEqExtensive.Christmas in
theorem solution (x : game.Profile) : game.IsNFProperEqPoint x ↔ x = xstar :=
  ProperEqExtensive.Christmas.unique_proper' x
