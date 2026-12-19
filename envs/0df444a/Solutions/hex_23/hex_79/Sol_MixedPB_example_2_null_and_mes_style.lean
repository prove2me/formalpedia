-- Prove2me | solution 1 for MixedPB.example_2_null_and_mes_style
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:39:47.024736+00:00
-- url     : https://prove2.me/submissions/3213db27-820d-4758-9a60-21df43be1ed8

import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB.Example2bLemma
open MixedPB

/-- One funded MES-Style step, with the successor state written out. -/
def fundStep (I : Instance 4 (Fin 3)) (s : MESStyleState 4 (Fin 3)) (p : Fin 3) (ρ : ℝ) :
    MESStyleState 4 (Fin 3) :=
  ⟨insert p s.processed,
    fun i => if i ∈ supporters I p then s.remaining i - min (s.remaining i) (ρ * I.cost p)
      else s.remaining i,
    fun i => if i ∈ supporters I p then s.paid i + min (s.remaining i) (ρ * I.cost p)
      else s.paid i⟩

lemma fundStep_paid (I : Instance 4 (Fin 3)) (s : MESStyleState 4 (Fin 3)) (p : Fin 3) (ρ : ℝ)
    (i : Fin 4) : (fundStep I s p ρ).paid i =
      if i ∈ supporters I p then s.paid i + min (s.remaining i) (ρ * I.cost p) else s.paid i :=
  rfl

lemma fundStep_step (I : Instance 4 (Fin 3)) (s : MESStyleState 4 (Fin 3)) (p : Fin 3) (ρ : ℝ)
    (hp : p ∉ s.processed) (hf : I.cost p ≤ ∑ i ∈ supporters I p, s.remaining i)
    (hρ : MESRate I I.cost ⟨s.processed, s.remaining⟩ p ρ) :
    MESStyleStep I p s (fundStep I s p ρ) :=
  ⟨hp, rfl, Or.inl ⟨hf, ρ, hρ, rfl, rfl⟩⟩

lemma rebal_four (I : Instance 4 (Fin 3)) (hB : I.budget = 32) (π b : Fin 4 → ℝ) (L : ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hsum : b 0 + b 1 + b 2 + b 3 = 8)
    (hend : ∀ i, π i + b i = L) (hL : 4 * L ≤ π 0 + π 1 + π 2 + π 3 + 8) :
    IsRebalanced I (1 / 4) π b ∧ IsMinimumVoterBudgetShare I π b (L * 4 / 32) := by
  have hE : IsMinimumEndowment π b L := ⟨fun i => (hend i).ge, 0, hend 0⟩
  refine ⟨⟨⟨hb0, ?_⟩, L, hE, ?_⟩, L, hE, (by rw [hB]; norm_num)⟩
  · rw [Fin.sum_univ_four, hB]; linarith
  · rintro b' L' ⟨hb0', hsum'⟩ ⟨hL', -⟩
    rw [Fin.sum_univ_four, hB] at hsum'
    have := hL' 0; have := hL' 1; have := hL' 2; have := hL' 3
    have := hend 0; have := hend 1; have := hend 2; have := hend 3
    nlinarith

end MixedPB.Example2bLemma

open MixedPB MixedPB.Example2bLemma in
theorem solution (I : Instance 4 (Fin 3)) (hB : I.budget = 32) (hc : I.cost = ![18, 6, 9])
    (hA : I.approvals = ![{0, 2}, {0}, {0, 1, 2}, {1, 2}]) :
    (IsNullPayment (fun _ : Fin 4 => (0 : ℝ)) ∧
      IsRebalanced I (1 / 4) (fun _ => 0) (fun _ => 2) ∧
      IsMinimumVoterBudgetShare I (fun _ => 0) (fun _ => 2) (1 / 4)) ∧
    (IsMESStylePayment I 32 {0, 1} ![6, 6, 8, 4] ∧
      IsRebalanced I (1 / 4) ![6, 6, 8, 4] ![2, 2, 0, 4] ∧
      IsMinimumVoterBudgetShare I ![6, 6, 8, 4] ![2, 2, 0, 4] 1) ∧
    (IsMESStylePayment I 32 {0, 1} ![13 / 2, 13 / 2, 8, 3] ∧
      IsRebalanced I (1 / 4) ![13 / 2, 13 / 2, 8, 3] ![3 / 2, 3 / 2, 0, 5] ∧
      IsMinimumVoterBudgetShare I ![13 / 2, 13 / 2, 8, 3] ![3 / 2, 3 / 2, 0, 5] 1) := by
  have s0 : supporters I 0 = {0, 1, 2} := by simp only [supporters, hA]; decide
  have s1 : supporters I 1 = {2, 3} := by simp only [supporters, hA]; decide
  have c0 : I.cost 0 = 18 := by rw [hc]; rfl
  have c1 : I.cost 1 = 6 := by rw [hc]; rfl
  have st : (mesStyleStart 32 : MESStyleState 4 (Fin 3)).remaining = fun _ => 8 := by
    funext i; simp [mesStyleStart]; norm_num
  refine ⟨⟨fun _ => rfl, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := rebal_four I hB (fun _ => 0) (fun _ => 2) 2 (fun _ => by norm_num) (by norm_num)
      (fun _ => by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  · -- order [p₁, p₂]
    have r1 : (fundStep I (mesStyleStart 32) 0 (1 / 3)).remaining = ![2, 2, 2, 8] := by
      funext i; fin_cases i <;> simp [fundStep, s0, c0, st] <;> norm_num
    have p1 : (fundStep I (mesStyleStart 32) 0 (1 / 3)).paid = ![6, 6, 6, 0] := by
      funext i; fin_cases i <;> simp [fundStep, s0, c0, st, mesStyleStart] <;> norm_num
    refine ⟨fundStep I (fundStep I (mesStyleStart 32) 0 (1 / 3)) 1 (2 / 3), .step _ _ _ 0 (fundStep_step I _ 0 _ (by simp [mesStyleStart]) ?_ ?_)
      (.step _ _ _ 1 (fundStep_step I _ 1 _ ?_ ?_ ?_) (.refl _)), ?_, ?_⟩
    · rw [s0, st]; simp [c0]; norm_num
    · refine ⟨by norm_num, ?_⟩; simp only [s0, st, c0]; simp <;> norm_num
    · simp [fundStep, mesStyleStart]
    · rw [s1, r1, c1]; simp <;> norm_num
    · refine ⟨by norm_num, ?_⟩; simp only [s1, r1, c1]; simp <;> norm_num
    · simp [fundStep, mesStyleStart]; decide
    · funext i; rw [fundStep_paid, p1, r1]; fin_cases i <;> simp [s1, c1] <;> norm_num
  · have := rebal_four I hB ![6, 6, 8, 4] ![2, 2, 0, 4] 8
      (fun i => by fin_cases i <;> simp) (by simp <;> norm_num)
      (fun i => by fin_cases i <;> simp <;> norm_num) (by simp <;> norm_num)
    norm_num at this; exact this
  · -- order [p₂, p₁]
    have r1 : (fundStep I (mesStyleStart 32) 1 (1 / 2)).remaining = ![8, 8, 5, 5] := by
      funext i; fin_cases i <;> simp [fundStep, s1, c1, st] <;> norm_num
    have p1 : (fundStep I (mesStyleStart 32) 1 (1 / 2)).paid = ![0, 0, 3, 3] := by
      funext i; fin_cases i <;> simp [fundStep, s1, c1, st, mesStyleStart] <;> norm_num
    refine ⟨fundStep I (fundStep I (mesStyleStart 32) 1 (1 / 2)) 0 (13 / 36), .step _ _ _ 1 (fundStep_step I _ 1 _ (by simp [mesStyleStart]) ?_ ?_)
      (.step _ _ _ 0 (fundStep_step I _ 0 _ ?_ ?_ ?_) (.refl _)), ?_, ?_⟩
    · rw [s1, st]; simp [c1]; norm_num
    · refine ⟨by norm_num, ?_⟩; simp only [s1, st, c1]; simp <;> norm_num
    · simp [fundStep, mesStyleStart]
    · rw [s0, r1, c0]; simp <;> norm_num
    · refine ⟨by norm_num, ?_⟩; simp only [s0, r1, c0]; simp <;> norm_num
    · simp [fundStep, mesStyleStart]
    · funext i; rw [fundStep_paid, p1, r1]; fin_cases i <;> simp [s0, c0] <;> norm_num
  · have := rebal_four I hB ![13 / 2, 13 / 2, 8, 3] ![3 / 2, 3 / 2, 0, 5] 8
      (fun i => by fin_cases i <;> simp <;> norm_num) (by simp <;> norm_num)
      (fun i => by fin_cases i <;> simp <;> norm_num) (by simp <;> norm_num)
    norm_num at this; exact this
