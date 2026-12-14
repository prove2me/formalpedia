-- Prove2me | solution 1 for QWildMatch.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:59.783266+00:00
-- url     : https://prove2.me/submissions/49a49877-2a21-496f-a968-9dc5bdbfba67

import Mathlib
import Definitions.hex_b7.hex_1d.Def_QWildMatch_pathCost

open QWildMatch

private lemma remaining_budget {a k : ℝ} {c : WithTop ℝ}
    (h : (a : WithTop ℝ) + c ≤ (k : WithTop ℝ)) :
    c ≤ ((k - a : ℝ) : WithTop ℝ) := by
  cases c using WithTop.recTopCoe with
  | top => simp at h
  | coe b =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
    exact WithTop.coe_le_coe.mpr (le_sub_iff_add_le.mpr (by rwa [add_comm]))

private lemma alignment_bounds {Sym : Type} [Fintype Sym] [Nonempty Sym] (cm : CostModel Sym)
    (P : List (Option Sym)) (w : List Sym) (o : List Op) (k : ℝ)
    (h : pathCost cm P w o ≤ (k : WithTop ℝ)) :
    (o.count Op.ins : ℝ) * cm.alpha + (o.count Op.del : ℝ) * cm.beta ≤ k ∧
    w.length + o.count Op.del = P.length + o.count Op.ins := by
  induction P, w, o using pathCost.induct generalizing k with
  | case1 =>
    rw [pathCost, ← WithTop.coe_zero, WithTop.coe_le_coe] at h
    simp [h]
  | case2 a P b w o ih =>
    rw [pathCost] at h
    obtain ⟨hc, hl⟩ := ih _ (remaining_budget h)
    simp
    exact ⟨hc.trans (sub_le_self _ (cm.μ_nonneg a b)), by omega⟩
  | case3 a P w o ih =>
    rw [pathCost] at h
    obtain ⟨hc, hl⟩ := ih _ (remaining_budget h)
    have hb : cm.beta ≤ cm.cdel a := Finset.inf'_le cm.cdel (Finset.mem_univ a)
    simp
    exact ⟨by linarith only [hc, hb], by omega⟩
  | case4 P b w o ih =>
    rw [pathCost] at h
    obtain ⟨hc, hl⟩ := ih _ (remaining_budget h)
    have ha : cm.alpha ≤ cm.cins b := Finset.inf'_le cm.cins (Finset.mem_univ b)
    simp
    exact ⟨by linarith only [hc, ha], by omega⟩
  | case5 o P w h₁ h₂ h₃ h₄ =>
    rw [pathCost.eq_5] at h <;> try assumption
    exact absurd h (WithTop.not_top_le_coe k)

theorem solution {Sym : Type} [Fintype Sym] [Nonempty Sym] (cm : CostModel Sym)
    (P : List (Option Sym)) (w : List Sym) (k : ℝ) (o : List Op)
    (ho : pathCost cm P w o ≤ ((k : ℝ) : WithTop ℝ)) :
    o.count Op.ins ≤ rPlus cm k ∧
    o.count Op.del ≤ rMinus cm k ∧
    (P.length : ℤ) - (rMinus cm k : ℤ) ≤ (w.length : ℤ) ∧
    (w.length : ℤ) ≤ (P.length : ℤ) + (rPlus cm k : ℤ) ∧
    ∀ t : ℕ, t ≤ o.length →
      -(rMinus cm k : ℤ) ≤ (textConsumed (o.take t) : ℤ) - (patternConsumed (o.take t) : ℤ) ∧
      (textConsumed (o.take t) : ℤ) - (patternConsumed (o.take t) : ℤ) ≤ (rPlus cm k : ℤ) := by
  have ha : 0 < cm.alpha :=
    (Finset.lt_inf'_iff _).mpr fun b _ => cm.cins_pos b
  have hb : 0 < cm.beta :=
    (Finset.lt_inf'_iff _).mpr fun a _ => cm.cdel_pos a
  obtain ⟨hc, hl⟩ := alignment_bounds cm P w o k ho
  have hr : o.count Op.ins ≤ rPlus cm k := by
    apply Nat.le_floor
    exact (le_div_iff₀ ha).mpr ((le_add_of_nonneg_right (by positivity)).trans hc)
  have hd : o.count Op.del ≤ rMinus cm k := by
    apply Nat.le_floor
    exact (le_div_iff₀ hb).mpr ((le_add_of_nonneg_left (by positivity)).trans hc)
  refine ⟨hr, hd, by omega, by omega, ?_⟩
  intro t _
  have hrt := (List.take_sublist t o).count_le Op.ins
  have hdt := (List.take_sublist t o).count_le Op.del
  unfold textConsumed patternConsumed
  omega
