-- Prove2me | solution 1 for FoundationsML.MultiClass.theta_margin_loss_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:08:40.978272+00:00
-- url     : https://prove2.me/submissions/a0824361-2489-432c-971f-3cc5c3f09f39

import Definitions.hex_5b.hex_e5.Def_FoundationsML_MultiClass_MarginFunction_v2
import Definitions.hex_d6.hex_82.Def_FoundationsML_MultiClass_MarginLossFunction

open FoundationsML.MultiClass

theorem theta_margin_eq_min {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (h : X × Y → ℝ) (θ : ℝ) (x : X) (y : Y) :
    (⨅ y' : Y, (h (x, y) - h (x, y') + θ * (if y' = y then 1 else 0)))
        = min θ (MarginFunction h x y) := by
  set S : Set ℝ := (fun y' : Y => h (x, y')) '' {y' : Y | y' ≠ y} with hS
  have hfin : S.Finite := Set.toFinite _
  have hne : S.Nonempty := by
    obtain ⟨z, hz⟩ := exists_ne y
    exact ⟨_, z, hz, rfl⟩
  have hbdd : BddAbove S := hfin.bddAbove
  have hle : ∀ y', y' ≠ y → h (x, y') ≤ sSup S := fun y' hy' => le_csSup hbdd ⟨y', hy', rfl⟩
  obtain ⟨z, hz, hzM⟩ : sSup S ∈ S := hne.csSup_mem hfin
  unfold MarginFunction
  rw [← hS]
  apply le_antisymm
  · apply le_min
    · refine (ciInf_le (Finite.bddBelow_range _) y).trans ?_
      simp
    · refine (ciInf_le (Finite.bddBelow_range _) z).trans ?_
      simp only at hzM
      have hz' : z ≠ y := hz
      simp [hz', hzM]
  · apply le_ciInf
    intro y'
    by_cases hy : y' = y
    · subst hy; simp
    · simp only [hy, if_false, mul_zero, add_zero]
      exact (min_le_right _ _).trans (by linarith [hle y' hy])

theorem solution {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (h : X × Y → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (x : X) (y : Y) :
    (⨅ y' : Y, (h (x, y) - h (x, y') + 2 * ρ * (if y' = y then 1 else 0)))
        ≤ MarginFunction h x y ∧
    MarginLossFunction ρ (⨅ y' : Y, (h (x, y) - h (x, y') + 2 * ρ * (if y' = y then 1 else 0)))
        = MarginLossFunction ρ (MarginFunction h x y) := by
  rw [theta_margin_eq_min]
  refine ⟨min_le_right _ _, ?_⟩
  set r := MarginFunction h x y
  rcases le_total r (2 * ρ) with hr | hr
  · rw [min_eq_right hr]
  · rw [min_eq_left hr]
    unfold MarginLossFunction
    have h1 : ¬ (2 * ρ ≤ 0) := by linarith
    have h2 : ¬ (2 * ρ ≤ ρ) := by linarith
    have h3 : ¬ (r ≤ 0) := by linarith
    by_cases h4 : r ≤ ρ
    · exfalso; linarith
    · simp [h1, h2, h3, h4]
