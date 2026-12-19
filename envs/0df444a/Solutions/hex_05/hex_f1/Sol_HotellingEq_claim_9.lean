-- Prove2me | solution 1 for HotellingEq.claim_9
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:39:44.125117+00:00
-- url     : https://prove2.me/submissions/c1417d4d-55a3-4f88-a562-3e967bb7dec0

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

open HotellingEq MeasureTheory

private def voters : IntInstance where
  R := 1
  R_pos := le_rfl
  Pv := {0}
  Pv_le := by simp
  Pv_nonempty := by simp
  F := fun _ => 1
  F_pos := by simp

private lemma pairPay {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    utilSet voters.μ {a,b} a = 1 ∧ utilSet voters.μ {a,b} b = 0 := by
  have hm : 0 < mid a b := by unfold mid; linarith
  have l : leftNbr {a,b} a = ⊥ := by simp [leftNbr, Finset.filter_insert, Finset.filter_singleton, hab.not_gt]
  have r : rightNbr {a,b} a = (b : WithTop ℝ) := by simp [rightNbr, Finset.filter_insert, Finset.filter_singleton, hab]
  have l' : leftNbr {a,b} b = (a : WithBot ℝ) := by simp [leftNbr, Finset.filter_insert, hab]
  have r' : rightNbr {a,b} b = ⊤ := by simp [rightNbr, Finset.filter_insert, hab.not_gt]
  simp only [utilSet, l, r, l', r']
  change massOf voters.μ (region ⊥ (mid a b)) - 0 / 2 - massOf voters.μ {mid a b} / 2 = 1 ∧
    massOf voters.μ (region (mid a b) ⊤) - massOf voters.μ {mid a b} / 2 - 0 / 2 = 0
  simp [massOf, IntInstance.μ, voters, Measure.dirac_apply, Set.indicator, region,
    hm.le, hm.not_ge, hm.ne]

private lemma equilibrium : IsPNE voters.μ voters.Pc {0,1} := by
  intro s hs x hx hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  have h : x ∈ Set.Icc (0 : ℝ) 1 := by simpa [voters, IntInstance.Pc] using hx
  have hx0 := lt_of_le_of_ne h.1 (Ne.symm hn.1)
  have hx1 := lt_of_le_of_ne h.2 hn.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · simp [show (0 : ℝ) ≠ 1 by norm_num, (pairPay h.1 hx1).1,
      (pairPay (le_refl 0) zero_lt_one).1]
  · have he : ({0,1} : Finset ℝ).erase 1 = {0} := by ext; simp; grind
    rw [he, Finset.pair_comm x 0, (pairPay (le_refl 0) hx0).2,
      (pairPay (le_refl 0) zero_lt_one).2]

theorem solution : ¬ (∀ (I : IntInstance) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ I.Pc)
    (hPNE : IsPNE I.μ I.Pc S) (s : ℝ) (hs : s ∈ S) (t : ℝ) (ht : rightNbr S s = (t : WithTop ℝ))
    (y : ℝ) (p : ℕ) (hp : p ∈ I.Pv) (hy : fr t (p : ℝ) = y) (hyl : leftNbr S s < (y : WithBot ℝ))
    (hys : y < s),
    ∃ q ∈ I.Pv, ∃ u : ℝ, rightNbr S t = (u : WithTop ℝ) ∧
      fr u (q : ℝ) ∈ Set.Ico (t - (s - y)) t) := by
  intro H
  have sub : (↑({0,1} : Finset ℝ) : Set ℝ) ⊆ voters.Pc := by
    simp [voters, IntInstance.Pc, Set.subset_def]
  have l : leftNbr {0,1} 0 = ⊥ := by norm_num [leftNbr, Finset.filter_insert, Finset.filter_singleton]
  have r : rightNbr {0,1} 0 = (1 : WithTop ℝ) := by norm_num [rightNbr, Finset.filter_insert, Finset.filter_singleton]
  have r' : rightNbr {0,1} 1 = ⊤ := by norm_num [rightNbr, Finset.filter_insert]
  obtain ⟨q, _, u, hu, _⟩ := H voters {0,1} sub equilibrium 0 (by simp) 1 r (-1) 0
    (by simp [voters]) (by norm_num [fr]) (by simp [l]) (by norm_num)
  simp [r'] at hu
