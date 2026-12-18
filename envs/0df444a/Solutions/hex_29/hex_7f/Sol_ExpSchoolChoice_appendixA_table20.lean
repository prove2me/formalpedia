-- Prove2me | solution 1 for ExpSchoolChoice.appendixA_table20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:36:19.93724+00:00
-- url     : https://prove2.me/submissions/8ba399d7-e618-4b99-939e-7170e6cf3f8f

import Definitions.hex_2e.hex_0f.Def_ExpSchoolChoice_Mechanisms
import Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances
import Theorems.hex_f5.hex_04.Thm_ExpSchoolChoice_footnote_3

set_option maxRecDepth 8192

open ExpSchoolChoice SchoolChoice.TTC

private def price : Fin 7 → ℕ := ![2,3,1,1,2,0,2]
private def level : Fin 7 → ℕ := ![2,4,1,1,3,0,1]

private theorem seatBound (w : Fin 7 → ℕ) (ν : Fin 18 → Fin 7)
    (h : IsMatching marketCap ν) :
    ∑ i, w (ν i) ≤ ∑ s, marketCap s * w s := by
  rw [← Finset.sum_fiberwise' Finset.univ ν w]
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (h s)

private theorem rmOptimal : marketMuRM ∈ rmSet marketCap marketPref := by
  refine ⟨?_, ?_⟩
  · unfold IsMatching
    decide +kernel
  rintro ⟨ν, hν, hlt⟩
  have pointwise : ∀ i s, rk (marketPref i) (marketMuRM i) + price (marketMuRM i) ≤
      rk (marketPref i) s + price s := by decide +kernel
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pointwise i (ν i))
  simp only [Finset.sum_add_distrib] at hsum
  have full : ∑ i, price (marketMuRM i) = ∑ s, marketCap s * price s := by decide +kernel
  have cap := seatBound price ν hν
  rw [full] at hsum
  exact Nat.not_lt_of_ge (Nat.le_of_add_le_add_right (hsum.trans (Nat.add_le_add_left cap _))) hlt

private theorem eadaEff : IsParetoEfficient marketCap marketPref marketMuEADA := by
  rintro ⟨ν, hm, hw, j, hj⟩
  have weak : ∀ i s, marketPref i s ≤ marketPref i (marketMuEADA i) →
      level (marketMuEADA i) ≤ level s := by decide +kernel
  have strict : ∀ i s, marketPref i s < marketPref i (marketMuEADA i) →
      level (marketMuEADA i) < level s := by decide +kernel
  have hs := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => weak i (ν i) (hw i))
    ⟨j, Finset.mem_univ _, strict j (ν j) hj⟩
  have full : ∑ i, level (marketMuEADA i) = ∑ s, marketCap s * level s := by decide +kernel
  have cap := seatBound level ν hm
  rw [full] at hs
  exact (Nat.not_lt_of_ge cap) hs

private theorem daOutput : da marketCap marketPref marketPri = (fun i => some (marketMuDA i)) := by
  apply funext
  decide +kernel

private theorem eadaOutput : eada marketCap marketPref marketPri = (fun i => some (marketMuEADA i)) := by
  apply funext
  decide +kernel

private theorem daFeasible : IsMatching marketCap marketMuDA := by
  unfold IsMatching
  decide +kernel

private theorem daInefficient : ¬ IsParetoEfficient marketCap marketPref marketMuDA := by
  intro h
  apply h
  refine ⟨marketMuEADA, ?_, ?_, 6, ?_⟩
  · unfold IsMatching
    decide +kernel
  all_goals decide +kernel

private theorem daStable : IsStable marketCap marketPref marketPri marketMuDA := by
  unfold IsStable Blocks
  decide +kernel

private theorem daTriples : (jeTriples marketPref marketPri marketMuDA).card = 0 := by
  decide +kernel

private theorem daStudents : (jeStudents marketPref marketPri marketMuDA).card = 0 := by
  decide +kernel

private theorem daProfile : rankProfile marketPref marketMuDA = [6, 4, 4, 1, 1, 0, 2] := by
  decide +kernel

private theorem daAverage : averageRank marketPref marketMuDA = 49 / 18 := by
  decide +kernel

private theorem eadaFeasible : IsMatching marketCap marketMuEADA := by
  unfold IsMatching
  decide +kernel

private theorem eadaUnstable : ¬ IsStable marketCap marketPref marketPri marketMuEADA := by
  unfold IsStable Blocks
  decide +kernel

private theorem eadaTriples : (jeTriples marketPref marketPri marketMuEADA).card = 3 := by
  decide +kernel

private theorem eadaStudents : (jeStudents marketPref marketPri marketMuEADA).card = 2 := by
  decide +kernel

private theorem eadaProfile : rankProfile marketPref marketMuEADA = [7, 5, 3, 1, 0, 0, 2] := by
  decide +kernel

private theorem eadaAverage : averageRank marketPref marketMuEADA = 44 / 18 := by
  decide +kernel

private theorem rmEff : IsParetoEfficient marketCap marketPref marketMuRM := by
  exact footnote_3.1 _ _ _ _ _ rmOptimal.1 rmOptimal.2

private theorem rmUnstable : ¬ IsStable marketCap marketPref marketPri marketMuRM := by
  unfold IsStable Blocks
  decide +kernel

private theorem rmTriples : (jeTriples marketPref marketPri marketMuRM).card = 30 := by
  decide +kernel

private theorem rmStudents : (jeStudents marketPref marketPri marketMuRM).card = 8 := by
  decide +kernel

private theorem rmProfile : rankProfile marketPref marketMuRM = [9, 7, 1, 1, 0, 0, 0] := by
  decide +kernel

private theorem rmAverage : averageRank marketPref marketMuRM = 30 / 18 := by
  decide +kernel

theorem solution :
    da marketCap marketPref marketPri = (fun i => some (marketMuDA i)) ∧
    eada marketCap marketPref marketPri = (fun i => some (marketMuEADA i)) ∧
    marketMuRM ∈ rmSet marketCap marketPref ∧
    -- DA row
    IsMatching marketCap marketMuDA ∧
    ¬ IsParetoEfficient marketCap marketPref marketMuDA ∧
    IsStable marketCap marketPref marketPri marketMuDA ∧
    (jeTriples marketPref marketPri marketMuDA).card = 0 ∧
    (jeStudents marketPref marketPri marketMuDA).card = 0 ∧
    rankProfile marketPref marketMuDA = [6, 4, 4, 1, 1, 0, 2] ∧
    averageRank marketPref marketMuDA = 49 / 18 ∧
    -- EADA row
    IsMatching marketCap marketMuEADA ∧
    IsParetoEfficient marketCap marketPref marketMuEADA ∧
    ¬ IsStable marketCap marketPref marketPri marketMuEADA ∧
    (jeTriples marketPref marketPri marketMuEADA).card = 3 ∧
    (jeStudents marketPref marketPri marketMuEADA).card = 2 ∧
    rankProfile marketPref marketMuEADA = [7, 5, 3, 1, 0, 0, 2] ∧
    averageRank marketPref marketMuEADA = 44 / 18 ∧
    -- RM row
    IsParetoEfficient marketCap marketPref marketMuRM ∧
    ¬ IsStable marketCap marketPref marketPri marketMuRM ∧
    (jeTriples marketPref marketPri marketMuRM).card = 30 ∧
    (jeStudents marketPref marketPri marketMuRM).card = 8 ∧
    rankProfile marketPref marketMuRM = [9, 7, 1, 1, 0, 0, 0] ∧
    averageRank marketPref marketMuRM = 30 / 18 := by
  exact ⟨daOutput, eadaOutput, rmOptimal, daFeasible, daInefficient, daStable, daTriples, daStudents, daProfile, daAverage, eadaFeasible, eadaEff, eadaUnstable, eadaTriples, eadaStudents, eadaProfile, eadaAverage, rmEff, rmUnstable, rmTriples, rmStudents, rmProfile, rmAverage⟩
