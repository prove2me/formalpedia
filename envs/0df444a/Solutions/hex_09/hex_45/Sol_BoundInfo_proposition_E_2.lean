-- Prove2me | solution 1 for BoundInfo.proposition_E_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:41:52.619035+00:00
-- url     : https://prove2.me/submissions/4c6882a2-9e4d-4c4a-9392-bb63be11162b

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false
open Classical
set_option autoImplicit false

open Classical

theorem e2_det {W : Type} [Fintype W] (κ : Option (Fin 2) → W → ℝ)
    (hind : BoundInfo.CondIndep (BoundInfo.degrade BoundInfo.tableI κ)) (w : W) :
    (4 * (κ (some 0) w + κ none w) - (κ (some 1) w + κ none w)) *
      ((κ (some 0) w + κ none w) - 4 * (κ (some 1) w + κ none w)) = 0 := by
  have h := hind 0 0 w
  simp [BoundInfo.degrade, BoundInfo.tableI, BoundInfo.tableISlice, Fintype.sum_option,
    Fin.sum_univ_two] at h
  linear_combination (-1296) * h

/-- `[[4,2],[2,1]]` and `[[1,2],[2,4]]`. -/
def e2A' : Matrix (Fin 2) (Fin 2) ℝ := !![4, 2; 2, 1]
def e2B' : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 4]

theorem e2_term {W : Type} [Fintype W] (κ : Option (Fin 2) → W → ℝ)
    (hind : BoundInfo.CondIndep (BoundInfo.degrade BoundInfo.tableI κ)) (w : W) (x y j : Fin 2) :
    (∑ z, BoundInfo.tableISlice z x y * κ z w) *
        (if κ (some 0) w + κ none w = 4 * (κ (some 1) w + κ none w) then
          (if j = 0 then (1 : ℝ) else 0) else (if j = 0 then 0 else 1)) =
      if j = 0 then 5 / 36 * e2A' x y *
          (if κ (some 0) w + κ none w = 4 * (κ (some 1) w + κ none w) then
            κ (some 1) w + κ none w else 0)
      else 5 / 36 * e2B' x y *
          (if κ (some 0) w + κ none w = 4 * (κ (some 1) w + κ none w) then
            0 else κ (some 0) w + κ none w) := by
  have hd := e2_det κ hind w
  by_cases hS : κ (some 0) w + κ none w = 4 * (κ (some 1) w + κ none w)
  · simp only [hS, if_true]
    fin_cases x <;> fin_cases y <;> fin_cases j <;>
      simp [BoundInfo.tableISlice, Fintype.sum_option, Fin.sum_univ_two, e2A'] <;>
      linarith
  · have h4 : 4 * (κ (some 0) w + κ none w) = κ (some 1) w + κ none w := by
      rcases mul_eq_zero.1 hd with h | h
      · linarith
      · exact absurd (by linarith) hS
    simp only [hS, if_false]
    fin_cases x <;> fin_cases y <;> fin_cases j <;>
      simp [BoundInfo.tableISlice, Fintype.sum_option, Fin.sum_univ_two, e2B'] <;>
      linarith

theorem e2_main {W : Type} [Fintype W] (κ : Option (Fin 2) → W → ℝ)
    (hκ : BoundInfo.IsChannel κ) (hind : BoundInfo.CondIndep (BoundInfo.degrade BoundInfo.tableI κ)) :
    ∃ ρ : Option (Fin 2) → Fin 2 → ℝ, BoundInfo.IsChannel ρ ∧
      BoundInfo.degrade BoundInfo.tableI ρ = BoundInfo.sourceJ := by
  set S : W → Prop := fun w => κ (some 0) w + κ none w = 4 * (κ (some 1) w + κ none w) with hSdef
  let g : W → Fin 2 → ℝ := fun w j =>
    if S w then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 1)
  let ρ : Option (Fin 2) → Fin 2 → ℝ := fun z j => ∑ w, κ z w * g w j
  have hg0 : ∀ w j, 0 ≤ g w j := fun w j => by
    simp only [g]; split_ifs <;> norm_num
  have hgs : ∀ w, ∑ j, g w j = 1 := fun w => by
    simp only [g, Fin.sum_univ_two]; split_ifs <;> simp_all
  set SY := ∑ w, (if S w then κ (some 1) w + κ none w else 0) with hSY
  set TX := ∑ w, (if S w then 0 else κ (some 0) w + κ none w) with hTX
  have hsum : ∀ z, ∑ w, κ z w = 1 := fun z => (hκ z).2
  have hX : 4 * SY + TX = 2 := by
    have : ∑ w, (κ (some 0) w + κ none w) = 2 := by
      rw [Finset.sum_add_distrib, hsum, hsum]; norm_num
    rw [← this, hSY, hTX, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : S w
    · simp only [h, if_true]; simp only [hSdef] at h; linarith
    · simp only [h, if_false]; ring
  have hY : SY + 4 * TX = 2 := by
    have : ∑ w, (κ (some 1) w + κ none w) = 2 := by
      rw [Finset.sum_add_distrib, hsum, hsum]; norm_num
    rw [← this, hSY, hTX, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : S w
    · simp only [h, if_true]; ring
    · simp only [h, if_false]
      have hd := e2_det κ hind w
      rcases mul_eq_zero.1 hd with h' | h'
      · linarith
      · exact absurd (by simp only [hSdef]; linarith) h
  have hSY2 : SY = 2 / 5 := by linarith
  have hTX2 : TX = 2 / 5 := by linarith
  refine ⟨ρ, fun z => ⟨fun j => Finset.sum_nonneg fun w _ => mul_nonneg ((hκ z).1 w) (hg0 w j), ?_⟩, ?_⟩
  · simp only [ρ]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hgs, mul_one]
    exact hsum z
  · funext p
    obtain ⟨x, y, j⟩ := p
    have e : BoundInfo.degrade BoundInfo.tableI ρ (x, y, j) =
        ∑ w, (∑ z, BoundInfo.tableISlice z x y * κ z w) * g w j := by
      simp only [BoundInfo.degrade, BoundInfo.tableI, ρ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by ring
    rw [e]
    have e' : ∑ w, (∑ z, BoundInfo.tableISlice z x y * κ z w) * g w j = ∑ w,
        (if j = 0 then 5 / 36 * e2A' x y *
          (if κ (some 0) w + κ none w = 4 * (κ (some 1) w + κ none w) then
            κ (some 1) w + κ none w else 0)
        else 5 / 36 * e2B' x y *
          (if κ (some 0) w + κ none w = 4 * (κ (some 1) w + κ none w) then
            0 else κ (some 0) w + κ none w)) :=
      Finset.sum_congr rfl fun w _ => e2_term κ hind w x y j
    have hSY' : (∑ w, if κ (some 0) w + κ none w = 4 * (κ (some 1) w + κ none w) then
        κ (some 1) w + κ none w else 0) = 2 / 5 := hSY2
    have hTX' : (∑ w, if κ (some 0) w + κ none w = 4 * (κ (some 1) w + κ none w) then
        0 else κ (some 0) w + κ none w) = 2 / 5 := hTX2
    rw [e']
    fin_cases j
    · simp only [Fin.zero_eta, if_true, ← Finset.mul_sum, hSY']
      fin_cases x <;> fin_cases y <;> simp [BoundInfo.sourceJ, BoundInfo.matA, e2A'] <;> norm_num
    · simp only [Fin.mk_one, one_ne_zero, if_false, ← Finset.mul_sum, hTX']
      fin_cases x <;> fin_cases y <;> simp [BoundInfo.sourceJ, BoundInfo.matB, e2B'] <;> norm_num

theorem solution {W : Type} [Fintype W] (κ : Option (Fin 2) → W → ℝ)
    (hκ : BoundInfo.IsChannel κ) (hind : BoundInfo.CondIndep (BoundInfo.degrade BoundInfo.tableI κ)) :
    ∃ ρ : Option (Fin 2) → Fin 2 → ℝ, BoundInfo.IsChannel ρ ∧
      BoundInfo.degrade BoundInfo.tableI ρ = BoundInfo.sourceJ :=
  e2_main κ hκ hind
