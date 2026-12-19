-- Prove2me | solution 1 for AutobidInapprox.sbe_equilibrium_revenue_range
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:21:34.25986+00:00
-- url     : https://prove2.me/submissions/17792a39-4490-4337-bbbf-5e0280287b69

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_7d.hex_16.Thm_AutobidInapprox_exact_is_approx_equilibrium

noncomputable section
open Classical
open AutobidInapprox

namespace SBER

def PI (ε : ℝ) : Instance (Fin 2) (Fin 2) :=
  { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }

theorem hho (ε : ℝ) (m : Fin 2 → ℝ) (i j : Fin 2) :
    (PI ε).highestOther m i j = max ((PI ε).bid m (1 - i) j) 0 := by
  unfold Instance.highestOther
  fin_cases i
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI ε).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
    rw [this, Finset.fold_singleton]; rfl
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI ε).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
    rw [this, Finset.fold_singleton]; rfl

theorem alloc (ε β : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 ≤ β) (hβ : β < 1 / 2)
    (hβε : 1 + β ≤ (1 + ε) * (1 - β) ^ 2) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ)
    (h : (PI ε).IsApproxEquilibrium β m x) :
    x 0 0 = 1 ∧ x 0 1 = 1 ∧ x 1 0 = 0 ∧ x 1 1 = 0 := by
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have hM : (PI ε).M = 2 / ε := rfl
  have h1β : 0 < 1 - β := by linarith
  -- bidder 1 never wins item 0
  have x10 : x 1 0 = 0 := by
    by_contra hne
    have hpos : 0 < x 1 0 := lt_of_le_of_ne (hx 1 0).1 (Ne.symm hne)
    have := htop 1 0 hpos 0
    simp [Instance.bid, PI] at this
    nlinarith [(hm 0).1]
  have hs0 := hsum 0
  have hs1 := hsum 1
  simp only [Fin.sum_univ_two] at hs0 hs1
  have x00 : x 0 0 = 1 := by linarith
  have x11 : x 1 1 = 0 := by
    by_contra hne
    have hpos : 0 < x 1 1 := lt_of_le_of_ne (hx 1 1).1 (Ne.symm hne)
    -- approximate RoS of bidder 1
    have r1 := hros 1
    simp only [Fin.sum_univ_two, hho] at r1
    simp [Instance.bid, PI, x10] at r1
    have hb1 : (1 - β) * (m 0 * ε) ≤ 1 := by
      have h' : x 1 1 * ((1 - β) * max (m 0 * ε) 0) ≤ x 1 1 * 1 := by nlinarith
      have := le_of_mul_le_mul_left h' hpos
      nlinarith [le_max_left (m 0 * ε) 0]
    -- bidder 0 is not at the cap
    have hm0 : m 0 ≠ (PI ε).M := by
      intro he
      rw [hM] at he
      rw [he, div_mul_cancel₀ _ hε.ne'] at hb1
      linarith
    have p0 := hpace 0 hm0
    simp only [Fin.sum_univ_two, hho] at p0
    simp [Instance.bid, PI, x00] at p0
    by_cases h01 : x 0 1 = 0
    · simp [h01] at p0
      linarith
    · have hpos' : 0 < x 0 1 := lt_of_le_of_ne (hx 0 1).1 (Ne.symm h01)
      have t0 := htop 0 1 hpos' 1
      simp [Instance.bid, PI] at t0
      have hm1 : 0 ≤ m 1 := by linarith [(hm 1).1]
      rw [max_eq_left hm1] at p0
      -- m 1 ≤ 1/(1-β)^2
      have hm1b : (1 - β) ^ 2 * m 1 ≤ 1 := by nlinarith
      have hx01 : x 0 1 < 1 := by linarith
      -- 1 + x01 ε ≤ (1+β) x01 m1 ≤ (1+β) x01 / (1-β)^2 ≤ (1+ε) x01
      have key : (1 - β) ^ 2 * (1 + x 0 1 * ε) ≤ (1 + β) * x 0 1 := by
        have := mul_le_mul_of_nonneg_left p0 (sq_nonneg (1 - β))
        have h2 : (1 - β) ^ 2 * ((1 + β) * (x 0 1 * m 1)) ≤ (1 + β) * x 0 1 := by
          have : (1 - β) ^ 2 * ((1 + β) * (x 0 1 * m 1)) = (1 + β) * x 0 1 * ((1 - β) ^ 2 * m 1) := by
            ring
          rw [this]
          have : 0 ≤ (1 + β) * x 0 1 := by positivity
          nlinarith
        linarith
      have hsq : 0 < (1 - β) ^ 2 := by positivity
      nlinarith
  have x01 : x 0 1 = 1 := by linarith
  exact ⟨x00, x01, x10, x11⟩

theorem hprice (ε : ℝ) (m : Fin 2 → ℝ) (i j : Fin 2) :
    (PI ε).price m i j = max 0 (max ((PI ε).bid m (1 - i) j) 0) := by
  unfold Instance.price Instance.effReserve
  rw [hho]
  simp [PI]

end SBER

open SBER

theorem solution (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    {r : ℝ | ∃ m x, I.IsEquilibrium m x ∧ r = I.revenue m x} = Set.Icc 1 (1 + ε) := by
  intro I
  change {r : ℝ | ∃ m x, (PI ε).IsEquilibrium m x ∧ r = (PI ε).revenue m x} = Set.Icc 1 (1 + ε)
  have hm1one : (1 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  have hV : (PI ε).Valid := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [PI] <;> linarith
    · exact hm1one
    · intro j; simp [PI]
    · intro i j; simp [PI]
  have hNR : (PI ε).NoReserve := ⟨fun _ => rfl, fun _ _ => rfl⟩
  ext r
  constructor
  · rintro ⟨m, x, heq, rfl⟩
    have h := exact_is_approx_equilibrium (PI ε) hV hNR 0 le_rfl m x heq
    obtain ⟨x00, x01, x10, x11⟩ := alloc ε 0 hε hε1 le_rfl (by norm_num) (by nlinarith) m x h
    obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
    have hm1 : 1 ≤ m 1 := (hm 1).1
    have hrev : (PI ε).revenue m x = m 1 := by
      unfold Instance.revenue
      simp only [Fin.sum_univ_two, hprice, x00, x01, x10, x11]
      simp [Instance.bid, PI]
      linarith
    have r0 := hros 0
    simp only [Fin.sum_univ_two, hho, x00, x01] at r0
    simp [Instance.bid, PI] at r0
    rw [hrev]
    exact ⟨hm1, r0.1⟩
  · rintro ⟨hr1, hr2⟩
    refine ⟨![2 / ε, r], fun i _ => if i = 0 then 1 else 0, ?_, ?_⟩
    · have hrM : r ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [PI, hm1one, hrM] <;> linarith
      · intro i j; fin_cases i <;> fin_cases j <;> simp
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij
        all_goals
          refine ⟨?_, ?_⟩
          · intro i'; fin_cases i' <;> simp [Instance.bid, PI] <;>
              nlinarith [div_mul_cancel₀ (2 : ℝ) hε.ne']
          · simp [Instance.effReserve, Instance.bid, PI] <;>
              nlinarith [div_mul_cancel₀ (2 : ℝ) hε.ne']
      · intro j; fin_cases j <;> simp
      · intro i; fin_cases i <;> simp only [Fin.sum_univ_two, hprice] <;> simp [Instance.bid, PI] <;>
          exact ⟨hr2, by linarith⟩
      · intro i hi; fin_cases i
        · simp [PI] at hi
        · simp only [Fin.sum_univ_two, hprice]; simp [Instance.bid, PI]
    · unfold Instance.revenue
      simp only [Fin.sum_univ_two, hprice]
      simp [Instance.bid, PI]
      linarith
