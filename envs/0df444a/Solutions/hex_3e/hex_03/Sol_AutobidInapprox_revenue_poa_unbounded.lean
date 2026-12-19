-- Prove2me | solution 1 for AutobidInapprox.revenue_poa_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:39:33.474547+00:00
-- url     : https://prove2.me/submissions/4edfda0a-d091-4f37-a44f-371a1907dea7

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_7d.hex_16.Thm_AutobidInapprox_exact_is_approx_equilibrium

noncomputable section
open Classical
open AutobidInapprox

namespace RPU

def PI (δ : ℝ) : Instance (Fin 2) (Fin 1) :=
  { val := ![![1], ![δ]], M := 1, reserve := fun _ => 0, signal := fun _ _ => 0 }

theorem hho (δ : ℝ) (m : Fin 2 → ℝ) (i : Fin 2) (j : Fin 1) :
    (PI δ).highestOther m i j = max ((PI δ).bid m (1 - i) j) 0 := by
  unfold Instance.highestOther
  fin_cases i
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI δ).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
    rw [this, Finset.fold_singleton]; rfl
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI δ).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
    rw [this, Finset.fold_singleton]; rfl

theorem hprice (δ : ℝ) (m : Fin 2 → ℝ) (i : Fin 2) (j : Fin 1) :
    (PI δ).price m i j = max 0 (max ((PI δ).bid m (1 - i) j) 0) := by
  unfold Instance.price Instance.effReserve
  rw [hho]
  simp [PI]

theorem opt (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : (PI δ).optAllocWelfare = 1 := by
  unfold Instance.optAllocWelfare
  apply IsGreatest.csSup_eq
  refine ⟨⟨![![1], ![0]], ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro j; fin_cases j; simp [Fin.sum_univ_two]
  · simp [Instance.welfare, Fin.sum_univ_two, PI]
  · rintro w ⟨x, ⟨hx, hsum⟩, rfl⟩
    have hs := hsum 0
    simp only [Fin.sum_univ_two] at hs
    have h1 := hx 1 0
    simp [Instance.welfare, Fin.sum_univ_two, PI]
    nlinarith

end RPU

open RPU

theorem solution (K : ℝ) :
    ∃ I : Instance (Fin 2) (Fin 1), I.Valid ∧ I.NoReserve ∧ (∃ m x, I.IsEquilibrium m x) ∧
      ∀ m x, I.IsEquilibrium m x → K * I.revenue m x < I.optAllocWelfare := by
  set δ : ℝ := 1 / (|K| + 2) with hδdef
  have hK2 : 0 < |K| + 2 := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [hδdef, div_lt_one hK2]; linarith [abs_nonneg K]
  have hKδ : K * δ < 1 := by
    have : K * δ = K / (|K| + 2) := by rw [hδdef]; ring
    rw [this, div_lt_one hK2]
    linarith [le_abs_self K, abs_nonneg K]
  have hV : (PI δ).Valid := by
    refine ⟨?_, le_rfl, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [PI] <;> linarith
    · intro j; simp [PI]
    · intro i j; simp [PI]
  have hNR : (PI δ).NoReserve := ⟨fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨PI δ, hV, hNR, ⟨![1, 1], ![![1], ![0]], ?_⟩, fun m x heq => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [PI]
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      refine ⟨?_, ?_⟩
      · intro i'; fin_cases i' <;> simp [Instance.bid, PI] <;> linarith
      · simp [Instance.effReserve, Instance.bid, PI]
    · intro j
      refine ⟨?_, ?_⟩
      · fin_cases j; simp [Fin.sum_univ_two]
      · intro hlt; fin_cases j; simp [Fin.sum_univ_two] at hlt
    · intro i; fin_cases i <;> simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton,
        hprice] <;> simp [Instance.bid, PI] <;> linarith
    · intro i hi; fin_cases i <;> simp [PI] at hi
  · have h := exact_is_approx_equilibrium (PI δ) hV hNR 0 le_rfl m x heq
    obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
    have hm0 : m 0 = 1 := le_antisymm (hm 0).2 (hm 0).1
    have hm1 : m 1 = 1 := le_antisymm (hm 1).2 (hm 1).1
    have x10 : x 1 0 = 0 := by
      by_contra hne
      have hpos : 0 < x 1 0 := lt_of_le_of_ne (hx 1 0).1 (Ne.symm hne)
      have := htop 1 0 hpos 0
      simp [Instance.bid, PI, hm0, hm1] at this
      linarith
    have hs := hsum 0
    simp only [Fin.sum_univ_two] at hs
    have x00 : x 0 0 = 1 := by linarith
    have hrev : (PI δ).revenue m x = δ := by
      unfold Instance.revenue
      simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, hprice]
      have h0 : (default : Fin 1) = 0 := rfl
      simp [Instance.bid, PI, h0, x00, x10, hm1]
      linarith
    rw [hrev, opt δ hδ0.le hδ1.le]
    exact hKδ
