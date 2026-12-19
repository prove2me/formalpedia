-- Prove2me | solution 1 for AutobidInapprox.revenue_equilibria_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:29:04.27269+00:00
-- url     : https://prove2.me/submissions/1b77ae0f-6f99-4cf4-9875-5de9491da860

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

open AutobidInapprox

theorem solution (δ M b : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 1 / δ ≤ M)
    (hb1 : 1 ≤ b) (hb : b ≤ 1 / δ) :
    let I : Instance (Fin 2) (Fin 1) :=
      { val := ![![1], ![δ]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium ![M, b] ![![1], ![0]] ∧
      I.welfare ![![1], ![0]] = 1 ∧ I.revenue ![M, b] ![![1], ![0]] = b * δ := by
  intro I
  have h1d : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hbd : b * δ ≤ 1 := by rwa [le_div_iff₀ hδ] at hb
  set m : Fin 2 → ℝ := ![M, b] with hm
  have hbid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have hbid0 : I.bid m 0 0 = M := by simp [Instance.bid, hm, I]
  have hbid1 : I.bid m 1 0 = b * δ := by simp [Instance.bid, hm, I]
  have hbidnn : ∀ i, 0 ≤ I.bid m i 0 := by
    intro i; fin_cases i
    · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, hbid0]; linarith
    · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, hbid1]; positivity
  have hho : ∀ i, I.highestOther m i 0 = max (I.bid m (1 - i) 0) 0 := by
    intro i
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' 0)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' 0)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by simp [Instance.effReserve, I]
  have hp0 : I.price m 0 0 = b * δ := by
    unfold Instance.price; rw [heff, hho, show (1 : Fin 2) - 0 = 1 from rfl, hbid1]
    rw [max_eq_left (show (0:ℝ) ≤ b * δ by positivity), max_eq_right (show (0:ℝ) ≤ b * δ by positivity)]
  have hp1 : I.price m 1 0 = M := by
    unfold Instance.price; rw [heff, hho, show (1 : Fin 2) - 1 = 0 from rfl, hbid0]
    rw [max_eq_left (show (0:ℝ) ≤ M by linarith), max_eq_right (show (0:ℝ) ≤ M by linarith)]
  have hM1 : 1 ≤ M := by linarith
  refine ⟨⟨?_, hM1, fun _ => le_rfl, fun _ _ => le_rfl⟩, ⟨fun _ => rfl, fun _ _ => rfl⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> linarith
  · intro i; fin_cases i <;> simp [hm] <;> constructor <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro i j hx
    fin_cases i <;> fin_cases j <;> simp at hx
    refine ⟨fun i' => ?_, by rw [heff]; exact hbidnn 0⟩
    show I.bid m i' 0 ≤ I.bid m 0 0
    fin_cases i'
    · exact le_rfl
    · show I.bid m 1 0 ≤ I.bid m 0 0
      rw [hbid0, hbid1]; linarith
  · intro j
    fin_cases j
    refine ⟨by simp [Fin.sum_univ_two], fun h => ?_⟩
    exfalso; simp [Fin.sum_univ_two] at h
  · intro i
    fin_cases i
    · simp only [Fin.sum_univ_one]
      show (1 : ℝ) * I.price m 0 0 ≤ 1 * I.val 0 0
      rw [hp0]; simp [I]; linarith
    · simp
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp
  · simp [Instance.welfare, Fin.sum_univ_two, I]
  · simp only [Instance.revenue, Fin.sum_univ_two, Fin.sum_univ_one]
    show (1 : ℝ) * I.price m 0 0 + 0 * I.price m 1 0 = b * δ
    rw [hp0]; ring
