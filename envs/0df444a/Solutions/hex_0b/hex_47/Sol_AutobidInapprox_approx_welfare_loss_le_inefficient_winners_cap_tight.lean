-- Prove2me | solution 1 for AutobidInapprox.approx_welfare_loss_le_inefficient_winners_cap_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:53:48.643035+00:00
-- url     : https://prove2.me/submissions/9ea1783b-fdcc-4a83-8773-4ce21bd90b8a

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M β : ℝ) (hM : 1 ≤ M) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧
      I.welfare x = (1 - β) * M ∧ I.optAllocWelfare = (2 - β) * M - (1 - β) ∧
      (1 - β) * I.M * (I.optAllocWelfare - I.welfare x) =
        (I.M - (1 - β)) * ∑ i, (if ∃ j, 0 < x i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then ∑ j, x i j * I.val i j else 0) := by
  have h1b : 0 < 1 - β := by linarith
  have hM1 : 0 ≤ M - 1 := by linarith
  let I : Instance (Fin 2) (Fin 2) :=
    { val := ![![1 - β, (1 - β) * (M - 1)], ![M, 0]], M := M, reserve := fun _ => 0,
      signal := fun _ _ => 0 }
  let m : Fin 2 → ℝ := ![M, 1]
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  have hho : ∀ i j, I.highestOther m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  have h00 : I.highestOther m 0 0 = M := by
    rw [hho]; simp [Instance.bid, m, I]; linarith
  have h01 : I.highestOther m 0 1 = 0 := by
    rw [hho]; simp [Instance.bid, m, I]
  have hW : I.welfare x = (1 - β) * M := by
    simp [Instance.welfare, Fin.sum_univ_two, x, I]; ring
  have hO : I.optAllocWelfare = (2 - β) * M - (1 - β) := by
    have hbd : ∀ y : Fin 2 → Fin 2 → ℝ, IsAllocation y →
        I.welfare y ≤ (2 - β) * M - (1 - β) := by
      intro y hy
      obtain ⟨hy01, hy1⟩ := hy
      have h0 := hy1 0; have h1 := hy1 1
      simp only [Fin.sum_univ_two] at h0 h1
      simp only [Instance.welfare, Fin.sum_univ_two, I]
      simp
      have e1 : 0 ≤ (M - (1 - β)) * y 0 0 := mul_nonneg (by linarith) (hy01 0 0).1
      have e2 : 0 ≤ ((1 - β) * (M - 1)) * (1 - y 0 1) :=
        mul_nonneg (by positivity) (by linarith [(hy01 0 1).2])
      nlinarith
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ⟨x, ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [x],
          fun j => by fin_cases j <;> simp [x, Fin.sum_univ_two]⟩, rfl⟩⟩
      · rintro w ⟨y, hy, rfl⟩; exact hbd y hy
    · apply le_csSup
      · exact ⟨(2 - β) * M - (1 - β), by rintro w ⟨y, hy, rfl⟩; exact hbd y hy⟩
      · refine ⟨![![0, 1], ![1, 0]], ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
          fun j => by fin_cases j <;> simp [Fin.sum_univ_two]⟩, ?_⟩
        simp [Instance.welfare, Fin.sum_univ_two, I]; ring
  have hkey : (1 - β) * M * ((2 - β) * M - (1 - β) - (1 - β) * M) =
      (M - (1 - β)) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
    have hc1 : ¬ ∃ j, 0 < x 1 j ∧
        I.val 1 j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) := by
      rintro ⟨j, hj, -⟩; fin_cases j <;> simp [x] at hj
    rw [Fin.sum_univ_two, if_neg hc1, add_zero]
    by_cases hc0 : ∃ j, 0 < x 0 j ∧
        I.val 0 j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
    · rw [if_pos hc0]
      simp [Fin.sum_univ_two, x, I]; ring
    · rw [if_neg hc0]
      have hlt : ¬ (1 - β < M) := by
        intro hlt
        refine hc0 ⟨0, by simp [x], lt_of_lt_of_le ?_ (Finset.le_sup' _ (Finset.mem_univ 1))⟩
        simpa [I] using hlt
      have hMe : M = 1 - β := by linarith
      rw [hMe]; ring
  refine ⟨I, m, x, rfl, ⟨?_, hM, fun _ => le_rfl, fun _ _ => le_rfl⟩,
    ⟨fun _ => rfl, fun _ _ => rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hW, hO, ?_⟩
  · clear hW hO hkey
    intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> nlinarith
  · clear hW hO hkey
    intro i; fin_cases i <;> simp [m, I] <;> linarith
  · clear hW hO hkey
    intro i j; fin_cases i <;> fin_cases j <;> simp [x]
  · clear hW hO hkey
    intro i j hx i'
    fin_cases i <;> fin_cases j <;> simp [x] at hx <;> fin_cases i' <;>
      simp [Instance.bid, m, I] <;>
      (first | nlinarith | (have hp : 0 ≤ M * ((1 - β) * (M - 1)) := by positivity
                            have hq : 0 ≤ M * (1 - β) := by positivity
                            nlinarith))
  · clear hW hO hkey
    intro j; fin_cases j <;> simp [x, Fin.sum_univ_two]
  · clear hW hO hkey
    intro i
    fin_cases i
    · simp [Fin.sum_univ_two, x, h00, h01, I]; nlinarith
    · simp [Fin.sum_univ_two, x]
  · clear hW hO hkey
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp [Fin.sum_univ_two, x]
  · rw [hO, hW]; exact hkey
