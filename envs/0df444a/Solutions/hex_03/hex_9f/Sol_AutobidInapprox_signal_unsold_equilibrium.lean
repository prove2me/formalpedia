-- Prove2me | solution 1 for AutobidInapprox.signal_unsold_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:52:29.818294+00:00
-- url     : https://prove2.me/submissions/08424942-6540-4a76-b77b-efd37c73f4aa

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical
open AutobidInapprox

theorem solution (γ : ℝ) (hγ : γ ≤ 1) :
    ∃ (I : Instance (Fin 1) (Fin 1)) (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      I.welfare x = 0 ∧ I.optAllocWelfare = 1 := by
  let I : Instance (Fin 1) (Fin 1) :=
    { val := fun _ _ => 1, M := 2, reserve := fun _ => 0, signal := fun _ _ => 1 }
  have heff : ∀ i j, I.effReserve i j = 1 := fun i j => by
    simp [Instance.effReserve, I]
  have hbid : ∀ i j, I.bid (fun _ => 1) i j = 1 := fun i j => by simp [Instance.bid, I]
  refine ⟨I, fun _ => 1, fun _ _ => 0, ⟨fun _ _ => by simp [I], by norm_num [I],
    fun _ => le_rfl, fun _ _ => by simp [I]⟩, fun _ => rfl,
    fun i j => ⟨by simp [I]; linarith, le_rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i; simp [I]
  · intro i j; simp
  · intro i j h; simp at h
  · intro j
    refine ⟨by simp, fun _ i _ => ⟨by rw [heff]; norm_num, by rw [heff, hbid]⟩⟩
  · intro i; simp
  · intro i _; simp
  · simp [Instance.welfare]
  · -- the only allocation gives the item to the single autobidder
    have hall : ∀ y : Fin 1 → Fin 1 → ℝ, IsAllocation y → I.welfare y = 1 := by
      intro y hy
      have h := hy.2 0
      simp only [Fin.sum_univ_one] at h
      simp [Instance.welfare, I, Fin.sum_univ_one]
      have : ∀ i j : Fin 1, y i j = y 0 0 := fun i j => by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simpa [this] using h
    have hset : {w | ∃ y, IsAllocation y ∧ w = I.welfare y} = {1} := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hall y hy
      · rintro rfl
        refine ⟨fun _ _ => 1, ⟨fun _ _ => by norm_num, fun j => by simp⟩, ?_⟩
        exact (hall _ ⟨fun _ _ => by norm_num, fun j => by simp⟩).symm
    unfold Instance.optAllocWelfare
    rw [hset, csSup_singleton]
