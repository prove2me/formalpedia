-- Prove2me | solution 1 for Noba2021.Bridges.negativeTimeRegulatorZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:18:57.758751+00:00
-- url     : https://prove2.me/submissions/101c54e3-565b-4682-9bb9-dfb85c99ea9b

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib.Tactic

set_option autoImplicit false
open Set Filter Topology ProbabilityTheory Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal Topology

private theorem sup_zero {h : ℝ → ℝ} {t : ℝ} (hz : ∀ s ≤ t, h s = 0) : rsup h t = 0 := by
  have hfun : (fun s : Iic t => h s) = fun _ => (0 : ℝ) := funext fun s => hz s s.2
  letI : Nonempty (Iic t) := ⟨⟨t, mem_Iic.2 le_rfl⟩⟩
  unfold rsup
  rw [hfun, ciSup_const]

private theorem iter_zero_of_initial_band (y : ℝ → ℝ) (c T : ℝ)
    (hy : ∀ s ≤ T, 0 ≤ y s ∧ y s ≤ c) (n : ℕ) :
    ∀ t ≤ T, (iter y c n).1 t = 0 ∧ (iter y c n).2 t = 0 := by
  have hU (R : ℝ → ℝ) (hR : ∀ s ≤ T, R s = 0) (t : ℝ) (ht : t ≤ T) :
      updL y c R t = 0 := by
    exact sup_zero fun s hs => by
      rw [hR s (hs.trans ht)]
      exact max_eq_left (by linarith [(hy s (hs.trans ht)).2])
  have hL (L : ℝ → ℝ) (hL : ∀ s ≤ T, L s = 0) (t : ℝ) (ht : t ≤ T) :
      updR y L t = 0 := by
    exact sup_zero fun s hs => by
      rw [hL s (hs.trans ht)]
      exact max_eq_left (by linarith [(hy s (hs.trans ht)).1])
  induction n with
  | zero => intro t ht; exact ⟨rfl, hL _ (fun _ _ => rfl) t ht⟩
  | succ n ih =>
    intro t ht
    have hu : ∀ s ≤ T, updL y c (iter y c n).2 s = 0 :=
      fun s hs => hU _ (fun z hz => (ih z hz).2) s hs
    exact ⟨hu t ht, hL _ hu t ht⟩


theorem solution (y : ℝ → ℝ) (a : ℝ)
    (hy : ∀ t < 0, 0 ≤ y t ∧ y t ≤ a) :
    ∀ t < 0, Lst y a t = 0 ∧ Rst y a t = 0 := by
  intro t ht
  have hb (s : ℝ) (hs : s ≤ t) := hy s (hs.trans_lt ht)
  constructor
  · simp [Lst, fun n => (iter_zero_of_initial_band y a t hb n t le_rfl).1]
  · simp [Rst, fun n => (iter_zero_of_initial_band y a t hb n t le_rfl).2]
