-- Prove2me | solution 1 for Noba2021.Bridges.largerBandRegulatorBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:16:58.144202+00:00
-- url     : https://prove2.me/submissions/fcee5832-c169-4092-82f3-d2b95700257d

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

theorem solution (y z L R : ℝ → ℝ) (a b : ℝ)
    (hy : ∀ t, z t ≤ y t ∧ y t-b ≤ z t-a)
    (hmL : Monotone L) (hmR : Monotone R)
    (hL0 : ∀ t, 0 ≤ L t) (hR0 : ∀ t, 0 ≤ R t)
    (hs : ∀ t, z t-L t+R t ∈ Icc 0 a) :
    ∀ t, Lst y b t ≤ L t ∧ Rst y b t ≤ R t := by
  have hL (R' : ℝ → ℝ) (hR : ∀ t, R' t ≤ R t) (t : ℝ) :
      updL y b R' t ≤ L t := by
    unfold updL rsup
    letI : Nonempty (Iic t) := ⟨⟨t,mem_Iic.mpr le_rfl⟩⟩
    apply ciSup_le
    intro u
    apply (max_le (hL0 _) ?_).trans (hmL u.2)
    linarith [(hy u).2,(hs u).2,hR u]
  have hR (L' : ℝ → ℝ) (hL : ∀ t, L' t ≤ L t) (t : ℝ) :
      updR y L' t ≤ R t := by
    unfold updR rsup
    letI : Nonempty (Iic t) := ⟨⟨t,mem_Iic.mpr le_rfl⟩⟩
    apply ciSup_le
    intro u
    apply (max_le (hR0 _) ?_).trans (hmR u.2)
    linarith [(hy u).1,(hs u).1,hL u]
  have hi (n : ℕ) : ∀ t, (iter y b n).1 t ≤ L t ∧ (iter y b n).2 t ≤ R t := by
    induction n with
    | zero => intro t; exact ⟨hL0 t,hR (fun _ => 0) hL0 t⟩
    | succ n ih =>
      have hh := hL _ (fun t => (ih t).2)
      exact fun t => ⟨hh t,hR _ hh t⟩
  intro t
  exact ⟨ciSup_le (fun n => (hi n t).1), ciSup_le (fun n => (hi n t).2)⟩
