-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.infimumReflectionBeforeRawLowerAndAtContactV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:30:06.495834+00:00
-- url     : https://prove2.me/submissions/eb933003-5baa-455c-b397-8842c1460185

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_4a.hex_da.Thm_Kyprianou_Ch08_StageB_strictUpperClockWeakContactOfRightContinuityV1
import Mathlib.Tactic.Linarith

open Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (x : ℝ) (hx : 0 ≤ x) (h0 : f 0 = 0)
    (hRc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hB : ∀ t : ℝ≥0, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}) :
    let X : ℝ≥0 → Unit → ℝ := fun s _ => f s
    let v := tauMinus (fun s (_ : Unit) => x+f s) 0 ()
    (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < v → reflectAtInf X x t () = x+f t) ∧
    (∀ r : ℝ≥0, v = (r : WithTop ℝ≥0) → reflectAtInf X x r () = 0) := by
  let X : ℝ≥0 → Unit → ℝ := fun s _ => f s
  let N : ℝ≥0 → ℝ := fun t => -(x+f t)
  let v := tauMinus (fun s (_ : Unit) => x+f s) 0 ()
  have hV := strictUpperClockWeakContactOfRightContinuityV1 N
    (fun t => (continuousWithinAt_const.add (hRc t)).neg) 0
  have hvEq : tauPlus (fun s (_ : Unit) => N s) 0 () = v := by
    change tauPlus (fun s (_ : Unit) => N s) 0 () = tauMinus (fun s (_ : Unit) => x+f s) 0 ()
    unfold tauPlus tauMinus
    congr 1
    ext z
    simp only [mem_ofPred_eq, N, neg_pos]
  dsimp only at hV
  rw [hvEq] at hV
  have hPre (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < v) : -x ≤ f t := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h | h
    · rw [← h, h0]
      exact neg_nonpos.mpr hx
    · have hh := hV.2.1 t h ht
      dsimp [N] at hh
      linarith only [hh]
  change (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < v → reflectAtInf X x t () = x+f t) ∧ _
  constructor
  · intro t ht
    have hi : -x ≤ runningInf X t () := by
      change -x ≤ sInf {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}
      refine le_csInf ⟨f 0, 0, zero_le, rfl⟩ ?_
      rintro z ⟨s, hs, rfl⟩
      exact hPre s ((WithTop.coe_le_coe.mpr hs).trans_lt ht)
    change f t - min (runningInf X t ()) (-x) = x + f t
    rw [min_eq_right hi]
    linarith
  · intro r hr
    change v = (r : WithTop ℝ≥0) at hr
    have hh := hV.2.2 r hr
    have hval : f r ≤ -x := by dsimp [N] at hh; linarith only [hh]
    let A : Set ℝ := {z | ∃ s : ℝ≥0, s ≤ r ∧ z = f s}
    have hIn : f r ∈ A := ⟨r, le_rfl, rfl⟩
    have hi : sInf A = f r := by
      refine le_antisymm (csInf_le (hB r) hIn) (le_csInf ⟨f r, hIn⟩ ?_)
      rintro z ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs with rfl | hs
      · rfl
      · exact hval.trans (hPre s (hr.symm ▸ WithTop.coe_lt_coe.mpr hs))
    change f r - min (sInf A) (-x) = 0
    rw [hi, min_eq_left hval, sub_self]
