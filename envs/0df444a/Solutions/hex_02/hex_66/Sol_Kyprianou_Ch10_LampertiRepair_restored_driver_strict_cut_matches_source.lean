-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.restored_driver_strict_cut_matches_source
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T12:19:03.990331+00:00
-- url     : https://prove2.me/submissions/b292f3ec-3601-4ea2-88d8-57c3cde20ba3

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_e3.hex_2c.Thm_Kyprianou_Ch10_LampertiRepair_strict_bad_mark_equals_genuine_lifetime

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (X : Time → ℝ) (ζ : Mass) (V : Time → ℝ × ℝ)
    (Y : Time → Option ℝ) (l : Mass)
    (hX : ∀ t, ContinuousWithinAt X (Ici t) t)
    (hRay : ∀ t : Time, V t = if (t : Mass) < ζ then (X t,0) else (0,1))
    (hCut : l = sInf {t : Mass | t ≠ ⊤ ∧ ((V t.toNNReal).2 ≠ 0 ∨ (V t.toNNReal).1 < 0)})
    (hSource : ∀ t : Time, encodeKilled (Y t) = if (t : Mass) < l then V t else (0,1)) :
    ∀ t : Time,
      Killing.atLifetime (fun s (_ : Unit) => X s)
        (Killing.firstLifetime (Levy.firstStrictNegative (fun s (_ : Unit) => X s)) (fun _ => ζ)) t () = Y t := by
  let R (t : Time) (_ : Unit) := X t
  let k (_ : Unit) := ζ
  let l' := Killing.firstLifetime (Levy.firstStrictNegative R) k ()
  have hVR : ∀ t : Time, V t = encodeKilled (Killing.atLifetime R k t ()) := by
    intro t
    rw [hRay]
    by_cases h : (t : Mass) < ζ <;> simp [h,R,k,Killing.atLifetime,encodeKilled]
  have hc : l = l' := by
    rw [hCut]
    simp_rw [hVR]
    exact (Kyprianou.Ch10.LampertiRepair.strict_bad_mark_equals_genuine_lifetime R k () hX).1
  intro t
  have E : encodeKilled (Killing.atLifetime R (Killing.firstLifetime (Levy.firstStrictNegative R) k) t ()) =
      encodeKilled (Y t) := by
    rw [hSource t,hc,hVR t]
    by_cases h : (t : Mass) < l'
    · have hζ : (t : Mass) < ζ := h.trans_le (min_le_right _ _)
      simp [Killing.atLifetime,h,hζ,k,l']
    · simp [Killing.atLifetime,h,l',encodeKilled]
  have hEnc : Function.Injective encodeKilled := by
    intro a b h
    cases a <;> cases b <;> simp_all [encodeKilled]
  exact hEnc E
