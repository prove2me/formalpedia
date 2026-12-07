-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.strict_spliced_readout_is_original_reverse_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:35:24.766341+00:00
-- url     : https://prove2.me/submissions/f517da8f-b1f0-4faa-be35-b3fbf6bcdabc

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (V : Time → Mass) (L L₀ : Mass) (Z : Bool)
    (X : Time → ℝ) (ζ : Mass)
    (hCl : L₀ = if Z then L else ⊤)
    (hPre : ∀ t : Time, (t : Mass) < L → V t ≠ 0 ∧ V t ≠ ⊤)
    (hPost : ∀ t : Time, L ≤ (t : Mass) → V t = if Z then 0 else ⊤) :
    let W (t : Time) :=
      if L₀ < (t : Mass) then
        let d := t - L₀.toNNReal
        encodeKilled (Killing.atLifetime (fun s (_ : Unit) => X s) (fun _ => ζ) d ())
      else
        if V t = ⊤ then ((0,1) : ℝ × ℝ) else ((V t).toReal,0)
    ∀ t : Time,
      (if (t : Mass) < L then W t else (0,1)) =
        encodeKilled (if V t = 0 ∨ V t = ⊤ then none else some (V t).toReal) := by
  dsimp only
  intro t
  by_cases h : (t : Mass) < L
  · have hL : (t : Mass) ≤ L₀ := by
      rw [hCl]
      cases hZ : Z <;> simp [hZ,h.le]
    have hV := hPre t h
    simp [h,not_lt_of_ge hL,hV.1,hV.2,encodeKilled]
  · have hV := hPost t (le_of_not_gt h)
    cases hZ : Z <;> simp [h,hV,hZ,encodeKilled]
