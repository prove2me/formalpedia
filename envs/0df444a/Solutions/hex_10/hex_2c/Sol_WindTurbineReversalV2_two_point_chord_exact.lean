-- Prove2me | solution 1 for WindTurbineReversalV2.two_point_chord_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:27:10.829136+00:00
-- url     : https://prove2.me/submissions/7da5b3ed-6a4e-46f4-9fbe-866b55119280

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (D : Int → Int) (l m h : Int) (hlm : l ≤ m) (hmh : m ≤ h) :
    let w : Nat → Int := fun i => if i = 0 then h - m else m - l
    let v : Nat → Int := fun i => if i = 0 then l else h
    0 ≤ w 0 ∧ 0 ≤ w 1 ∧
    totW w 2 = h - l ∧
    wSum w v 2 = (h - l) * m ∧
    wSum w (fun i => D (v i)) 2 = (h - m) * D l + (m - l) * D h := by
  intro w v
  simp only [w, v, wSum, totW]
  refine ⟨by omega, by omega, by simp; omega, by simp <;> grind, by simp <;> grind⟩
