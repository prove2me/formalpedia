-- Prove2me | solution 2 for WindTurbineReversalV2.two_point_chord_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:22:30.098494+00:00
-- url     : https://prove2.me/submissions/0eb9ba14-a1ee-40fb-858c-777ec01f02c1

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (D : Int → Int) (l m h : Int) (hlm : l ≤ m) (hmh : m ≤ h) :
    let w : Nat → Int := fun i => if i = 0 then h - m else m - l
    let v : Nat → Int := fun i => if i = 0 then l else h
    0 ≤ w 0 ∧ 0 ≤ w 1 ∧
    totW w 2 = h - l ∧
    wSum w v 2 = (h - l) * m ∧
    wSum w (fun i => D (v i)) 2 = (h - m) * D l + (m - l) * D h := by
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
  · simp only [totW]; grind
  · simp only [wSum]; grind
  · simp only [wSum]; grind
