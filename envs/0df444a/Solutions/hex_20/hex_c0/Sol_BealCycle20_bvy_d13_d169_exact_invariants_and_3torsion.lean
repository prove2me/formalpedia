-- Prove2me | solution 1 for BealCycle20.bvy_d13_d169_exact_invariants_and_3torsion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:09:17.945997+00:00
-- url     : https://prove2.me/submissions/7900556a-e14f-4245-8b64-e2d0e35fcf02

import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20

theorem solution (u v z : Int) :
    (u + v = 13 * z ^ 3 →
      let a1 := 39 * z
      let a3 := 169 * u
      let b2 := a1 ^ 2
      let b4 := a1 * a3
      let b6 := a3 ^ 2
      let b8 := a1 ^ 2 * 0 + 0 - 0
      let c4 := b2 ^ 2 - 24 * b4
      let c6 := -(b2 ^ 3) + 36 * b2 * b4 - 216 * b6
      let delta := -(b2 ^ 2 * b8) - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
      c4 = 9 * 13 ^ 3 * z * (u + 9 * v) ∧
      delta = 27 * 13 ^ 8 * u ^ 3 * v ∧
      c4 ^ 3 - c6 ^ 2 = 1728 * delta ∧
      (0 : Int) ^ 2 + a1 * 0 * 0 + a3 * 0 = 0 ^ 3 ∧
      (-a3) ^ 2 + a1 * 0 * (-a3) + a3 * (-a3) = 0 ^ 3 ∧
      (3 * (0 : Int) ^ 2 - a1 * 0 = 0 ∧ 2 * (0 : Int) + a1 * 0 + a3 = a3) ∧
      ((0 : Int) ^ 2 + a1 * 0 - 0 - 0 = 0 ∧ -((0 : Int) * 0 + 0) - a1 * 0 - a3 = -a3) ∧
      (u ≠ 0 → a3 ≠ 0)) ∧
    (u + v = 169 * z ^ 3 →
      let a1 := 39 * z
      let a3 := 13 * u
      let b2 := a1 ^ 2
      let b4 := a1 * a3
      let b6 := a3 ^ 2
      let b8 := a1 ^ 2 * 0 + 0 - 0
      let c4 := b2 ^ 2 - 24 * b4
      let c6 := -(b2 ^ 3) + 36 * b2 * b4 - 216 * b6
      let delta := -(b2 ^ 2 * b8) - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
      c4 = 9 * 13 ^ 2 * z * (u + 9 * v) ∧
      delta = 27 * 13 ^ 4 * u ^ 3 * v ∧
      c4 ^ 3 - c6 ^ 2 = 1728 * delta ∧
      (0 : Int) ^ 2 + a1 * 0 * 0 + a3 * 0 = 0 ^ 3 ∧
      (-a3) ^ 2 + a1 * 0 * (-a3) + a3 * (-a3) = 0 ^ 3 ∧
      (3 * (0 : Int) ^ 2 - a1 * 0 = 0 ∧ 2 * (0 : Int) + a1 * 0 + a3 = a3) ∧
      ((0 : Int) ^ 2 + a1 * 0 - 0 - 0 = 0 ∧ -((0 : Int) * 0 + 0) - a1 * 0 - a3 = -a3) ∧
      (u ≠ 0 → a3 ≠ 0)) := by
  constructor
  · intro h
    refine ⟨by grind, by grind, by grind, by grind, by grind, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, by omega⟩
  · intro h
    refine ⟨by grind, by grind, by grind, by grind, by grind, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, by omega⟩
