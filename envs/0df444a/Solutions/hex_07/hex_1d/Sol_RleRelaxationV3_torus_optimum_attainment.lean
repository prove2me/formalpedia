-- Prove2me | solution 1 for RleRelaxationV3.torus_optimum_attainment
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:58:48.156385+00:00
-- url     : https://prove2.me/submissions/fd9e66a9-30cc-437d-bbd2-531e98a50e1a

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution :
    let u0 : Q := ⟨7, 10, by decide⟩
    let v0 : Q := ⟨-2, 5, by decide⟩
    qEq (rleA u0 v0) ⟨3, 25, by decide⟩ ∧
    qEq (rleB u0 v0) ⟨4, 25, by decide⟩ ∧
    qEq (rleC1 u0 v0) ⟨9, 50, by decide⟩ ∧
    qEq (rleC0 u0 v0) ⟨9, 50, by decide⟩ ∧
    qEq (s0Poly u0) ⟨-1, 25, by decide⟩ ∧
    qEq (s2dPoly v0) ⟨-1, 25, by decide⟩ ∧
    qEq (k2dPoly u0 v0) ⟨-2, 25, by decide⟩ ∧
    qEq (h2dBound u0 v0) ⟨2, 25, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
