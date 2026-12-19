-- Prove2me | Definitions.hex_34.hex_ce.Def_YuHalf_Bridge_EndpointH2
-- name    : YuHalf_Bridge_EndpointH2
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T05:58:15.077886+00:00
-- url     : https://prove2.me/theorems/34ce3fca-2bc4-5196-a5ec-05a257e1ffba

import Definitions.hex_11.hex_e0.Def_YuHalf_Bridge_EndpointLite
import Definitions.hex_9c.hex_12.Def_QStab_Stage2_Assembly
import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_a7.hex_9c.Def_YuHalf_SpecSanity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt

/-!
# `YuHalf.Bridge.Endpoint`: H2 (full-range `q = 1/2`) reducers only

Reduced port of upstream `YuHalf/Bridge/Endpoint.lean`: the four H2 reducers
`fullBounded_of_pos`, `fullBoolean_of_pos`, `fullBoundedEq_of_pos` and `fullBooleanEq_of_pos`.
The other nineteen declarations of that file are already published as
`Definitions.Def_YuHalf_Bridge_EndpointLite`, so re-declaring them would collide.
The bodies below are byte-identical to the upstream ones.

-/

set_option autoImplicit false

namespace YuHalf.Bridge

open YuHalf.Spec

/-- Reduction to **H2c (`YuHalfFullBounded`)** across all `|ρ| ≤ 1` by combining `[0, R_old]` (`QStab`)
and `[9/10, 1]` (`H1c`). -/
theorem fullBounded_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfFullBounded := by
  have hHigh := highRhoBounded_of_pos hGM
  intro N f ρ hbal hbd h1
  rcases le_or_gt (9 / 10) |ρ| with h90 | hlt90
  · exact hHigh N f ρ hbal hbd h90 h1
  · exact QStab.halfOrderOld_both.1 N f ρ hbal hbd (hlt90.le.trans nine_tenths_lt_R_old.le)
/-- Reduction to **H2a (`YuHalfFullBoolean`)** across all `|ρ| ≤ 1`. -/
theorem fullBoolean_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfFullBoolean := by
  have hFullBd := fullBounded_of_pos hGM
  intro N f ρ hbal hB h1
  exact hFullBd N f ρ hbal (isBounded_of_isBoolean hB) h1
/-- Reduction to **H2d (`YuHalfFullBoundedEq`)** across all `0 < |ρ| < 1` by combining `(0, R_old]` (`QStab`)
and `[9/10, 1)` (`H1d`). -/
theorem fullBoundedEq_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfFullBoundedEq := by
  have hHighEq := highRhoBoundedEq_of_pos hGM
  intro N f ρ hbal hbd h0 hlt1
  rcases le_or_gt (9 / 10) |ρ| with h90 | hlt90
  · exact hHighEq N f ρ hbal hbd h90 hlt1
  · exact QStab.halfOrderOld_both.2 N f ρ hbal hbd h0 (hlt90.le.trans nine_tenths_lt_R_old.le)
/-- Reduction to **H2b (`YuHalfFullBooleanEq`)** across all `0 < |ρ| < 1`. -/
theorem fullBooleanEq_of_pos (hGM : HighRhoBooleanPosContract) : YuHalfFullBooleanEq := by
  have hFullBdEq := fullBoundedEq_of_pos hGM
  intro N f ρ hbal hB h0 hlt1
  exact hFullBdEq N f ρ hbal (isBounded_of_isBoolean hB) h0 hlt1

end YuHalf.Bridge


