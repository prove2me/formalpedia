-- Prove2me | Definitions.hex_1b.hex_b3.Def_YuHalf_Bridge_FullReducers
-- name    : YuHalf_Bridge_FullReducers
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T22:23:32.319971+00:00
-- url     : https://prove2.me/theorems/1bb3d748-507f-5327-95f2-8a1bfc1f6550
-- title:
--   The four full-range reducers (H2a-d) built on the R_old bound
-- statement:
--   Upstream browse/YuHalf/Bridge/Endpoint.lean, bodies unchanged: the reductions from the high-correlation Boolean contract plus QStab.halfOrderOld_both to the four full-range YuHalf headlines.

import Definitions.hex_11.hex_e0.Def_YuHalf_Bridge_EndpointLite
import Definitions.hex_3e.hex_17.Def_YuHalf_Cert_Stage2Assembly

/-!
# Card C - `YuHalf_Bridge_FullReducers`

The four full-range reducers and the four H2 headlines.  Their bodies are
copied verbatim from upstream `browse/YuHalf/Bridge/Endpoint.lean`
(Apache-2.0, Google Research), so the Lean is known-good; what is missing is
**one import**.

## The single missing piece

```lean
QStab.halfOrderOld_both.1   -- 0 ≤ deficit ρ f for |ρ| ≤ R_old
QStab.halfOrderOld_both.2   -- deficit ρ f = 0 ↔ IsDictator f for 0 < |ρ| ≤ R_old
```

Upstream declares `halfOrderOld_both` in `browse/QStab/Stage2/Assembly.lean`
(3 097 B), whose transitive closure is **254 modules / 5.51 MB**; the two files
it actually needs are `QStab.Stage2.Cont.Theorem` (253 modules) and
`QStab.Stage2.Theorem91` (217 modules).  By the 300 s law none of these can be
published as an upstream-named module: their dependency cost is far past the
compile cap.  A declaration scan over all 2 427 published modules finds no
carrier of `halfOrderOld_both` under any name.

## What that means for the campaign

The `R_old` regime is *open mathematics on the platform*:

* `SymQStab.Half.regime3`        (Open) - `13/25 ≤ |ρ| ≤ R_old ⇒ 0 ≤ deficit ρ f`
* `SymQStab.Half.lowMidBounded`  (Open) - `HalfOrderOld`
* `SymQStab.Half.lowMidBoundedEq`(Open) - `HalfOrderOldEquality`

The band still missing is `[27/50, R_old] = [0.54, 0.9706]`: `regime1`
(`|ρ| ≤ 1/4`) and `regime2` (`1/4 ≤ |ρ| ≤ 27/50`) are Proved, and
`SymQStab.Bridge.le_r_old_27_50` is Proved, so the continuation region is
exactly the gap.

## How to submit this card

Publish the `R_old` bound first, under whichever name the campaign settles
on, then replace the import below with that module and submit this card
unchanged.  If the bound is published as a *theorem* rather than a definition,
the import becomes `import Theorems.Thm_<name>` instead.
-/

set_option autoImplicit false
noncomputable section

namespace YuHalf.Bridge

open YuHalf.Spec

/-- Reduction to **H2c (`YuHalfFullBounded`)** across all `|ρ| ≤ 1` by combining
`[0, R_old]` (QStab) and `[9/10, 1]` (H1c). -/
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

/-- Reduction to **H2d (`YuHalfFullBoundedEq`)** across all `0 < |ρ| < 1` by combining
`(0, R_old]` (QStab) and `[9/10, 1)` (H1d). -/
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


