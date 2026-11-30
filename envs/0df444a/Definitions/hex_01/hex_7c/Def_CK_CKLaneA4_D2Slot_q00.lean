-- Prove2me | Definitions.hex_01.hex_7c.Def_CK_CKLaneA4_D2Slot_q00
-- name    : CK_CKLaneA4_D2Slot_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T04:27:46.582714+00:00
-- url     : https://prove2.me/theorems/017c72aa-a23c-4eb6-8373-d94fdd5ce6c6
-- title:
--   Courtade–Kumar proof module `CKLaneA4.D2Slot (piece 1 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneA4.D2Slot (piece 1 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneA4.D2Slot (piece 1 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneA4.D2Slot (piece 1 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneA4/D2Slot (piece 1 of 4).lean)

import Definitions.hex_47.hex_19.Def_CK_CKLaneA4_D2Cover
import Definitions.hex_3b.hex_f9.Def_CK_GeneralCK_CorrectionComplementCharts
import Definitions.hex_17.hex_44.Def_CK_GeneralCK_CorrectionComplementLedger
import Definitions.hex_ec.hex_d2.Def_CK_GeneralCK_CorrectionCertifiedBandClosure


/-!
# Lane A4: closed owner of the `ChartOwners.diagonal2` slot

`diagonal2 : SignsOnBox (1/10) (1/5) 0 (1/10)`, i.e. `u ∈ [1/10, 1/5]`, `rho ∈ (0, 1/10]`.

The 256 cells of Lane A's certificate (`A/gen/trees/diagonal2.json`) are each checked by one kernel
evaluation of Lane A's `CKLaneA.Cell.cellOK` and assembled in `CKLaneA4.D2Cover.slot_covered`.
`rho = 0` is included in the cells (the program outputs `D` and `m11` stay positive there), while
`kdet = (w-u)^2 D` degenerates at `rho = 0`; the strict `0 < rho` needed by `actual_of_prog` comes
from the `SignsOnBox` binders.
-/

namespace CKLaneA4.D2
open GeneralCK GeneralCK.Correction GeneralCK.Correction.Complement CKLaneA.Cell CKLaneA.Prog

/-- strict actual minors on `[1/10, 1/5] × (0, 1/10]` -/
theorem diagonal2_actual : ∀ ⦃u rho : ℝ⦄, u ∈ Set.Icc (1 / 10 : ℝ) (1 / 5) →
    rho ∈ Set.Ioc (0 : ℝ) (1 / 10) → ActualRatioMinorsPositive u rho := by
  intro u rho hu hr
  obtain ⟨hD, hM⟩ := slot_covered.apply (a := u) (z := rho)
    (by push_cast; linarith [hu.1]) (by push_cast; linarith [hu.2])
    (by push_cast; linarith [hr.1]) (by push_cast; linarith [hr.2])
  exact actual_of_prog (by linarith [hu.1]) (by linarith [hu.2]) hr.1 (by linarith [hr.2]) hD hM

end CKLaneA4.D2


