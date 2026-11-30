-- Prove2me | Definitions.hex_1c.hex_74.Def_CK_CKLaneA4_D2Slot_q01
-- name    : CK_CKLaneA4_D2Slot_q01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T04:30:40.898028+00:00
-- url     : https://prove2.me/theorems/1c742f60-1973-42c6-9552-ac06b2d09b5c
-- title:
--   Courtade–Kumar proof module `CKLaneA4.D2Slot (piece 2 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneA4.D2Slot (piece 2 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneA4.D2Slot (piece 2 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneA4.D2Slot (piece 2 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneA4/D2Slot (piece 2 of 4).lean)

import Definitions.hex_01.hex_7c.Def_CK_CKLaneA4_D2Slot_q00

namespace CKLaneA4.D2
open GeneralCK GeneralCK.Correction GeneralCK.Correction.Complement CKLaneA.Cell CKLaneA.Prog
/-- `ChartOwners.diagonal2` field type -/
theorem diagonal2_signs : SignsOnBox (1 / 10) (1 / 5) 0 (1 / 10) := by
  intro u rho _ _ hr _ hub hrb
  exact ratioSigns_of_positive (diagonal2_actual hub ⟨hr, hrb.2⟩)

/-- exact-type check: `diagonal2_signs` fills the `diagonal2` field of `ChartOwners` -/
example (C : ChartOwners) : ChartOwners := { C with diagonal2 := diagonal2_signs }

end CKLaneA4.D2


