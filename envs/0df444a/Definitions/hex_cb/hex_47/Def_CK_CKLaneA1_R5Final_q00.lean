-- Prove2me | Definitions.hex_cb.hex_47.Def_CK_CKLaneA1_R5Final_q00
-- name    : CK_CKLaneA1_R5Final_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-08T05:49:44.68486+00:00
-- url     : https://prove2.me/theorems/cb473d01-2e4c-4c01-ad6d-d0d1ae632c06
-- title:
--   Courtade–Kumar proof module `CKLaneA1.R5Final (piece 1 of 5)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneA1.R5Final (piece 1 of 5)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneA1.R5Final (piece 1 of 5)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneA1.R5Final (piece 1 of 5) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneA1/R5Final (piece 1 of 5).lean)

import Definitions.hex_c5.hex_3d.Def_CK_CKLaneA1_R5Assembly
import Definitions.hex_a4.hex_f7.Def_CK_CKLaneA1_R5Data_C000
import Definitions.hex_0b.hex_db.Def_CK_CKLaneA1_R5Data_C001
import Definitions.hex_44.hex_62.Def_CK_CKLaneA1_R5Data_C002
import Definitions.hex_c4.hex_e7.Def_CK_CKLaneA1_R5Data_C003
import Definitions.hex_27.hex_98.Def_CK_CKLaneA1_R5Data_C004
import Definitions.hex_45.hex_d7.Def_CK_CKLaneA1_R5Data_C005
import Definitions.hex_1a.hex_0f.Def_CK_CKLaneA1_R5Data_C006
import Definitions.hex_47.hex_66.Def_CK_CKLaneA1_R5Data_C007
import Definitions.hex_0a.hex_ff.Def_CK_CKLaneA1_R5Data_C008
import Definitions.hex_9d.hex_25.Def_CK_CKLaneA1_R5Data_C009__2
import Definitions.hex_ec.hex_9d.Def_CK_CKLaneA1_R5Data_C011__2
import Definitions.hex_3e.hex_f0.Def_CK_CKLaneA1_R5Data_C013
import Definitions.hex_94.hex_c4.Def_CK_CKLaneA1_R5Data_C014
import Definitions.hex_e2.hex_a0.Def_CK_CKLaneA1_R5Data_C015
import Definitions.hex_ff.hex_0b.Def_CK_CKLaneA1_R5Data_C016
import Definitions.hex_f6.hex_39.Def_CK_CKLaneA1_R5Data_C017



/-!
# CKLaneA1.R5Final — CE-stat row 5: `HighTCExclusion`

No retained stationary Case-E point has `t_C ≥ 1/100`: `highTC_of_cover` applied to the
kernel-checked cover `allStrips` (246 strips / 5514 cells, chunks `CKLaneA1.R5Data.C000–C017`).
-/

set_option autoImplicit false

namespace CKLaneA1.R5

open GeneralCK CKLaneP CKLaneN1.CEStat CKLaneA1.R5Data

/-- The full row-5 cover. -/
def allStrips : List Strip := strips000 ++ strips001 ++ strips002 ++ strips003 ++ strips004 ++ strips005 ++ strips006 ++ strips007 ++ strips008 ++ strips009 ++ strips010 ++ strips011 ++ strips012 ++ strips013 ++ strips014 ++ strips015 ++ strips016 ++ strips017

end CKLaneA1.R5


