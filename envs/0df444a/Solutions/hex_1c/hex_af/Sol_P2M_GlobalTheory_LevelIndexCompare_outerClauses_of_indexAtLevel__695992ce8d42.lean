-- Prove2me | solution 1 for P2M_GlobalTheory_LevelIndexCompare_outerClauses_of_indexAtLevel__695992ce8d42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:39:17.835389+00:00
-- url     : https://prove2.me/submissions/a28e90e5-4c71-4779-b9fa-102e00b7edae

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_ba.hex_69.Thm_GlobalTheory_LevelIndexCompare_outerClauses_iff
import Theorems.hex_ea.hex_4a.Thm_GlobalTheory_LevelIndexCompare_indexAtLevelQuoted_iff
import Theorems.hex_69.hex_d0.Thm_GlobalTheory_LevelIndexCompare_IndexWith_mono
import Theorems.hex_67.hex_e9.Thm_GlobalTheory_LevelIndexCompare_boundQuoted_le_boundMax
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelIndexCompare
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.LevelIndexCompare
theorem _root_.solution (h : IndexAtLevelKnown D u) : OuterClauses D u :=
  (outerClauses_iff D u).2 (((indexAtLevelQuoted_iff D u).1 h).mono (boundQuoted_le_boundMax D u))
end GlobalTheory.LevelIndexCompare
