-- Prove2me | solution 2 for GlobalTheory.LvT.WtSign.wtSigns_of_sizesAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:31.470807+00:00
-- url     : https://prove2.me/submissions/c0170fd6-ec82-4617-99e8-4ac592cc6433

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Theorems.hex_1a.hex_ec.Thm_GlobalTheory_LvT_WtSign_wtSigns_of_sizeBm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.WtSign
variable {D : D7} {u : D.what₂.Word}
namespace GlobalTheory.LvT.WtSign
theorem _root_.solution (L : SizeData₂ D) (h : Formalism.MainNotions.SizesAt L) (X : Ch D u) : TwColumn.WtSigns X :=
  wtSigns_of_sizeBm L h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 X
end GlobalTheory.LvT.WtSign
