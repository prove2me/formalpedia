-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses.splitsCompletely_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:53:22.060779+00:00
-- url     : https://prove2.me/submissions/748fd83f-9da1-4fc0-b3f8-0e2e6097056a

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_81.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SplitColumnClasses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG
namespace GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses
theorem _root_.solution (D : D7) (i : Fin 2) : SplitsCompletely D.host.E (D.host.g i) :=
  ⟨D.host.g_prime i, D.nd.g_split i⟩
end GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses
