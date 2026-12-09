-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice.rowCount_of_clsTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:01:30.825572+00:00
-- url     : https://prove2.me/submissions/8f7b82db-0894-4592-976a-61d949536555

import Definitions.hex_09.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_ConcTop
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassItems
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountRec
import Definitions.hex_73.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PacketStatementOfGenusClasses
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_20.hex_84.Thm_Formalism_MainNotions_Gaps_CC_class_number_of_class_data


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.ConcTop
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
theorem _root_.solution {𝒞 : FamClass} (h : RowClsTie 𝒞) : RowCount 𝒞 :=
  h.imp fun Fm _ _ h _ _ x hx i => (h x hx i).elim fun X => Formalism.MainNotions.Gaps.CC.class_number_of_class_data X (Fm.ex x hx i).lev
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClosedKudlaFamilyStandardLattice
