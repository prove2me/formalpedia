-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.Final.sliceVan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:00:44.871384+00:00
-- url     : https://prove2.me/submissions/291201fc-0825-4618-b390-4f01f097fab3

import Definitions.hex_e7.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_CharpolyNilpotence_IsNilpotentAevalCharpoly
import Definitions.hex_6f.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_NilpotentPowers_IsNilpotentPowSub
import Definitions.hex_e8.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_SliceVanOfFrob
import Definitions.hex_49.hex_88.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Unimodularity_Imports
import Definitions.hex_62.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_FrobProof
import Definitions.hex_f1.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_DescFinal
import Theorems.hex_ce.hex_36.Thm_P2M_PositivityTheory_RgUd_T_Desc_SLF_sliceVan_of_frob__4860c53a3dc6
import Theorems.hex_e0.hex_37.Thm_PositivityTheory_PfBern_Frob_frobeniusReciprocity
import Theorems.hex_1a.hex_cc.Thm_PositivityTheory_RgUd_T_Desc_SLF_Un2_unimod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.Final
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Desc.Final
theorem _root_.solution [CharZero k] : SliceVan (k := k) :=
  SLF.sliceVan_of_frob' PositivityTheory.PfBern.Frob.frobeniusReciprocity SLF.Un2.unimod
end PositivityTheory.RgUd.T.Desc.Final
