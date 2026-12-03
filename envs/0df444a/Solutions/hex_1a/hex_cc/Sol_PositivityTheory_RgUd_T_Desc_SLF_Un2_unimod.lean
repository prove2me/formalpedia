-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLF.Un2.unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T03:55:09.422891+00:00
-- url     : https://prove2.me/submissions/729e601e-2ef3-4812-a791-cc5169f8bd6a

import Definitions.hex_bf.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Unimodularity_UnimodOfIndexSym
import Definitions.hex_6d.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_RelIndexLatConj
import Definitions.hex_49.hex_88.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Unimodularity_Imports
import Theorems.hex_28.hex_81.Thm_PositivityTheory_RgUd_T_Desc_SLF_Un2_unimod_of_indexSym
import Theorems.hex_90.hex_a2.Thm_PositivityTheory_RgUd_T_Desc_SLT_indexSym


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLF.Un2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Desc.SLF.Un2
theorem _root_.solution [CharZero k] : PositivityTheory.RgUd.T.Desc.SLF.Unimod (k := k) :=
  unimod_of_indexSym PositivityTheory.RgUd.T.Desc.SLT.indexSym
end PositivityTheory.RgUd.T.Desc.SLF.Un2
