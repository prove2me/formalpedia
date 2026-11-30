-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Loc.Psplit.split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:48:36.898716+00:00
-- url     : https://prove2.me/submissions/c8bea37b-3cf1-4f2e-bb3c-fc5193424c00

import Definitions.hex_a6.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
import Definitions.hex_15.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ContinuousCp
import Definitions.hex_18.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_Psplit
import Theorems.hex_c5.hex_4a.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_split_pf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Psplit
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Loc.Psplit
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    PositivityTheory.RgUd.TP.Loc.Split k := split_pf
end PositivityTheory.RgUd.TP.Loc.Psplit
