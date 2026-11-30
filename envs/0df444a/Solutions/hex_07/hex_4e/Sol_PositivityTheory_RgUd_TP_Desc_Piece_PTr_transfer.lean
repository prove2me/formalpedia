-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.PTr.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:27:57.123895+00:00
-- url     : https://prove2.me/submissions/41624f1b-b46e-4246-b2ae-4f022de2da76

import Definitions.hex_24.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_DoubleTransfer
import Definitions.hex_f2.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OrbClosed
import Definitions.hex_54.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_TransferOf
import Definitions.hex_ce.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_Transfer
import Theorems.hex_8b.hex_54.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrDbl_doubleTransfer
import Theorems.hex_63.hex_49.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_transfer_of
import Theorems.hex_cf.hex_ee.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrOrb_orbClosed
import Theorems.hex_44.hex_db.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrOrb_orbHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.PTr
open PositivityTheory.RgUd.TP.Desc.Piece
namespace PositivityTheory.RgUd.TP.Desc.Piece.PTr
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Transfer k :=
  TrI.transfer_of k TrDbl.doubleTransfer (TrOrb.orbHom k) (TrOrb.orbClosed k)
end PositivityTheory.RgUd.TP.Desc.Piece.PTr
