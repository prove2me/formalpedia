-- Prove2me | solution 2 for PositivityTheory.RgUd.TP.Desc.Final.desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:26:47.600487+00:00
-- url     : https://prove2.me/submissions/3c6b0ae3-7bdc-4e11-a20f-30d5c9b9923a

import Definitions.hex_3d.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_DescOf
import Definitions.hex_95.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_RestrL
import Definitions.hex_7c.hex_da.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_PieceGood
import Definitions.hex_78.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_Imports
import Theorems.hex_43.hex_29.Thm_PositivityTheory_RgUd_TP_Desc_Asm_desc_of
import Theorems.hex_89.hex_bd.Thm_PositivityTheory_RgUd_TP_Desc_Piece_Final_pieceGood
import Theorems.hex_e8.hex_e3.Thm_PositivityTheory_RgUd_TP_Desc_Restr_Final_restr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Final
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Desc.Final
theorem _root_.solution (p : ℕ) [Fact p.Prime] [CharP k p] (hU : PositivityTheory.RgUd.T.Desc.SLF.Unimod (k := k)) : Desc k :=
  Asm.desc_of k (Restr.Final.restr k) (Piece.Final.pieceGood k) p hU
end PositivityTheory.RgUd.TP.Desc.Final
