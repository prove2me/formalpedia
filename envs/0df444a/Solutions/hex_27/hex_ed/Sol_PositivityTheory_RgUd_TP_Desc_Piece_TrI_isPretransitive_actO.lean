-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.isPretransitive_actO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:23:47.017072+00:00
-- url     : https://prove2.me/submissions/a3363fca-0449-4206-ac4d-d096855bb1fb

import Definitions.hex_37.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_DoubleTransferAlt
import Definitions.hex_31.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsClosedRank
import Definitions.hex_24.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_Pieces
import Definitions.hex_f4.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsPretransitiveActO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution {r : ℕ} (b : Fin r → Matrix (Fin N) (Fin N) k) :
    @MulAction.IsPretransitive (GL (Fin N) k) (Orb b) (actO b).toSMul := by
  letI := actO b
  refine ⟨fun x y => ?_⟩
  obtain ⟨g, hg⟩ := x.2
  obtain ⟨h, hh⟩ := y.2
  refine ⟨h * g⁻¹, Subtype.ext (funext fun i => ?_)⟩
  show cj (h * g⁻¹) (x.1 i) = y.1 i
  rw [hg i, hh i, ← cj_mul, mul_assoc, inv_mul_cancel, mul_one]
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
