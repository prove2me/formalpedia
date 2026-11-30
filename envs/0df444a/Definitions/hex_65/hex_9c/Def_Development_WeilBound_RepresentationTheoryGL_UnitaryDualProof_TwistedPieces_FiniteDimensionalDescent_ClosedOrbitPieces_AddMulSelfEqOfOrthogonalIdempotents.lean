-- Prove2me | Definitions.hex_65.hex_9c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_AddMulSelfEqOfOrthogonalIdempotents
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_AddMulSelfEqOfOrthogonalIdempotents
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:10:54.988943+00:00
-- url     : https://prove2.me/theorems/659c3f20-e2e4-5fa3-b867-5e708ef53a73
-- title:
--   Add Mul Self Eq Of Orthogonal Idempotents
-- statement:
--   Definitions and structural lemmas for Add Mul Self Eq Of Orthogonal Idempotents, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/AddMulSelfEqOfOrthogonalIdempotents.lean

import Definitions.hex_46.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_PieceTop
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
namespace PositivityTheory.RgUd.TP.Desc.Piece.PDich
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
open PositivityTheory.RgUd.TP.Desc.Piece
def Cx (Z : Subalgebra k (Matrix (Fin N) (Fin N) k)) (x : Matrix (Fin N) (Fin N) k) : Subalgebra k (Matrix (Fin N) (Fin N) k) :=
  Algebra.adjoin k (insert x (Z : Set (Matrix (Fin N) (Fin N) k)))
section
variable {Z : Subalgebra k (Matrix (Fin N) (Fin N) k)} {x : Matrix (Fin N) (Fin N) k}
end
end PositivityTheory.RgUd.TP.Desc.Piece.PDich


