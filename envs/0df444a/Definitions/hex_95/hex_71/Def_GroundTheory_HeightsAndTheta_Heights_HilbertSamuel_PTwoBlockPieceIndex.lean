-- Prove2me | Definitions.hex_95.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockPieceIndex
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockPieceIndex
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:50:07.012342+00:00
-- url     : https://prove2.me/theorems/9571711d-0c04-48a5-a9db-a51b91167b0e
-- title:
--   PTwo Block Piece Index
-- statement:
--   Definitions and structural lemmas for PTwo Block Piece Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockPieceIndex.lean

import Mathlib
import Definitions.hex_1c.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockPieceIndex
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_06.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionModuleEqSpanPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace TwoBlockPieceIndex
section General
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
def evPiece (y : (Σ k, ι k) → Ω) (m : K → ℕ) : Submodule ℤ Ω :=
  (mHom ι m).map (aeval y).toLinearMap
end General
section TwoBlock
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
end TwoBlock
end TwoBlockPieceIndex
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


