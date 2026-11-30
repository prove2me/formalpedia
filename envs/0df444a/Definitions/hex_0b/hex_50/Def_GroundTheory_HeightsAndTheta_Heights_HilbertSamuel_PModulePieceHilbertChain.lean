-- Prove2me | Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:33:44.079052+00:00
-- url     : https://prove2.me/theorems/0b502781-4cf9-5ed6-aed1-9a7d1edfd9e3
-- title:
--   PModule Piece Hilbert Chain
-- statement:
--   Definitions and structural lemmas for PModule Piece Hilbert Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean

import Mathlib
import Definitions.hex_08.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModule
import Definitions.hex_fd.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsMPrimeFiltration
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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
section Filtration
attribute [local instance 2000] lexDecEq
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end Filtration
section Pieces
attribute [local instance 2000] lexDecEq
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end Pieces
section Lengths
variable {R : Type*} [CommRing R]
end Lengths
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


