-- Prove2me | Definitions.hex_c2.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreCoordNeZeroIff
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreCoordNeZeroIff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:52.666765+00:00
-- url     : https://prove2.me/theorems/c2338b6b-5ff3-51ee-a429-ac66e51c9255
-- title:
--   Segre Coord Ne Zero Iff
-- statement:
--   Definitions and structural lemmas for Segre Coord Ne Zero Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreCoordNeZeroIff.lean

import Mathlib
import Definitions.hex_00.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailMore
import Definitions.hex_86.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DominationDegreeFormOfReading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
section Segre
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
def segreCoord (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) : Ω := ∏ k, y ⟨k, c k⟩
variable (R : Type) [CommRing R] [Algebra R Ω]
end Segre
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


