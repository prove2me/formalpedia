-- Prove2me | Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:01:11.066534+00:00
-- url     : https://prove2.me/theorems/4851ac9c-6498-4dc1-93b7-ab7d0bf89b71
-- title:
--   PPair Num Section Cut
-- statement:
--   Definitions and structural lemmas for PPair Num Section Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean

import Mathlib
import Definitions.hex_54.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionIndependence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
section CycEval
variable {K : Type*} {ι : K → Type*} {R : Type*} [CommRing R]
end CycEval
section Additivity
end Additivity
section Cut
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
end Cut
end
end GroundTheory.Heights₂.Heights.NumbersDVR


