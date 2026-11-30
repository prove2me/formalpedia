-- Prove2me | solution 1 for GlobalTheory.Specialise.LocAt.emb_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:27:09.787916+00:00
-- url     : https://prove2.me/submissions/b751157b-a1b8-48ad-a45e-e20293c5ee49

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K}
namespace GlobalTheory.Specialise
namespace LocAt
theorem _root_.solution (hi : Function.Injective i) (ev : R →+* C) : Function.Injective (LocAt.emb hi ev) :=
  (IsLocalization.lift_injective_iff _).2 fun _ _ =>
    ⟨fun h => by simpa using congrArg (LocAt.emb hi ev) h, fun h => congrArg _ (hi h)⟩
end LocAt
end GlobalTheory.Specialise
