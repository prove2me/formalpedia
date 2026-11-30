-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh___comp_cohomologyInfl_f5ff1cbae902
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:35.079137+00:00
-- url     : https://prove2.me/submissions/0d1568cf-822a-4b2c-a9f6-b81393470f2f

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable (X : ShortComplex (Rep.{u} k G)) [IsDiscreteRep X.X₁] [IsDiscreteRep X.X₂]
  [IsDiscreteRep X.X₃] (N : Subgroup G) [N.Normal]
variable {X}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hX : X.ShortExact)
    (hXN : (X.map (Rep.quotientToInvariantsFunctor k N)).ShortExact) (i j : ℕ)
    (hij : i + 1 = j) :
    δ hXN i j hij ≫ cohomologyInfl X.X₁ N j = cohomologyInfl X.X₃ N i ≫ δ hX i j hij :=
  δ_comp_cohomologyMapAlong (QuotientGroup.mk' N) (continuous_quotientGroup_mk' N)
    (mapQuotientToInvariantsResToSelf X N) hXN hX i j hij
end GroundTheory.ProfCoh
