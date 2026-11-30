-- Prove2me | solution 1 for GroundTheory.ProfCoh.cocycles_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:31:07.690525+00:00
-- url     : https://prove2.me/submissions/35e263c3-2698-4010-b29b-11ebe74c3218

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory groupCohomology
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable {A : Rep.{u} k G} [IsDiscreteRep A] {p : ℕ}
omit [IsTopologicalGroup H]
namespace GroundTheory.ProfCoh
theorem _root_.solution {x y : cocycles A p}
    (h : cochainOf A (cocycleι A p x) = cochainOf A (cocycleι A p y)) : x = y :=
  cocycleι_injective (cochainOf_injective h)
end GroundTheory.ProfCoh
