-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.composite_of_chain_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:59:40.392378+00:00
-- url     : https://prove2.me/submissions/144a29d1-42d2-4f9f-ad65-fee627c504c2

import Definitions.hex_45.hex_71.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_TopLengthBoundViaSplitting
import Definitions.hex_0a.hex_29.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_LemmaFiveThreeExtensionOfModule
import Definitions.hex_8f.hex_63.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CompositeOfChainHolds
import Theorems.hex_67.hex_c3.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_displayFree
import Theorems.hex_d4.hex_e3.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_ring_objects_exist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution : CompositeOfChain := by
  intro O _ _ _ X _ T d _ _ G _ r₀ π t ht bl χ₁ ε hP hA eB e₁ hI g₀ s hX
  obtain ⟨D, hD, ⟨i1, i2, i3, i4, i5⟩, _, hT⟩ :=
    ring_objects_exist O X T d G r₀ π t ht bl χ₁ ε hP hA eB e₁ hI g₀ s hX
  exact ⟨D, hD, i1, i2, i3, i4, i5, fun Z =>
    displayFree O X T d G r₀ π t ht bl χ₁ ε hP hA eB e₁ hI g₀ s hX D hD hT Z⟩
end Formalism.RepresentationBoundsCohomology.ringDataObjects
