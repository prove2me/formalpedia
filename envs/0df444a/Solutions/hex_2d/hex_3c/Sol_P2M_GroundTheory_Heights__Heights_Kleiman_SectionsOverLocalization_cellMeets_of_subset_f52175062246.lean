-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellMeets_of_subset_f52175062246
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:04:22.321479+00:00
-- url     : https://prove2.me/submissions/d0b39756-0aa7-473f-aaaa-d644de948159

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, LinearOrder (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {n : ℕ}
omit [Fintype K] [LinearOrder K] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {I I' : ∀ k, Finset (ι k)} (h : ∀ k, I k ⊆ I' k) (hI' : CellMeets y I') :
    CellMeets y I :=
  fun k i hi => hI' k i (h k hi)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
