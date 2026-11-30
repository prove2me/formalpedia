-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_closure_locIn_442f717dee07
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:55:00.353067+00:00
-- url     : https://prove2.me/submissions/ba9e8128-60fa-40d6-99c8-fe5db108c2be

import Mathlib
import Definitions.hex_0e.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_f9.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPointOfSameModel
import Theorems.hex_30.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locIn_6a2007de8134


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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (A : Subalgebra S Ω) (p : Ideal A) [p.IsPrime] :
    Subfield.closure (IndefiniteRowSideFullHecke.Kleiman2.locIn A p : Set Ω) = Subfield.closure (A : Set Ω) := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    intro u hu
    obtain ⟨a, b, _, rfl⟩ := mem_locIn.mp hu
    exact div_mem (Subfield.subset_closure a.2) (Subfield.subset_closure b.2)
  · exact Subfield.closure_mono (fun a ha => subset_locIn_of_prime ha)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
