-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_normal_of_sameModel_2c7d05cbb6a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:25.508828+00:00
-- url     : https://prove2.me/submissions/f3481988-0d19-4e22-81b1-7984b3c8232f

import Mathlib
import Definitions.hex_0e.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_f9.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPointOfSameModel
import Theorems.hex_2a.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isLocalization_locIn_38c9f18bec5e
import Theorems.hex_d6.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_point_of_sameModel_9dcdfc462adc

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
theorem _root_.solution {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
    {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι' k) → Ω} (h : IndefiniteRowSideFullHecke.Kleiman2.SameModel S y y')
    (hn : IndefiniteRowSideFullHecke.Kleiman2.IsNormalModel S y') : IndefiniteRowSideFullHecke.Kleiman2.IsNormalModel S y := by
  intro c hc
  refine @IsIntegrallyClosed.of_isLocalization_maximal _ _
    (fun P _ => IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S y c) P) (fun _ _ => inferInstance)
    (fun P _ => (toLocIn _ P).toAlgebra) (fun P _ => isLocalization_locIn _ P) inferInstance
    (fun P _ => ?_)
  obtain ⟨c', hc', P', hP', hzz⟩ := exists_point_of_sameModel h hc P
  have := hP'
  have := hn c' hc'
  let _ := (toLocIn (chartRingOver S y' c') P').toAlgebra
  have := isLocalization_locIn (chartRingOver S y' c') P'
  show IsIntegrallyClosed (IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S y c) P)
  rw [hzz]
  exact isIntegrallyClosed_of_isLocalization _ P'.primeCompl P'.primeCompl_le_nonZeroDivisors
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
