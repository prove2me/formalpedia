-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartPrimality_equiv_cdbb5cc09b7d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:42:31.883423+00:00
-- url     : https://prove2.me/submissions/cf8e5db9-9779-4cdc-8368-4f62777684ef

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_7a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ImportsRest
import Theorems.hex_7c.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_extIdeal_d0d09329c31f
import Theorems.hex_7c.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_symm_extIdeal_4417b5eee830


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace ChartPrimality
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.ChartPrimality.Statement ↔ GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ChartPrimality.Statement := by
  constructor
  · intro hA ι _ _ n P D
    obtain ⟨Q, hQ⟩ := hA ι n P (AddBlockEq.split_model_to_place_model D)
    exact ⟨Q, hQ.trans (AddBlockEq.addBlockEquiv_symm_extIdeal D)⟩
  · intro hB ι _ _ n P D
    obtain ⟨Q, hQ⟩ := hB ι n P (AddBlockEq.toIndefiniteRowSideFullHecke D)
    exact ⟨Q, hQ.trans (AddBlockEq.addBlockEquiv_extIdeal D)⟩
end ChartPrimality
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
