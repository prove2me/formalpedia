-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartCrossRatio_equiv_c16af8a564c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:44:32.408745+00:00
-- url     : https://prove2.me/submissions/17d75977-69ba-4bb3-ae59-49b6eb7eb11a

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_c0.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ImportsBis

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
open MvPolynomial
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace ChartCrossRatio
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.ChartCrossRatio.Statement ↔ GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ChartCrossRatio.Statement := by
  constructor
  · intro h ι _ _ n P D G c c' j
    exact h ι n P (AddBlockData.toObjects D) G.d G.g G.isFormSystem c c' j
  · intro h ι _ _ n P D d g hg c c' j
    exact h ι n P (AddBlockData.ofObjects D) (ChartForms.ofFormSystem hg) c c' j
end ChartCrossRatio
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
