-- Prove2me | solution 1 for NRR.HumanExport.ConvexFigureModel.toBody_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:16:55.598925+00:00
-- url     : https://prove2.me/submissions/107ef4c7-c451-4e97-9c4a-b2e810e6255b

import Mathlib
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel

set_option autoImplicit true
open Set MeasureTheory
noncomputable section
open NRR NRR.HumanExport
open NRR.HumanExport.ConvexFigureModel
variable {α : Type} [ConvexFigureModel α]
namespace NRR.HumanExport.ConvexFigureModel
theorem _root_.solution (F : α) :
    ((toBody F : NRR.Geometry.ConvexBody Plane) : Set Plane) =
      ConvexFigureModel.carrier F := rfl
end NRR.HumanExport.ConvexFigureModel
