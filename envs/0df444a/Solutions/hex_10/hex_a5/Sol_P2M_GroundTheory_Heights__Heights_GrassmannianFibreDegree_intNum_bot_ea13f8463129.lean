-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_GrassmannianFibreDegree_intNum_bot_ea13f8463129
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:43:25.758582+00:00
-- url     : https://prove2.me/submissions/746e0bb2-d3f8-445a-a10c-6babb5fe5f14

import Mathlib
import Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
import Definitions.hex_27.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassLinesProj
import Definitions.hex_24.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ConservationDegreeFormOfExistence
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_ca.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsExamples
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_07.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassFibreDegree
import Theorems.hex_6a.hex_25.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_Relabel_intNum_map_rename_03f66fcd6074
import Theorems.hex_c7.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_intNum_projectiveSpace_3fbe2c0ead0a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.GrassmannianFibreDegree
variable (n p : ℕ) [Fact p.Prime]
namespace GroundTheory.Heights₂.Heights.GrassmannianFibreDegree
theorem _root_.solution :
    NumbersDVR.intNum (ZMod p) (⊥ : Ideal (NumbersDVR.MRing (plBlocks 1 1 n) (ZMod p)))
      (fun _ : Fin n => fun _ : Fin 1 => (1 : ℤ)) = 1 := by
  have h := FieldNumbers.Relabel.intNum_map_rename (F := ZMod p) (Equiv.ofUnique Unit (Fin 1))
    (coordEquiv n) (fun _ => Subsingleton.elim _ _)
    (⊥ : Ideal (NumbersDVR.MRing (FieldNumbers.ProjIdx n) (ZMod p)))
    (fun _ : Fin n => fun _ : Fin 1 => (1 : ℤ))
  rw [Ideal.map_bot] at h
  rw [h]
  exact FieldNumbers.intNum_projectiveSpace (ZMod p) n
end GroundTheory.Heights₂.Heights.GrassmannianFibreDegree
