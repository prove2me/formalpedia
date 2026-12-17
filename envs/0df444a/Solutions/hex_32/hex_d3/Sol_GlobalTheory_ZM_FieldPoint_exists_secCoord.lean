-- Prove2me | solution 1 for GlobalTheory.ZM.FieldPoint.exists_secCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:53:19.859147+00:00
-- url     : https://prove2.me/submissions/e19a00b9-b6f9-4b7d-80b7-a4cf514a0d92

import Mathlib
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsE8ThetaStructure
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_ea.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecCoordOfSubsingletonPic
import Theorems.hex_51.hex_c1.Thm_GlobalTheory_ZM_FieldPoint_exists_secCoord_of_subsingleton_pic
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM
open scoped CategoryTheory.Obj
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FieldPoint
namespace GlobalTheory.ZM.FieldPoint
theorem _root_.solution : ∀ (o : Type) [CommRing o] (m : ℕ) (K : Type) [Field K] (y : Sp K ⟶ PSpace o m),
    ∃ v : Fin (m + 1) → K, SecCoord (GlobalTheory.ProjSpace.O1 o m) (GlobalTheory.ProjSpace.coord o m) y v :=
  fun o _ m _ _ y => exists_secCoord_of_subsingleton_pic (O1_isLB o m) _ y
end GlobalTheory.ZM.FieldPoint
