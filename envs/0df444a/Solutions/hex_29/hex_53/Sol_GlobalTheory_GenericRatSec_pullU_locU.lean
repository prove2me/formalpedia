-- Prove2me | solution 1 for GlobalTheory.GenericRatSec.pullU_locU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:27:00.472485+00:00
-- url     : https://prove2.me/submissions/1c7c4c26-04c9-48af-a7f9-c74448080726

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_fd.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GlobalFunctionsDvrOpen
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_38.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecUnitGenericFibre
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_84.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullU_res
import Theorems.hex_1a.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_DVR_res_pullU_eq
import Theorems.hex_1e.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_pullU_res
import Theorems.hex_96.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_pullU_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericRatSec
open ReciprocityTheory.ChartRestriction.G.DVR (res_res' pullU_res res_pullU_eq)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {ϖ : O} {Z : Scheme.{0}} (f : Z ⟶ Spec (.of O))
variable (hϖ : Irreducible ϖ)
include hϖ
namespace GlobalTheory.GenericRatSec
theorem _root_.solution (D : LB Z) (sig : (D.pull (genericι f)).Gen) (i : D.ι) :
    pullU (genericι f) _ (locU f hϖ D sig i) =
      res (preimage_le f D i _ inf_le_left) (sig.s (fun _ => i)) :=
  (exists_pre f hϖ _ inf_le_right _).choose_spec
end GlobalTheory.GenericRatSec
