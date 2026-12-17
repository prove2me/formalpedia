-- Prove2me | solution 1 for GlobalTheory.HeatSym.derOfFun_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:44:21.739341+00:00
-- url     : https://prove2.me/submissions/d939fbe9-2c4d-4e8f-a856-a566628e1cee

import Mathlib
import Definitions.hex_15.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOpSub
import Definitions.hex_4e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointAbelianVarietyThroughFormalPoiStatement
import Definitions.hex_62.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreInvariantVectorFieldsAtGenericPointStatement
import Definitions.hex_d2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationValueSpacesGenericPointDictionaryStatement
import Definitions.hex_aa.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondOrderSymbolBracketRescaleByUnitPowStatement
import Definitions.hex_11.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalSecondOrderSymbolVanishesOfPolarisationStatement
import Definitions.hex_bd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalSymbolZeroOfBracketPreserving
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeatSym
theorem _root_.solution {F : Type} [Field F] (d : F → F) (hadd : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = x * d y + y * d x) (x : F) : GlobalTheory.HeatSym.derOfFun d hadd hmul x = d x := rfl
end GlobalTheory.HeatSym
