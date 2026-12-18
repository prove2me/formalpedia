-- Prove2me | solution 1 for GlobalTheory.IntPointFnSq.c_eq_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:37:23.315204+00:00
-- url     : https://prove2.me/submissions/49b40106-d743-4992-9e2d-909bf5fb6274

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIsoCarriesSharpPointsToConjugates
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFunctionThetaSectionIntegralPoint
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_24.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSquareProductIsFunctionOnSpec
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_CoordToExt_c_zero
import Theorems.hex_7e.hex_41.Thm_GlobalTheory_Poinc_ThetaOne_c_zero
import Theorems.hex_0a.hex_1a.Thm_GlobalTheory_UT_SymFrame_eta_eq
import Theorems.hex_e2.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_c_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
open GlobalTheory.Poinc.ThetaOne GlobalTheory.Poinc.Sep GlobalTheory.UT GlobalTheory.FieldBaseChange
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.Poinc.Sep.Frames GlobalTheory.UT.CoefBasic
open GlobalTheory GlobalTheory.IntPointFnSq
namespace GlobalTheory.IntPointFnSq
theorem _root_.solution (V : Type) [CommRing V] [IsDomain V] (D : DegPre V) (χ : D.X) :
    (D.c (χ + -χ)).left = (η[D.P.A]).left := by
  rw [add_neg_cancel, GlobalTheory.Poinc.ThetaOne.c_zero, ← SymFrame.eta_eq]
end GlobalTheory.IntPointFnSq
