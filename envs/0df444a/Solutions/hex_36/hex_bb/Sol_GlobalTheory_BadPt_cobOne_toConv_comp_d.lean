-- Prove2me | solution 1 for GlobalTheory.BadPt.cobOne_toConv_comp_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:38:58.564587+00:00
-- url     : https://prove2.me/submissions/577eeba3-1145-489c-a0a3-738ed137e686

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_d0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionLagrangianSign
import Theorems.hex_cf.hex_9f.Thm_GlobalTheory_BadPt_cobOne_dual_eq_zero_iff
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_d6.hex_cb.Thm_ReciprocityTheory_L2DbarEstimates_d_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt
variable {R A : Type} [CommRing R] [CommRing A] [Bialgebra R A] [Module.Finite R A] [Module.Projective R A]
  [Coalgebra.IsCocomm R A]
namespace GlobalTheory.BadPt
theorem _root_.solution (l : Cot R A →ₗ[R] R) :
    cobOne R (CartierDual R A) (WithConv.toConv (l ∘ₗ AugCot.d (Bialgebra.counitAlgHom R A))) = 0 :=
  (cobOne_dual_eq_zero_iff _).2 fun a b => by
    change l (AugCot.d _ (a * b)) = _
    rw [AugCot.d_mul, map_add, map_smul, map_smul]
    rfl
end GlobalTheory.BadPt
