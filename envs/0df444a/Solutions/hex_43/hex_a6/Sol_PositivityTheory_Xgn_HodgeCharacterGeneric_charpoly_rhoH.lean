-- Prove2me | solution 1 for PositivityTheory.Xgn.HodgeCharacterGeneric.charpoly_rhoH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:25:33.620921+00:00
-- url     : https://prove2.me/submissions/8e755957-e954-4695-b039-fbda41e836f5

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e5.hex_24.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeCharacterGeneric
import Theorems.hex_05.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_prod
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HodgeCharacterGeneric
open Polynomial GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatBasic TensorProduct
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] [CharZero K]
variable {V : Type} [AddCommGroup V] [Module K V]
namespace PositivityTheory.Xgn.HodgeCharacterGeneric
theorem _root_.solution {O : Type} [CommRing O] [StarRing O] {d : ℕ} (B : Germ.FB K d O) (a : O) :
    (rhoH B a).charpoly = (rho B a).charpoly * (rho B (star a)).charpoly := by
  classical
  let b := (Pi.basisFun K (Fin d)).prod (Pi.basisFun K (Fin d))
  have hM : LinearMap.toMatrix b b (rhoH B a) =
      Matrix.fromBlocks (rho B a) 0 (-Matrix.transpose (bil (B.ad a) 1 1))
        (Matrix.transpose (rho B (star a))) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [b, LinearMap.toMatrix_apply, rhoH, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  rw [← LinearMap.charpoly_toMatrix (rhoH B a) b, hM, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_transpose]
end PositivityTheory.Xgn.HodgeCharacterGeneric
