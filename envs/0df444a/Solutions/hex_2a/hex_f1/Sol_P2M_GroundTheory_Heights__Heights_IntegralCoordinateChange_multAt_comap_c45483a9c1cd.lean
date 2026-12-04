-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_multAt_comap_c45483a9c1cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:53:51.958151+00:00
-- url     : https://prove2.me/submissions/36c4c583-6267-46c3-aeef-ece8b4086653

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
import Theorems.hex_60.hex_31.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_subst_surjective_07a2525c9241
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_ed.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_localizedModule_eq_of_surjective_2c49ffad9549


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordinateChange
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
namespace GroundTheory.Heights₂.Heights.IntegralCoordinateChange
theorem _root_.solution {A : Matrix T T₂ ℤ} {B : Matrix T₂ T ℤ} (hAB : A * B = 1) (hBA : B * A = 1)
    (J W : Ideal (MRing (dualBlocks T))) (hW : W.IsPrime) :
    Geo.multAt (J.comap (intCoordSubst A)) (W.comap (intCoordSubst A)) = Geo.multAt J W := by
  have hW' : (W.comap (intCoordSubst A)).IsPrime := Ideal.comap_isPrime _ _
  unfold Geo.multAt
  rw [dif_pos hW', dif_pos hW]
  congr 1
  let e := Ideal.quotientEquiv (J.comap (intCoordSubst A)) J (substEquiv hAB hBA)
    (Ideal.map_comap_of_surjective _ (subst_surjective hAB) J).symm
  exact NumbersDVR.length_localizedModule_eq_of_surjective ((intCoordSubst A : MRing (dualBlocks T₂) →ₐ[ℤ]
    MRing (dualBlocks T)) : MRing (dualBlocks T₂) →+* MRing (dualBlocks T)) (subst_surjective hAB) W
    (W.comap (intCoordSubst A)) rfl _ _ e.toAddEquiv fun s x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk J (intCoordSubst A (s * y)) =
        Ideal.Quotient.mk J (intCoordSubst A s) * Ideal.Quotient.mk J (intCoordSubst A y)
      rw [map_mul, map_mul]
end GroundTheory.Heights₂.Heights.IntegralCoordinateChange
