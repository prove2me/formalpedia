-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.orderAtPullbackInvariant_baseChange_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:34:15.583493+00:00
-- url     : https://prove2.me/submissions/f554da02-2748-44ca-af5b-ea2babe3ef13

import Mathlib
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_a3.hex_28.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_GeometryHypotheses
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_b5.hex_27.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderPullbackInvariance
import Theorems.hex_ee.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_orderAt_comap_of_isOpenImmersion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (hG : PrincipalizationGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    (_hT : T.IsAdmissible) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L) :
    OrderAtPullbackInvariant T (pullback.fst T.structMap (specMapOfFieldHom T.base L f)) := by
  intro B b pB IB EB hB hcomm Q q p hpb A y
  have hbig : IsPullback q (p ≫ pullback.snd T.structMap (specMapOfFieldHom T.base L f)) pB
      (specMapOfFieldHom T.base L f) := by
    rw [← hcomm]
    exact hpb.paste_vert (IsPullback.of_hasPullback T.structMap (specMapOfFieldHom T.base L f))
  have he : hbig.isoPullback.hom ≫ pullback.fst pB (specMapOfFieldHom T.base L f) = q :=
    hbig.isoPullback_hom_fst
  have : IsOpenImmersion hbig.isoPullback.hom := inferInstance
  have hkey := hG.orderAt_baseChange (MarkedIdealWithBoundary.mk T.base B pB IB T.mult EB) hB L f A
      (hbig.isoPullback.hom.base y)
  have hq : (pullback.fst pB (specMapOfFieldHom T.base L f)).base (hbig.isoPullback.hom.base y)
      = q.base y := congrArg (fun m : Q ⟶ B => m.base y) he
  calc orderAt (A.comap q) y
      = orderAt (A.comap (hbig.isoPullback.hom ≫
          pullback.fst pB (specMapOfFieldHom T.base L f))) y := by
        rw [he]
    _ = orderAt ((A.comap (pullback.fst pB (specMapOfFieldHom T.base L f))).comap
          hbig.isoPullback.hom) y := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = orderAt (A.comap (pullback.fst pB (specMapOfFieldHom T.base L f)))
          (hbig.isoPullback.hom.base y) :=
        orderAt_comap_of_isOpenImmersion _ _ y
    _ = orderAt A ((pullback.fst pB (specMapOfFieldHom T.base L f)).base
          (hbig.isoPullback.hom.base y)) := hkey
    _ = orderAt A (q.base y) := by rw [hq]
end FunctorialResolution.EmbeddedResolution
