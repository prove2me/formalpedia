-- Prove2me | solution 1 for LateralTheory.E.ChartsGeom_vpaPf.chartMap_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:07:52.412861+00:00
-- url     : https://prove2.me/submissions/75b65457-1311-4108-9ccb-2ecf047c32f4

import Definitions.hex_bb.hex_48.Def_Development_EtaleCohomology_EtaleSheaves_FibreIdem
import Definitions.hex_69.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_ChartsGeomVpaPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.StdChartsProof
open LateralTheory LateralTheory.E LateralTheory.E.ChartsGeom_vpaPf
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
namespace LateralTheory.E.ChartsGeom_vpaPf
theorem _root_.solution {Z : Scheme.{0}} {U : Z.Opens} (hU : IsAffineOpen U) (φ : Γ(Z, U) →+* K)
    (hi : Function.Injective φ) (B : Subalgebra A K) (hr : φ.range = B.toSubring) :
    Set.range (chartMap hU φ hi B hr).base = (U : Set Z) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (chartEquiv φ hi B hr).toRingHom)) := by
    have : IsIso (CommRingCat.ofHom (chartEquiv φ hi B hr).toRingHom) :=
      (RingEquiv.toCommRingCatIso (chartEquiv φ hi B hr)).isIso_hom
    infer_instance
  unfold chartMap
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  rw [Set.range_eq_univ.mpr (Scheme.Hom.surjective _), Set.image_univ]
  exact hU.range_fromSpec
end LateralTheory.E.ChartsGeom_vpaPf
