-- Prove2me | solution 1 for LateralTheory.E.LeafExcPf.cone_coker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:10:05.820288+00:00
-- url     : https://prove2.me/submissions/1b5b67bb-9249-4b00-ba23-f253baf32b1f

import Definitions.hex_ee.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfConePush
import Definitions.hex_e4.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf
namespace LateralTheory.E.LeafExcPf
theorem _root_.solution (hA1 : A1) (R : Type) [CommRing R] (F : Shv R) {K L : Cx R} (a : K ⟶ L)
    (ha : ∀ n, Mono (a.f n)) (n : ℤ) :
    Function.Bijective (HK.pull R (mappingCone.descShortComplex
      (ShortComplex.mk a (cokernel.π a) (cokernel.condition a))) F n) := by
  have : Mono a := HomologicalComplex.mono_of_mono_f a ha
  have hS : (ShortComplex.mk a (cokernel.π a) (cokernel.condition a)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel a) }
  have := mappingCone.quasiIso_descShortComplex hS
  exact hA1 R _ F n
end LateralTheory.E.LeafExcPf
