-- Prove2me | solution 1 for LateralTheory.E.CechLevelsPf.part1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:04:02.958761+00:00
-- url     : https://prove2.me/submissions/0d53eec5-191d-479a-8243-17c71a932ab2

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Definitions.hex_dc.hex_46.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels
import Theorems.hex_59.hex_99.Thm_LateralTheory_E_CechLevelsPf_qm_integral
import Theorems.hex_a8.hex_e6.Thm_LateralTheory_E_CechLevelsPf_qm_surj
import Theorems.hex_6e.hex_22.Thm_LateralTheory_E_CechLevelsPf_spec_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.CechLevelsPf
open PrimeSpectrum
namespace LateralTheory.E.CechLevelsPf
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (I : Ideal A) (h : φ.IsIntegral)
    (hs : Function.Surjective (PrimeSpectrum.comap φ)) :
    IsIntegralHom (Spec.map (CommRingCat.ofHom φ)) ∧ Surjective (Spec.map (CommRingCat.ofHom φ)) ∧
    IsIntegralHom (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (I.map φ) φ Ideal.le_comap_map))) ∧
    Surjective (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (I.map φ) φ Ideal.le_comap_map))) :=
  ⟨IsIntegralHom.SpecMap_iff.2 h, spec_surj _ hs, IsIntegralHom.SpecMap_iff.2 (qm_integral φ I h),
    spec_surj _ (qm_surj φ I hs)⟩
end LateralTheory.E.CechLevelsPf
