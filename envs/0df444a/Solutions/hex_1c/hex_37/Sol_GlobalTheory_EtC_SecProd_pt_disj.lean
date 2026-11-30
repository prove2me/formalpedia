-- Prove2me | solution 1 for GlobalTheory.EtC.SecProd.pt_disj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:31:02.541266+00:00
-- url     : https://prove2.me/submissions/0a8023c0-e4c5-46b7-9759-3ff792cdac40

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_c4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsSpecProdBijective
import Theorems.hex_88.hex_5e.Thm_GlobalTheory_EtC_SecProd_pt_fst
import Theorems.hex_fe.hex_dd.Thm_GlobalTheory_EtC_SecProd_pt_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SecProd
variable (A B : Type) [CommRing A] [CommRing B]
namespace GlobalTheory.EtC.SecProd
theorem _root_.solution (y : Spec (CommRingCat.of A)) (z : Spec (CommRingCat.of B)) :
    (Spec.map (CommRingCat.ofHom (RingHom.fst A B))) y ≠ (Spec.map (CommRingCat.ofHom (RingHom.snd A B))) z := by
  rw [pt_fst, pt_snd]
  intro h
  exact Sum.inl_ne_inr ((PrimeSpectrum.primeSpectrumProd A B).symm.injective h)
end GlobalTheory.EtC.SecProd
