-- Prove2me | solution 1 for GlobalTheory.EtC.SecProd.sec_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:31:01.070609+00:00
-- url     : https://prove2.me/submissions/062e0b00-d2ed-47a5-a6ab-8c5f2ebb5ea5

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_c4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsSpecProdBijective
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_EtC_SecProd_res_comp
import Theorems.hex_1d.hex_5c.Thm_GlobalTheory_EtC_loc_iff_etale_affine_points
import Theorems.hex_f3.hex_a2.Thm_GlobalTheory_EtC_sec_ext_glue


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
theorem _root_.solution {R : Type} [CommRing R] (F : Shv R) (W : Scheme.{0}) [IsEmpty W] (a b : Sec F W) : a = b := by
  apply (sec_ext_glue R F W).1 a b
  rw [loc_iff_etale_affine_points]
  · intro x; exact isEmptyElim x
  · intro V W' g k h; rw [res_comp, res_comp, h]
end GlobalTheory.EtC.SecProd
