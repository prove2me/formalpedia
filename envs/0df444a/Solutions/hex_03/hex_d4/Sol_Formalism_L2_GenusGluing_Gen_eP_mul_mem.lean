-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.eP_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:05:34.503481+00:00
-- url     : https://prove2.me/submissions/a9773270-d7fc-42dc-b9fe-500401072312

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Theorems.hex_ef.hex_13.Thm_Formalism_L2_GenusGluing_Gen_one_tmul_mem
import Theorems.hex_cd.hex_88.Thm_Formalism_L2_GenusGluing_Gen_iA_algebraMap
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_de.hex_af.Thm_Formalism_L2_DIV_fr_inv_int
import Theorems.hex_06.hex_2c.Thm_Formalism_L2_DIV_idemAd_neg
import Theorems.hex_cc.hex_b6.Thm_Formalism_L2_DIV_idemAd_pos
import Theorems.hex_56.hex_22.Thm_Formalism_L2_DIV_mkAd_apply
import Theorems.hex_d1.hex_e4.Thm_Formalism_UG_P_levelaf_algebraMap_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution (P : HeightOneSpectrum (𝓞 F) → Prop) (c : 𝓞 F) (hc : ∀ w, P w → c ∉ w.asIdeal)
    (u : E ⊗[F] Formalism.L2.Herm.Af F) (hu : iA F E (algebraMap (𝓞 F) E c) * u ∈ Formalism.L2.Herm.intAf F E) :
    eP E P * u ∈ Formalism.L2.Herm.intAf F E := by
  classical
  have hw : ∀ w : HeightOneSpectrum (𝓞 F),
      (if P w then (algebraMap (𝓞 F) (w.adicCompletion F) c)⁻¹ else 0) ∈ w.adicCompletionIntegers F := by
    intro w
    split_ifs with h
    · exact Formalism.L2.DIV.fr_inv_int w c (hc w h)
    · exact zero_mem _
  set wA : Formalism.UG.intAd F := Formalism.L2.DIV.mkAd _ hw with hwA
  have hprod : algebraMap (𝓞 F) (Formalism.L2.Herm.Af F) c * (wA : Formalism.L2.Herm.Af F) =
      ((Formalism.L2.DIV.idemAd P : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) := by
    ext1 w
    show algebraMap (𝓞 F) (w.adicCompletion F) c * ((wA : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) w =
      ((Formalism.L2.DIV.idemAd P : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) w
    rw [hwA, Formalism.L2.DIV.mkAd_apply]
    by_cases h : P w
    · rw [if_pos h, Formalism.L2.DIV.idemAd_pos h]
      refine mul_inv_cancel₀ (Formalism.UG.P.levelaf_algebraMap_ne_zero w c ?_)
      rintro rfl
      exact hc w h (Ideal.zero_mem _)
    · rw [if_neg h, Formalism.L2.DIV.idemAd_neg h, mul_zero]
  have key : eP E P = (1 : E) ⊗ₜ[F] (wA : Formalism.L2.Herm.Af F) * iA F E (algebraMap (𝓞 F) E c) := by
    rw [iA_algebraMap, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm, hprod]
    rfl
  rw [key, mul_assoc]
  exact mul_mem (one_tmul_mem _ wA.2) hu
end Formalism.L2.GenusGluing.Gen
