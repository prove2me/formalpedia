-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Pp.int_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:47:14.070645+00:00
-- url     : https://prove2.me/submissions/b894dc9c-4a17-416c-a3f7-780e8b24275e

import Definitions.hex_d8.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_IsotypQuot
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Definitions.hex_91.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_NormWfLe
import Theorems.hex_01.hex_a5.Thm_UpperTheory_ConvolutionTheory_R2_Pp_int_one
import Theorems.hex_e7.hex_06.Thm_GroundTheory_Automorphic_FourierWhittaker_mem_vecLattice
import Theorems.hex_08.hex_e5.Thm_GroundTheory_Automorphic_FourierWhittaker_setIntegral_comp_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Pp
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Pp
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.ConvolutionTheory.R2.Pp
theorem _root_.solution {h : A F → ℂ} (hh : ∀ k x, h (rt k + x) = h x) (a : A F) :
    ∫ b in fundamentalSet F, h (b + a) ∂(adeleMeasure F) = ∫ b in fundamentalSet F, h b ∂(adeleMeasure F) := by
  rw [← int_one (ι := Fin 1), ← int_one (ι := Fin 1) h]
  refine setIntegral_comp_add (fun _ => a) (h := fun x => h (x default)) fun ξ hξ x => ?_
  obtain ⟨η, rfl⟩ := mem_vecLattice.1 hξ
  exact hh _ _
end UpperTheory.ConvolutionTheory.R2.Pp
