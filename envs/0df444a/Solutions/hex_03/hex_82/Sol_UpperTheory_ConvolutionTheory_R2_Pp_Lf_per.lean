-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Pp.Lf.per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:03:32.756278+00:00
-- url     : https://prove2.me/submissions/4f7a0359-71d3-42ac-a917-6bcbcc18efac

import Definitions.hex_d8.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_IsotypQuot
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Definitions.hex_91.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_NormWfLe
import Theorems.hex_89.hex_59.Thm_UpperTheory_ConvolutionTheory_R2_Pp_n_add
import Theorems.hex_9f.hex_be.Thm_UpperTheory_ConvolutionTheory_R2_Pp_rat_n
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
namespace Lf
theorem _root_.solution {f : GL (Fin 2) (A F) → ℂ} (hf : Lf f) (k : F) (x : A F) (g : GL (Fin 2) (A F)) :
    f (gl (nU (rt k + x)) * g) = f (gl (nU x) * g) := by
  obtain ⟨γ, hγ⟩ := rat_n k
  rw [n_add, ← hγ, mul_assoc, hf.2]
end Lf
end UpperTheory.ConvolutionTheory.R2.Pp
