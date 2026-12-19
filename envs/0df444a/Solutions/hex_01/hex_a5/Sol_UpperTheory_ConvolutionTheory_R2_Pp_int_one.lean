-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Pp.int_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:42:34.105282+00:00
-- url     : https://prove2.me/submissions/a75b4bb6-c97d-430b-8970-549e11ed1803

import Definitions.hex_d8.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_IsotypQuot
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Definitions.hex_91.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_NormWfLe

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
theorem _root_.solution {ι : Type} [Fintype ι] [Unique ι] (h : A F → ℂ) :
    ∫ x in vecDomain F ι, h (x default) ∂(vecMeasure F ι) = ∫ b in fundamentalSet F, h b ∂(adeleMeasure F) := by
  have hp := measurePreserving_funUnique (adeleMeasure F) ι
  have e : vecDomain F ι = MeasurableEquiv.funUnique ι (A F) ⁻¹' fundamentalSet F := by
    ext x
    exact ⟨fun hx => hx default trivial, fun hx i _ => by rw [Unique.eq_default i]; exact hx⟩
  rw [e]
  convert hp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) h (fundamentalSet F) using 2
  all_goals first | rfl | congr!
end UpperTheory.ConvolutionTheory.R2.Pp
