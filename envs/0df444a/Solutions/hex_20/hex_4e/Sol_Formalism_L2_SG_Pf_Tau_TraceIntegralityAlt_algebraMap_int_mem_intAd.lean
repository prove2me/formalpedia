-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.algebraMap_int_mem_intAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:54:07.576463+00:00
-- url     : https://prove2.me/submissions/e72aa21a-2339-47a0-84ff-189978d58173

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
theorem _root_.solution (c : 𝓞 F) :
    algebraMap F (Formalism.MainNotions.S.Af F) (algebraMap (𝓞 F) F c) ∈ Formalism.UG.intAd F := fun v => by
  show algebraMap F (Formalism.MainNotions.S.Af F) (algebraMap (𝓞 F) F c) v ∈ _
  rw [FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.mem_adicCompletionIntegers,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact v.valuation_le_one c
end Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
