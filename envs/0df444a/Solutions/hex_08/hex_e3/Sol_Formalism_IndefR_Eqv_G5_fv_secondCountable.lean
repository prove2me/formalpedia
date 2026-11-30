-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.fv_secondCountable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:08:12.656107+00:00
-- url     : https://prove2.me/submissions/9847e7de-25fb-4f95-a3e0-cfc9ae9e3983

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Theorems.hex_29.hex_7f.Thm_Formalism_IndefR_Eqv_G5_numField_countable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal RestrictedProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology Filter
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) : SecondCountableTopology (Fv F v) := by
  have := numField_countable F
  have : TopologicalSpace.SeparableSpace (Fv F v) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (HeightOneSpectrum.denseRange_algebraMap F v)
  exact UniformSpace.secondCountable_of_separable (Fv F v)
end Formalism.IndefR.Eqv.G5
