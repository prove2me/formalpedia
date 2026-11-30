-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.compl_secondCountable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:15:09.408118+00:00
-- url     : https://prove2.me/submissions/3c0e4f86-fd41-4d17-b0b4-7534409ce6f9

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
theorem _root_.solution (w : InfinitePlace F) : SecondCountableTopology w.Completion := by
  have := numField_countable F
  have : Countable (WithAbs w.1) := Countable.of_equiv F (WithAbs.equiv w.1).symm
  have : TopologicalSpace.SeparableSpace w.Completion :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (InfinitePlace.Completion.denseRange_coe w)
  exact UniformSpace.secondCountable_of_separable _
end Formalism.IndefR.Eqv.G5
