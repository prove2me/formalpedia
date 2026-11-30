-- Prove2me | solution 1 for PI.OmLocU.dV_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:01:04.154146+00:00
-- url     : https://prove2.me/submissions/52c53c1c-030d-488c-84ae-55765d5f1164

import Mathlib
import Definitions.hex_26.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmAtComplZero
import Definitions.hex_5a.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_VolSqMulIndex
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_36.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExistsUnifFv
import Definitions.hex_1e.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_PairHermZeroRight
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory PI.VolStabSW
  PI.VolStabSW.SdUniqW PI.VolStabSW.LatFactsW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU
theorem _root_.solution : dV v ∈ v.adicCompletionIntegers F := by
  unfold dV
  split_ifs with h
  · obtain ⟨x, _, he⟩ := h.choose_spec.2.2
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← he]
    rw [show algebraMap F (Fv F v) ((x : 𝓞 F) : F) = (((x : 𝓞 F) : F) : v.adicCompletion F) from rfl,
      v.valuedAdicCompletion_eq_valuation']
    exact v.valuation_le_one x
  · exact one_mem _
end PI.OmLocU
