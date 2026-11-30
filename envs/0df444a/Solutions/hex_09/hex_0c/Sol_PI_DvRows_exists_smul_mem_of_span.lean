-- Prove2me | solution 1 for PI.DvRows.exists_smul_mem_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:43:42.899938+00:00
-- url     : https://prove2.me/submissions/02438cf4-5bc3-43a4-a205-8a1f10408bc1

import Mathlib
import Definitions.hex_57.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_AsmDual
import Definitions.hex_36.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_Adapted
import Theorems.hex_85.hex_65.Thm_Formalism_LFunctionChainParameters_LLcv_span_le_locS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.DvRows
open NumberField IsDedekindDomain Formalism.BasicNotions PI.Dv Formalism.LFunctionChainParameters.LLcv
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace PI.DvRows
theorem _root_.solution {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] (M : Submodule (𝓞 K) V) {x : V}
    (hx : x ∈ Submodule.span K (M : Set V)) : ∃ s : 𝓞 K, s ≠ 0 ∧ s • x ∈ M := by
  obtain ⟨s, hs, hsx⟩ := span_le_locS M hx
  exact ⟨s, nonZeroDivisors.ne_zero hs, hsx⟩
end PI.DvRows
