-- Prove2me | solution 1 for PI.SRW.cstab_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:26:41.83327+00:00
-- url     : https://prove2.me/submissions/b3be50e1-0388-4f04-a247-c5a1574e6efa

import Mathlib
import Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
import Definitions.hex_bf.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTraceSurjective_IsTrMulConjOfMem
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Theorems.hex_69.hex_35.Thm_PI_SRW_cstab_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
open PI PI.SRW
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace PI.SRW
theorem _root_.solution {I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E} (hI : CStab I) : CStab I⁻¹ := by
  intro x hx
  by_cases h0 : I = 0
  · rw [h0, inv_zero] at hx ⊢
    rw [(FractionalIdeal.mem_zero_iff _).mp hx, star_zero]
    exact (FractionalIdeal.mem_zero_iff _).mpr rfl
  · rw [FractionalIdeal.mem_inv_iff h0] at hx ⊢
    intro y hy
    have h1 := cstab_one _ (hx (star y) (hI y hy))
    rwa [star_mul', star_star] at h1
end PI.SRW
