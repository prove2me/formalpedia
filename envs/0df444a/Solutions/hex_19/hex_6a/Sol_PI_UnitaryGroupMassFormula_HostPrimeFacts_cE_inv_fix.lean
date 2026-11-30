-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HostPrimeFacts.cE_inv_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:59:48.208972+00:00
-- url     : https://prove2.me/submissions/ec015297-170e-43b9-be54-2df2e1bec923

import Definitions.hex_1b.hex_04.Def_Formalism_PeriodIntegrals_EtaHostFacts
import Definitions.hex_e5.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostPrimeSplitting_DSplit
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Ideal
open scoped Pointwise
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HostPrimeFacts
variable {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R)
namespace PI.UnitaryGroupMassFormula.HostPrimeFacts
theorem _root_.solution (x : 𝓞 H.F) :
    (cE H)⁻¹ • algebraMap (𝓞 H.F) (𝓞 H.E) x = algebraMap (𝓞 H.F) (𝓞 H.E) x := by
  have hfix : H.conj ((x : H.F) : H.E) = ((x : H.F) : H.E) := (H.der.mem_F _).mp (x : H.F).2
  apply RingOfIntegers.ext
  show (cE H)⁻¹ ((x : H.F) : H.E) = ((x : H.F) : H.E)
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
  exact hfix.symm
end PI.UnitaryGroupMassFormula.HostPrimeFacts
