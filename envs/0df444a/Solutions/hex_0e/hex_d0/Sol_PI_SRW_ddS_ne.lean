-- Prove2me | solution 1 for PI.SRW.ddS_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:27:34.17393+00:00
-- url     : https://prove2.me/submissions/1fd97c22-ea58-49e4-95e7-afb14b45d874

import Mathlib
import Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
import Definitions.hex_bf.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTraceSurjective_IsTrMulConjOfMem
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Theorems.hex_1f.hex_1e.Thm_PI_SRW_alg_inj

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.SRW
theorem _root_.solution (D : D7) : ddS D ≠ 0 := by
  rw [ddS, Ne, FractionalIdeal.coeIdeal_eq_zero, Ideal.map_eq_bot_iff_of_injective (alg_inj D)]
  exact differentIdeal_ne_bot
end PI.SRW
