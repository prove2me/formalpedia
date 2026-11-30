-- Prove2me | solution 1 for PI.CntNotIntW.dualApprox_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:42:53.61434+00:00
-- url     : https://prove2.me/submissions/6f400f46-0ebe-4efc-bb6a-3e13d8717bd7

import Mathlib
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
import Definitions.hex_17.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TraceOfKer
import Definitions.hex_7c.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DSurjDef
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
import Theorems.hex_73.hex_f3.Thm_PI_CntNotIntW_int_memK
import Theorems.hex_fe.hex_50.Thm_PI_CntNotIntW_val_ell_lt
import Theorems.hex_ba.hex_26.Thm_PI_CntNotIntW_approx_core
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
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S
open Classical ValuativeRel
open scoped TensorProduct
namespace PI.CntNotIntW
theorem _root_.solution (hS : PowSmall) (hP : PiSurj) : DualApprox := by
  intro K _ _ p _ Fp _ _ _ _ _ hc hfin ι hd hval z hz k
  haveI : CharZero Fp :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[Loc.resChar p] Fp).injective
  exact approx_core hS hc hfin ι (hP K (Loc.resChar p) Fp hc hfin ι hd) (int_memK ι hval)
    (val_ell_lt ι hval) z hz k
end PI.CntNotIntW
