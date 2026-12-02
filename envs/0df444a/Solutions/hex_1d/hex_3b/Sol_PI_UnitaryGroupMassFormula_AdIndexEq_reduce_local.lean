-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AdIndexEq.reduce_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:42:52.831398+00:00
-- url     : https://prove2.me/submissions/f79905b3-4894-43f1-8029-a68281bd9276

import Definitions.hex_e4.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_LiftMatMapSame
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f6.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_Reduce
import Theorems.hex_86.hex_c5.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_finite_bad
import Theorems.hex_d0.hex_99.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_reduce_aux

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AdIndexEq
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped TensorProduct
open Formalism.MainNotions.S
namespace PI.UnitaryGroupMassFormula.AdIndexEq
theorem _root_.solution : ReduceLoc := by
  intro I x
  have hfin := finite_bad I x
  exact reduce_aux I hfin.toFinset x (fun v hv => by
    by_contra h
    exact hv (hfin.mem_toFinset.2 h))
end PI.UnitaryGroupMassFormula.AdIndexEq
