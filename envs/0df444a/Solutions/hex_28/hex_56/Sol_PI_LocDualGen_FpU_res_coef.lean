-- Prove2me | solution 1 for PI.LocDualGen.FpU.res_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T16:32:28.176339+00:00
-- url     : https://prove2.me/submissions/fdcc4712-f4d3-475e-89a7-07a7b47133a6

import Mathlib
import Definitions.hex_38.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_FpDualUnram
import Definitions.hex_69.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_IsClosedO
import Definitions.hex_68.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfClosed
import Definitions.hex_7f.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_UnramifiedDualGenerator
import Theorems.hex_54.hex_d3.Thm_PI_LocDualGen_FpU_repr_sum
import Theorems.hex_56.hex_d8.Thm_PI_LocDualGen_FpU_res_Phi
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsLocalRing
open PI PI.LocDualGen PI.LocDualGen.FpU
variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (l : ℕ) [Fact l.Prime] [Algebra ℚ_[l] K]
variable [CharP 𝓀[K] l]
attribute [local instance] algRes
namespace PI.LocDualGen.FpU
theorem _root_.solution (hcont : Continuous (algebraMap ℚ_[l] K)) (huni : Irreducible ((l : ℕ) : 𝒪[K]))
    (y : 𝒪[K]) (j : Fin (fdim K l)) :
    (bb K l).repr (residue 𝒪[K] y) j = PadicInt.toZMod (coef K l hcont huni y j) := by
  conv_lhs => rw [(span K l hcont huni y).choose_spec]
  rw [res_Phi, repr_sum]
  rfl
end PI.LocDualGen.FpU
