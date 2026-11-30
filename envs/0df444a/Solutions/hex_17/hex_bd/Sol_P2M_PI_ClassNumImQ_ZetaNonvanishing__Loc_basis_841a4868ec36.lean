-- Prove2me | solution 1 for P2M_PI_ClassNumImQ_ZetaNonvanishing__Loc_basis_841a4868ec36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T05:14:37.238911+00:00
-- url     : https://prove2.me/submissions/aa59b203-10b3-457e-8411-92ae4caeb2d6

import Mathlib
import Definitions.hex_88.hex_98.Def_Formalism_PeriodIntegrals_ClassNumImQ
import Definitions.hex_95.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_Development
import Definitions.hex_f1.hex_0e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ClassNumImQInt
import Definitions.hex_f1.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticInvariants_QuadPolyIrreducible
import Definitions.hex_14.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_LocOdd
import Theorems.hex_78.hex_02.Thm_P2M_PI_ClassNumImQ_ZetaNonvanishing__Loc_om_coe_5fa917f41074
import Theorems.hex_4f.hex_09.Thm_imag_quadratic_integral_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PI PI.ClassNumImQ PI.ClassNumImQ.ZetaNonvanishing₂ PI.ClassNumImQ.ZetaNonvanishing₂.Loc
variable {d : ℕ} {K : Type} [Field K] [NumberField K] {b : K}
namespace PI.ClassNumImQ.ZetaNonvanishing₂.Loc
theorem _root_.solution (hq : QuadData d K b) (x : 𝓞 K) : ∃ m n : ℤ, x = m + n * om hq := by
  obtain ⟨m, n, h⟩ := (imag_quadratic_integral_basis d K b hq).2 x
  refine ⟨m, n, RingOfIntegers.ext ?_⟩
  rw [h]
  push_cast [om_coe]
  rfl
end PI.ClassNumImQ.ZetaNonvanishing₂.Loc
