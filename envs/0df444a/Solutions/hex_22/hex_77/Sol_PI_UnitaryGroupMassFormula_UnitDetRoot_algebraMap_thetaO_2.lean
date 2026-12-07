-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.UnitDetRoot.algebraMap_thetaO
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:56:50.861153+00:00
-- url     : https://prove2.me/submissions/3bd7d9f3-b8ed-4245-a510-7ddf3cd9a85f

import Definitions.hex_55.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_IdealPowPrincipal
import Definitions.hex_6b.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_GlobVol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NumberField ComplexConjugate
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnitDetRoot
open PI
theorem solution {a : ℕ} {b c : ℤ} {d : ℕ} (hok : UnitDetRootDefs.CmOK a b c d) :
    algebraMap (𝓞 (KF b d)) ℂ (thetaO hok) = UnitDetRootDefs.cmTheta b d := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
