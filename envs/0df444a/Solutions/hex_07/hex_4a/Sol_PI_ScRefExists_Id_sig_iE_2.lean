-- Prove2me | solution 2 for PI.ScRefExists.Id.sig_iE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:09.921367+00:00
-- url     : https://prove2.me/submissions/42cc2506-f5bd-4167-96d0-1f8408353e14

import Mathlib
import Definitions.hex_6c.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_IdemLiftOfSteps
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_74.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_IdemTen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S IsDedekindDomain
open scoped TensorProduct
open PI PI.ScRefExists PI.ScRefExists.Id
variable (I : Formalism.MainNotions.S.AutInst)
theorem solution (e : I.E) : sigA I (iE I e) = iE I (star e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
