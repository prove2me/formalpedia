-- Prove2me | solution 1 for PsiCondAllPf.tlin_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:44:09.52513+00:00
-- url     : https://prove2.me/submissions/a0798410-36fa-47b9-914d-a38cb2a4c6dd

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e4.hex_58.Thm_PI_ScPsiExists_UnitaryGroupMassFormula_tau_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf
variable (I : AutInst)
namespace PsiCondAllPf
theorem _root_.solution (e : I.E) : Formalism.L2.SG.Pf.TypedLoc.tlin I e = PI.ScPsiExists.UnitaryGroupMassFormula.tau I.cm.fixed e :=
  (algebraMap I.F I.E).injective (by
    rw [Formalism.L2.SG.Pf.TypedLoc.tlin_spec, PI.ScPsiExists.UnitaryGroupMassFormula.tau_apply])
end PsiCondAllPf
