-- Prove2me | solution 3 for PI.UnitaryGroupMassFormula.UnitDetRoot.algebraMap_thetaO
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:24:29.43093+00:00
-- url     : https://prove2.me/submissions/d3eea253-9b6f-41d6-8499-919dd37029f1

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold algebraMap; try unfold thetaO; try unfold UnitDetRootDefs.cmTheta; first | rfl | omega | ring | norm_num | simp_all | grind)
