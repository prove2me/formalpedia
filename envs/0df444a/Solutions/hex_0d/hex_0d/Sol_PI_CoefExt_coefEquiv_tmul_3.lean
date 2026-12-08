-- Prove2me | solution 3 for PI.CoefExt.coefEquiv_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:43:38.596109+00:00
-- url     : https://prove2.me/submissions/0cc27672-f2fd-4266-bbbf-e425eea29909

import Mathlib
import Definitions.hex_c1.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefCrys
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open PI PI.CoefExt
variable {Qp LL LL' BB : Type} [Field Qp] [Field LL] [Field LL'] [Algebra Qp LL] [Algebra Qp LL']
  [Algebra LL LL'] [IsScalarTower Qp LL LL'] [AddCommGroup BB] [Module Qp BB] {k : ℕ}
theorem solution (c : LL') (v : Fin k → LL) (b : BB) :
    coefEquiv (c ⊗ₜ[LL] (v ⊗ₜ[Qp] b)) = (fun i => v i • c) ⊗ₜ[Qp] b := by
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
  | (try unfold coefEquiv; first | rfl | omega | ring | norm_num | simp_all | grind)
