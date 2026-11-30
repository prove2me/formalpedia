-- Prove2me | Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T17:12:46.091833+00:00
-- url     : https://prove2.me/theorems/db31e20e-049e-43ba-911e-98d715a57470
-- title:
--   Finrank IInf Ker Equiv
-- statement:
--   Definitions and structural lemmas for Finrank IInf Ker Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/FinrankIInfKerEquiv.lean

import Mathlib
import Definitions.hex_c1.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefCrys
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
namespace PI.CoefExt
section Transport
variable {R X Y : Type} [Field R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y] {ι : Type}
end Transport
section Coef
variable {Qp LL LL' BB : Type} [Field Qp] [Field LL] [Field LL'] [Algebra Qp LL] [Algebra Qp LL']
  [Algebra LL LL'] [IsScalarTower Qp LL LL'] [AddCommGroup BB] [Module Qp BB] {k : ℕ}
noncomputable def coefEquiv : LL' ⊗[LL] ((Fin k → LL) ⊗[Qp] BB) ≃ₗ[LL'] (Fin k → LL') ⊗[Qp] BB :=
  (AlgebraTensorModule.assoc Qp LL LL' LL' (Fin k → LL) BB).symm ≪≫ₗ
    AlgebraTensorModule.congr (piScalarRight LL LL' LL' (Fin k)) (LinearEquiv.refl Qp BB)
noncomputable def actT (A : Matrix (Fin k) (Fin k) LL) (β : BB →ₗ[Qp] BB) :
    (Fin k → LL) ⊗[Qp] BB →ₗ[LL] (Fin k → LL) ⊗[Qp] BB :=
  AlgebraTensorModule.map (Matrix.toLin' A) β
end Coef
end PI.CoefExt


