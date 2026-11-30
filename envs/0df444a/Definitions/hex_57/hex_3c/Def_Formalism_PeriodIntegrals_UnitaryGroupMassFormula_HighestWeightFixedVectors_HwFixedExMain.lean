-- Prove2me | Definitions.hex_57.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_HwFixedExMain
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_HwFixedExMain
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:31:43.128086+00:00
-- url     : https://prove2.me/theorems/573c6484-0986-4c69-bac1-1b4c540a5751
-- title:
--   Hw Fixed Ex Main
-- statement:
--   Definitions and structural lemmas for Hw Fixed Ex Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/HwFixedExMain.lean

import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
namespace PI.HwFix.UnitaryGroupMassFormula
def wt (ι : Type) (n : ℕ) : ι × Fin n × Fin n → ℕ := fun v => n - (v.2.1 : ℕ)
def tor (n : ℕ) (s : ℂˣ) : GL (Fin n) ℂ :=
  ⟨diagonal (fun a => ((s ^ (n - (a : ℕ)) : ℂˣ) : ℂ)), diagonal (fun a => (((s ^ (n - (a : ℕ)))⁻¹ : ℂˣ) : ℂ)),
    by rw [diagonal_mul_diagonal]; simp, by rw [diagonal_mul_diagonal]; simp⟩
end PI.HwFix.UnitaryGroupMassFormula


