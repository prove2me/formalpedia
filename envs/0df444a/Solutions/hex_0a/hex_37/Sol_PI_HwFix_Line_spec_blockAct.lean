-- Prove2me | solution 1 for PI.HwFix.Line.spec_blockAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:21:51.825514+00:00
-- url     : https://prove2.me/submissions/c8e1af5a-0c3e-4493-8136-3f25f0c3a2e9

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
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
open PI PI.HwFix PI.HwFix.Line
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace PI.HwFix.Line
theorem _root_.solution (τ : ι) (y : ι × Fin n × Fin n → ℂ) (G : ι → Matrix (Fin n) (Fin n) ℂ)
    (hG : ∀ σ, σ ≠ τ → G σ = 1) (P : Pol ℂ ι n) :
    spec τ y (Formalism.GradedWeylDivisibility.blockAct ℂ G P) = Formalism.GradedWeylDivisibility.rowAct ℂ (G τ) (spec τ y P) := by
  have h : (spec τ y).comp (Formalism.GradedWeylDivisibility.blockAct ℂ G) = (Formalism.GradedWeylDivisibility.rowAct ℂ (G τ)).comp (spec τ y) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨σ, a, s⟩
    by_cases hσ : σ = τ
    · subst hσ
      simp [spec, Formalism.GradedWeylDivisibility.blockAct, Formalism.GradedWeylDivisibility.rowAct, MvPolynomial.algebraMap_eq]
    · simp [spec, Formalism.GradedWeylDivisibility.blockAct, Formalism.GradedWeylDivisibility.rowAct, hσ, hG σ hσ, Matrix.one_apply, MvPolynomial.algebraMap_eq]
  exact congrArg (fun φ => φ P) h
end PI.HwFix.Line
