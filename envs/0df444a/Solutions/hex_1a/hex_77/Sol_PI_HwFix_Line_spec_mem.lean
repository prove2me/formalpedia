-- Prove2me | solution 1 for PI.HwFix.Line.spec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:21:53.66246+00:00
-- url     : https://prove2.me/submissions/a350a6bd-6d9b-4797-84e7-956d0caed7d9

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
import Theorems.hex_d3.hex_b4.Thm_PI_HwFix_Line_spec_ten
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
theorem _root_.solution (lam : ι → DomWeight n) (τ : ι) (y : ι × Fin n × Fin n → ℂ) (v : VV ℂ lam) :
    spec τ y v.1 ∈ nablaSq ℂ n (lam τ) := by
  have : VV ℂ lam ≤ (nablaSq ℂ n (lam τ)).comap (spec τ y).toLinearMap := by
    unfold VV Formalism.GradedWeylDivisibility.tensorLat
    rw [Submodule.span_le]
    rintro P ⟨F, hF, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply]
    change spec τ y (ten F) ∈ _
    obtain ⟨c, hc⟩ := spec_ten τ y F
    rw [hc]
    exact Submodule.smul_mem _ _ (hF τ)
  exact this v.2
end PI.HwFix.Line
