-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.psi_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:42:44.968159+00:00
-- url     : https://prove2.me/submissions/41bf6b2d-0859-4143-88b8-917da5b40a15

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_37.hex_a6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_gmul_divN
import Theorems.hex_9b.hex_6c.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_psi_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ)
variable {ψ : I.E ⊗[I.F] Af I.F → ℂ} (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y)
  (hint : ∀ x ∈ IntAf I.F I.E, ψ x = 1)
include hadd hint
namespace PI.UnitaryDimensionFormula.unitaryCongruence
theorem _root_.solution (hg : g ≠ 0) {c : I.E ⊗[I.F] Af I.F} (hc : c ∈ IntAf I.F I.E) : ‖ψ (divN I g c)‖ = 1 := by
  have h1 : ψ (divN I g c) ^ g = 1 := by
    rw [← psi_pow (I := I) (hadd := hadd) (hint := hint) (n := g) (a := divN I g c), gmul_divN I g hg]
    exact hint c hc
  have h2 : ‖ψ (divN I g c)‖ ^ g = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hg).mp h2
end PI.UnitaryDimensionFormula.unitaryCongruence
