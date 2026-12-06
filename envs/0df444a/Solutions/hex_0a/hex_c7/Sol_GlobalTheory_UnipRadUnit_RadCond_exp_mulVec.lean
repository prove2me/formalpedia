-- Prove2me | solution 1 for GlobalTheory.UnipRadUnit.RadCond.exp_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:36:12.470474+00:00
-- url     : https://prove2.me/submissions/1e23280f-69d9-4b4b-b567-4b5d5a697112

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairInFirstFlagSpace
import Theorems.hex_46.hex_a2.Thm_GlobalTheory_UnipRadUnit_RadCond_pow_three
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.UnipRadUnit
variable {n : ℕ}
theorem solution {ε : Fin n → Bool} {e : Fin n → ℂ} {Y : Matrix (Fin n) (Fin n) ℂ}
    (h : RadCond ε e Y) (y : Fin n → ℂ) (hy : star e ⬝ᵥ (Jm ε *ᵥ y) = 0) :
    NormedSpace.exp Y *ᵥ y = y + Y *ᵥ y := by
  have h3 := h.pow_three
  have hexp : NormedSpace.exp Y = ∑ k ∈ Finset.range 3, ((k.factorial : ℂ)⁻¹) • Y ^ k := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    refine tsum_eq_sum fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    rw [← Nat.add_sub_cancel' hk, pow_add, h3, zero_mul, smul_zero]
  obtain ⟨c, hc⟩ := h.2.1 y hy
  have h2 : Y *ᵥ (Y *ᵥ y) = 0 := by rw [hc, mulVec_smul, h.1, smul_zero]
  rw [hexp]
  simp [Finset.sum_range_succ, add_mulVec, Matrix.smul_mulVec, pow_two, ← mulVec_mulVec, h2]
