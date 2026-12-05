-- Prove2me | solution 1 for GlobalTheory.SplitTorus.comm_J
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:07:56.842395+00:00
-- url     : https://prove2.me/submissions/a24b4678-6509-4591-84cf-045e46cce1ad

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_cd.hex_6e.Thm_GlobalTheory_SplitTorus_act
import Theorems.hex_09.hex_98.Thm_GlobalTheory_SplitTorus_bJ_twist
import Theorems.hex_78.hex_a7.Thm_GlobalTheory_SplitTorus_bJ_twist2
import Theorems.hex_02.hex_49.Thm_GlobalTheory_SplitTorus_c_real
import Theorems.hex_23.hex_14.Thm_GlobalTheory_SplitTorus_jm_jm_mulVec
import Theorems.hex_a2.hex_7d.Thm_GlobalTheory_SplitTorus_mat_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
variable {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) {p q : Fin n} (hpq : p ≠ q)
    (hG : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0)
include hP hpq hG
theorem solution {c : ℂ} (hc : P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)))
    (d : Fin n → ℂ) (l : ℂ) (hdp : d p = l) (hdq : d q = l) (hd : ∀ a, a ≠ p → a ≠ q → d a = 1) :
    (P * diagonal d * P⁻¹) * Jm ε = Jm ε * (P * diagonal d * P⁻¹) := by
  have hcr := c_real hP hpq hG hc
  refine mat_ext fun y => ?_
  have e1 : ((P * diagonal d * P⁻¹) * Jm ε) *ᵥ y = (P * diagonal d * P⁻¹) *ᵥ (Jm ε *ᵥ y) := by
    rw [mulVec_mulVec]
  have e2 : (Jm ε * (P * diagonal d * P⁻¹)) *ᵥ y = Jm ε *ᵥ ((P * diagonal d * P⁻¹) *ᵥ y) := by
    rw [mulVec_mulVec]
  rw [e1, e2, act hP hpq hG d hd, act hP hpq hG d hd, hdp, hdq, hc,
    bJ_twist, bJ_twist2, hcr]
  simp only [mulVec_add, mulVec_smul, jm_jm_mulVec]
  module
