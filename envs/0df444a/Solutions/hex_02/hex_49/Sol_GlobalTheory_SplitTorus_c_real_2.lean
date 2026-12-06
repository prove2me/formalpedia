-- Prove2me | solution 2 for GlobalTheory.SplitTorus.c_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T23:25:51.904473+00:00
-- url     : https://prove2.me/submissions/70512d82-f423-4a2e-b7c5-813bc2ec905a

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_4e.hex_9f.Thm_GlobalTheory_SplitTorus_bJ_smul_left
import Theorems.hex_55.hex_e0.Thm_GlobalTheory_SplitTorus_bJ_smul_right
import Theorems.hex_9e.hex_dd.Thm_GlobalTheory_SplitTorus_bJ_swap
import Theorems.hex_ca.hex_8e.Thm_GlobalTheory_SplitTorus_bJ_pq
import Theorems.hex_09.hex_c3.Thm_GlobalTheory_SplitTorus_bJ_qp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
namespace GlobalTheory.SplitTorus
theorem _root_.solution {c : ℂ} (hc : P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1))) : star c = c := by
  have h1 := bJ_pq hP hpq hG
  have h2 := bJ_qp hP hpq hG
  rw [hc, bJ_smul_right] at h1
  rw [hc, bJ_smul_left, bJ_swap] at h2
  have hs : bJ ε (P *ᵥ Pi.single p 1) (Jm ε *ᵥ (P *ᵥ Pi.single p 1)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ hs (h2.trans h1.symm)
end GlobalTheory.SplitTorus
