-- Prove2me | solution 1 for GlobalTheory.Harm.range_colAct_basePoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:00:38.784527+00:00
-- url     : https://prove2.me/submissions/f741d7d9-07a1-4f60-b518-411f3951a883

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_11.hex_8e.Thm_GlobalTheory_Harm_exists_colAct_basePoly_eq
import Theorems.hex_46.hex_91.Thm_GlobalTheory_Harm_linearIndependent_covecAct
import Theorems.hex_d5.hex_1d.Thm_GlobalTheory_Harm_linearIndependent_vecAct
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_01.hex_16.Thm_GlobalTheory_Harm_colAct_minorProd
import Theorems.hex_c6.hex_54.Thm_GlobalTheory_Harm_isPerp_base
import Theorems.hex_eb.hex_cc.Thm_GlobalTheory_Harm_linearIndependent_baseCovec
import Theorems.hex_77.hex_95.Thm_GlobalTheory_Harm_linearIndependent_baseVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {T κ : Type*} [Fintype T] {p q n : ℕ}
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
namespace GlobalTheory.Harm
theorem _root_.solution :
    (Set.range fun g : T → GL (Fin n) K => colAct K T p q (Fin n) g (basePoly K h c c')) =
      {P | ∃ (ε : T → Fin p → Fin n → K) (φ : T → Fin q → Fin n → K),
        (∀ t, LinearIndependent K (ε t)) ∧ (∀ t, LinearIndependent K (φ t)) ∧ IsPerp ε φ ∧
        P = minorProd c c' ε φ} := by
  ext P
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, _, fun t => linearIndependent_covecAct (g t) (linearIndependent_baseCovec h),
      fun t => linearIndependent_vecAct (g t) (linearIndependent_baseVec h),
      (isPerp_base K T h).act g, colAct_minorProd g c c' _ _⟩
  · rintro ⟨ε, φ, h1, h2, h3, rfl⟩
    exact exists_colAct_basePoly_eq h c c' h1 h2 h3
end GlobalTheory.Harm
