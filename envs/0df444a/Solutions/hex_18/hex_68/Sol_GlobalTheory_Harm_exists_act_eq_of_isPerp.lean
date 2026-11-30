-- Prove2me | solution 1 for GlobalTheory.Harm.exists_act_eq_of_isPerp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:00:46.101294+00:00
-- url     : https://prove2.me/submissions/abc5f864-3ba5-463a-9180-25619d8ef091

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_2f.hex_29.Thm_GlobalTheory_Harm_exists_covecAct_eq_and_vecAct_eq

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
omit [Fintype T]
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype κ] [DecidableEq κ] {ε ε' : T → Fin p → κ → K}
    {φ φ' : T → Fin q → κ → K}
    (hε : ∀ t, LinearIndependent K (ε t)) (hε' : ∀ t, LinearIndependent K (ε' t))
    (hφ : ∀ t, LinearIndependent K (φ t)) (hφ' : ∀ t, LinearIndependent K (φ' t))
    (h : IsPerp ε φ) (h' : IsPerp ε' φ') :
    ∃ g : T → GL κ K, (∀ t a, covecAct (g t) (ε t a) = ε' t a) ∧
      ∀ t b, vecAct (g t) (φ t b) = φ' t b := by
  choose g hg hg' using fun t =>
    exists_covecAct_eq_and_vecAct_eq (hε t) (hε' t) (hφ t) (hφ' t) (h t) (h' t)
  exact ⟨g, hg, hg'⟩
end GlobalTheory.Harm
