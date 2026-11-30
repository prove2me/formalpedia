-- Prove2me | solution 1 for GlobalTheory.Harm.exists_covecAct_eq_and_vecAct_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:31:39.608021+00:00
-- url     : https://prove2.me/submissions/b09b7d0e-6e6a-44a8-8889-3fb90e507ffd

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_6b.hex_40.Thm_GlobalTheory_Harm_exists_linearEquiv_comp_eq_and_apply_eq
import Theorems.hex_15.hex_42.Thm_GlobalTheory_Harm_surjective_mulVecLin_of
import Theorems.hex_8b.hex_a5.Thm_GlobalTheory_Harm_covecAct_dotProduct_vecAct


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
variable {K : Type*} [Field K] {κ ι ι' : Type*} [Fintype κ]
variable [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution {ε ε' : ι → κ → K} {φ φ' : ι' → κ → K}
    (hε : LinearIndependent K ε) (hε' : LinearIndependent K ε')
    (hφ : LinearIndependent K φ) (hφ' : LinearIndependent K φ')
    (h : ∀ a b, ε a ⬝ᵥ φ b = 0) (h' : ∀ a b, ε' a ⬝ᵥ φ' b = 0) :
    ∃ g : GL κ K, (∀ a, covecAct g (ε a) = ε' a) ∧ ∀ b, vecAct g (φ b) = φ' b := by
  have : Finite ι := hε.finite
  obtain ⟨e, he, he'⟩ := exists_linearEquiv_comp_eq_and_apply_eq (surjective_mulVecLin_of hε)
    (surjective_mulVecLin_of hε') hφ hφ' (fun b => funext fun a => h a b)
    (fun b => funext fun a => h' a b)
  let g : GL κ K := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hg (x) : vecAct g x = e x := by
    simp only [g, vecAct, Matrix.GeneralLinearGroup.toLin]
    exact LinearMap.toMatrix'_mulVec e.toLinearMap x
  refine ⟨g, fun a => ?_, fun b => by rw [hg, he']⟩
  refine dotProduct_eq _ _ fun y => ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← hg, covecAct_dotProduct_vecAct, hg]
  exact (congrFun (he x) a).symm
end GlobalTheory.Harm
