-- Prove2me | solution 1 for GlobalTheory.AlmostEt.LevDer.sqEv_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:42:13.784689+00:00
-- url     : https://prove2.me/submissions/e3a13a85-1bfe-4718-84f1-827e80611f0d

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjectiveStatement
import Definitions.hex_7c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribed
import Theorems.hex_f3.hex_b6.Thm_GlobalTheory_AlmostEt_LevDer_sq_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
variable {A S M : Type} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
  [Module Sᵐᵒᵖ M] [IsCentralScalar S M]
namespace GlobalTheory.AlmostEt.LevDer
theorem _root_.solution (z q : S) (μ ν : M) (g : Polynomial A) :
    sqEv z q μ ν (C g) = inl (eval₂ (algebraMap A S) z g) +
      inr (eval₂ (algebraMap A S) z (derivative g) • μ) := by
  simp only [sqEv, coe_eval₂RingHom, eval₂_C]
  rw [eval₂_eq_eval_map, eval_add_of_sq_eq_zero _ _ _ (sq_inr μ), derivative_map,
    ← eval₂_eq_eval_map, ← eval₂_eq_eval_map]
  rw [show (inl z : TrivSqZeroExt S M) = inlHom S M z from rfl, ← hom_eval₂, ← hom_eval₂,
    inlHom_apply, inlHom_apply, inl_mul_inr]
end GlobalTheory.AlmostEt.LevDer
