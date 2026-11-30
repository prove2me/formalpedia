-- Prove2me | solution 1 for GlobalTheory.AlmostEt.LevDer.fst_sqEv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:55:00.320102+00:00
-- url     : https://prove2.me/submissions/f630de4b-66f0-437b-b191-c9c7a2683f68

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjectiveStatement
import Definitions.hex_7c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribed
import Theorems.hex_11.hex_f6.Thm_GlobalTheory_AlmostEt_LevDer_sqEv_C
import Theorems.hex_ae.hex_2e.Thm_GlobalTheory_AlmostEt_LevDer_sqEv_X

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
theorem _root_.solution (z q : S) (μ ν : M) (f : Polynomial (Polynomial A)) :
    (sqEv z q μ ν f).fst = ev2 z q f := by
  have : (fstHom S S M).toRingHom.comp (sqEv z q μ ν) = ev2 (A := A) z q := by
    apply Polynomial.ringHom_ext
    · intro g
      simp [sqEv_C, ev2]
    · simp [sqEv_X, ev2]
  exact congrArg (fun φ => φ f) this
end GlobalTheory.AlmostEt.LevDer
