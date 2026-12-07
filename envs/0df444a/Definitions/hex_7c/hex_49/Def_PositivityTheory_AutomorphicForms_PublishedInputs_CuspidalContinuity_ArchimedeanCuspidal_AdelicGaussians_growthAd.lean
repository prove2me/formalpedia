-- Prove2me | Definitions.hex_7c.hex_49.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_growthAd
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_growthAd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:30.987063+00:00
-- url     : https://prove2.me/theorems/7c491503-a7b2-5b12-9ffd-29ee31709539
-- title:
--   growth Ad
-- statement:
--   Definitions and structural lemmas for growth Ad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/growthAd.lean

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_39.hex_7c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_growthLoc
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
noncomputable section
namespace Ad3.GA.Gr
def fv (v : Pl) : ℚ →+* Qv v := (finEval v).comp (algebraMap ℚ 𝔸[ℚ])
def fw (w : InfinitePlace ℚ) : ℚ →+* w.Completion := (infEval w).comp (algebraMap ℚ 𝔸[ℚ])
def xq (γ : GL (Fin 2) ℚ) : Fin 3 → ℚ :=
  ![(γ : Matrix (Fin 2) (Fin 2) ℚ) 1 1, -(γ : Matrix (Fin 2) (Fin 2) ℚ) 1 0, 0]
def Dv (Bd : Pl → ℝ) (g : G3) (v : Pl) : ℝ := locHeight (finAt v g) ^ 18 * Bd v ^ 3
end Ad3.GA.Gr


