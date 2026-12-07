-- Prove2me | Definitions.hex_ac.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_growthAd
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_growthAd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:48.133637+00:00
-- url     : https://prove2.me/theorems/ac5a814b-93b5-56ba-ac61-1ef6f88fbd3d
-- title:
--   growth Ad
-- statement:
--   Definitions and structural lemmas for growth Ad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/growthAd.lean

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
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
namespace Ad3.K.GA.Gr
open Ad3.GA.Gr
variable {K : Type} [Field K] [NumberField K]
set_option linter.unusedSectionVars false
def fv (v : PlK K) : K →+* Kv K v := (finEval v).comp (algebraMap K 𝔸[K])
def fw (w : InfinitePlace K) : K →+* w.Completion := (infEval w).comp (algebraMap K 𝔸[K])
def xq (γ : GL (Fin 2) K) : Fin 3 → K :=
  ![(γ : Matrix (Fin 2) (Fin 2) K) 1 1, -(γ : Matrix (Fin 2) (Fin 2) K) 1 0, 0]
def Dv (Bd : PlK K → ℝ) (g : G3K K) (v : PlK K) : ℝ := locHeight (finAt v g) ^ 18 * Bd v ^ 3
end Ad3.K.GA.Gr


