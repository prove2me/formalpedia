-- Prove2me | Definitions.hex_6f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraEstimateForRegularity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraEstimateForRegularity
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:52:37.410336+00:00
-- url     : https://prove2.me/theorems/6fd375d4-33a6-466d-93bd-a54a1c31c0f1
-- title:
--   Algebra Estimate For Regularity
-- statement:
--   Definitions and structural lemmas for Algebra Estimate For Regularity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.SkewWords
variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι]
  (X : ι → Module.End ℂ V)
def wd (w : List ι) : Module.End ℂ V := (w.map X).prod
def lap : Module.End ℂ V := -∑ i, X i * X i
def bsum (m : ℕ) (u : V) : ℝ := ∑ v : List.Vector ι m, ‖wd X v.1 u‖
def qsum (m : ℕ) (u : V) : ℝ := ∑ j ∈ range (m + 1), ‖(lap X ^ j) u‖
def wspan (m : ℕ) : Submodule ℂ (Module.End ℂ V) :=
  Submodule.span ℂ {T | ∃ w : List ι, w.length = m ∧ T = wd X w}
end GlobalTheory.CompanionTheory.SkewWords


