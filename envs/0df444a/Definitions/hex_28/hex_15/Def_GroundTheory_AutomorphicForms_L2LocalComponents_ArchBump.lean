-- Prove2me | Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
-- name    : GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T16:27:49.313812+00:00
-- url     : https://prove2.me/theorems/281539f5-e0a9-598b-b05c-6404b704a336
-- title:
--   Arch Bump
-- statement:
--   Definitions and structural lemmas for Arch Bump, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix MeasureTheory Topology Filter
open scoped NumberField.AdeleRing ContDiff Manifold
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
section Unitary
variable {n : ℕ}
end Unitary
section Frob
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
def frobSq (M : Matrix (Fin n) (Fin n) 𝕜) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2
end Frob
namespace AutomorphicForm
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
def archQuad (X : ArchMatrix K n) : ℝ :=
  ∑ v : {w : InfinitePlace K // IsReal w}, frobSq (realCompM v X) +
    ∑ v : {w : InfinitePlace K // IsComplex w}, frobSq (complexCompM v X)
def entryReal (i j : Fin n) (v : {w : InfinitePlace K // IsReal w}) : ArchMatrix K n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => (mat X i j).1 v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
def entryComplex (i j : Fin n) (v : {w : InfinitePlace K // IsComplex w}) :
    ArchMatrix K n →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => (mat X i j).2 v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
abbrev archVal (a : archGroup K n) : ArchMatrix K n := ((a : (ArchMatrix K n)ˣ) : ArchMatrix K n)
end AutomorphicForm
end
end GroundTheory.Automorphic


