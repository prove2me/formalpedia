-- Prove2me | Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
-- name    : GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T21:57:29.115374+00:00
-- url     : https://prove2.me/theorems/f227d8a0-ecbd-5cbb-a8ad-5c12c0c91a86
-- title:
--   Arch Polar
-- statement:
--   Definitions and structural lemmas for Arch Polar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchPolar.lean

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_6d.hex_51.Def_GroundTheory_AutomorphicForms_RealGroupsPolar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
def archMatOfComps (Yr : {w : InfinitePlace K // IsReal w} → Matrix (Fin n) (Fin n) ℝ)
    (Yc : {w : InfinitePlace K // IsComplex w} → Matrix (Fin n) (Fin n) ℂ) : ArchMatrix K n :=
  show Matrix (Fin n) (Fin n) (mixedSpace K) from
    Matrix.of fun i j => ((fun v => Yr v i j), (fun v => Yc v i j))
end AutomorphicForm
end
end GroundTheory.Automorphic


