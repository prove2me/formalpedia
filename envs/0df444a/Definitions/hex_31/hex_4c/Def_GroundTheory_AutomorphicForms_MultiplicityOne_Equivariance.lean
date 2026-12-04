-- Prove2me | Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
-- name    : GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:00:20.298904+00:00
-- url     : https://prove2.me/theorems/314c355e-bc03-5c25-b8e8-2b117e807a4b
-- title:
--   Equivariance
-- statement:
--   Definitions and structural lemmas for Equivariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean

import Mathlib
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace MultiplicityOne
open AutomorphicForm FourierWhittaker
section Columns
variable {n : ℕ} {R : Type*} [CommRing R]
def colShift {k j : ℕ} (hkj : k < j) (x : Fin k → R) (y : Fin j → R) : Fin j → R :=
  fun i => if h : i.val < k then y ⟨k, hkj⟩ * x ⟨i.val, h⟩ else 0
end Columns
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end MultiplicityOne
end
end GroundTheory.Automorphic


