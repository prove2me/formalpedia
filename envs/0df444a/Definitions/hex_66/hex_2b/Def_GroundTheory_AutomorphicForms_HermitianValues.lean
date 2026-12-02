-- Prove2me | Definitions.hex_66.hex_2b.Def_GroundTheory_AutomorphicForms_HermitianValues
-- name    : GroundTheory_AutomorphicForms_HermitianValues
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T12:57:07.332237+00:00
-- url     : https://prove2.me/theorems/662b4c78-8174-5c46-b2fd-a7c20360317d
-- title:
--   Hermitian Values
-- statement:
--   Definitions and structural lemmas for Hermitian Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianValues.lean

import Mathlib
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
open NumberField IsDedekindDomain GroundTheory.Global NumberField.InfinitePlace.Completion
def Rep {F : Type*} [Field F] (d : F) {n : ℕ} (a : Fin n → F) (c : F) : Prop :=
  ∃ s : Fin n → F, (∀ i, SqNorm d (s i)) ∧ ∑ i, a i * s i = c
section Local
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
end Local
section Real
variable {K : Type*} [Field K] {w : InfinitePlace K}
end Real
section Global
universe u
variable {K : Type u} [Field K] [NumberField K]
end Global
end GroundTheory.Automorphic


