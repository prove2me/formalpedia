-- Prove2me | Definitions.hex_34.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StIsotropicRank
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StIsotropicRank
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:07.427592+00:00
-- url     : https://prove2.me/theorems/34e5088d-8321-52f4-844c-247514a63e44
-- title:
--   St Isotropic Rank
-- statement:
--   Definitions and structural lemmas for St Isotropic Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/StIsotropicRank.lean

import Mathlib
import Definitions.hex_ef.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HodgeLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open NumberField
open scoped Matrix
def IsotropicRank.Statement : Prop :=
  ∀ (Em : Type) [Field Em] [NumberField Em] [IsCMField Em] (Ψ : Type) [Fintype Ψ] (N j : ℕ)
    (A : HermDatum Em Ψ N j) (S : Set (Fin N → Em)),
      (∀ v ∈ S, ∀ w ∈ S, hermForm Em A.H v w = 0) → Module.finrank Em (Submodule.span Em S) ≤ N - j
end GroundTheory.Heights₂.Heights.NineStatements


