-- Prove2me | Definitions.hex_bf.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsMore
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsMore
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T11:36:14.564153+00:00
-- url     : https://prove2.me/theorems/bfb821d1-bb1a-5694-abe8-ef1253bee1d0
-- title:
--   Imports More
-- statement:
--   Definitions and structural lemmas for Imports More, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ImportsMore.lean

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
def UnitaryIsotropicRank.Statement : Prop :=
  ∀ {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
    (A : HermDatum Em Ψ N j) (I : Submodule (𝓞 Em) (Fin N → Em)), A.IsIso I →
      ∀ (ρ : ℕ) (v : Fin ρ → Fin N → Em), IsNzFamily I ρ v → ρ ≤ N - j
end GroundTheory.Heights₂.Heights.NineStatements


