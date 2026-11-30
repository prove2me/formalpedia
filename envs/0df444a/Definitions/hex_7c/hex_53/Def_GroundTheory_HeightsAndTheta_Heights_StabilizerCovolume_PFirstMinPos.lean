-- Prove2me | Definitions.hex_7c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PFirstMinPos
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PFirstMinPos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:36:47.855068+00:00
-- url     : https://prove2.me/theorems/7c53ca31-6f4f-5079-aeaa-27195b694cb8
-- title:
--   PFirst Min Pos
-- statement:
--   Definitions and structural lemmas for PFirst Min Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PFirstMinPos.lean

import Mathlib
import Definitions.hex_6e.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StatementsMeanLogPlus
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
namespace FirstMinPos
section Lemmas
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
end Lemmas
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
end FirstMinPos
end GroundTheory.Heights₂.Heights.NineStatements


