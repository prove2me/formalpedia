-- Prove2me | Definitions.hex_28.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GramMatrices_StatementsGramAtPosDef
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GramMatrices_StatementsGramAtPosDef
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:53:25.222118+00:00
-- url     : https://prove2.me/theorems/28d7b795-c2d7-5c06-81fa-46846ae81902
-- title:
--   Statements Gram At Pos Def
-- statement:
--   Definitions and structural lemmas for Statements Gram At Pos Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/GramMatrices/StatementsGramAtPosDef.lean

import Mathlib
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_ef.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_MuLine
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Matrix ComplexOrder
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
def GramAtPosDef.Statement (D : ComponentData II Ψ K ι Ω E) : Prop :=
  ∀ (τ : Ψ) (z : (Σ k, ι k) → ℂ) (c : (k : K) → ι k) (f : Ω) (bfr : Fin D.N → E τ),
    z ∈ D.Xo → IsFrameOver D.y (D.W τ) c f bfr → InFrameDomain D.y c f z → (gramAt (D.h τ) bfr z).PosDef
namespace DefinitionOfMu.LineEx
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line IndefiniteRowSideFullHecke.LowerBoundFree IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag
end DefinitionOfMu.LineEx
end GroundTheory.Heights₂.Heights.LowerBoundFree


