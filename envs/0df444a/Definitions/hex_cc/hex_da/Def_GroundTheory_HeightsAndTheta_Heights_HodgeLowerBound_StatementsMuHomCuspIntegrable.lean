-- Prove2me | Definitions.hex_cc.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomCuspIntegrable
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomCuspIntegrable
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:15:22.852718+00:00
-- url     : https://prove2.me/theorems/ccda9716-41d8-5456-b85c-4d948bd3e6cc
-- title:
--   Statements Mu Hom Cusp Integrable
-- statement:
--   Definitions and structural lemmas for Statements Mu Hom Cusp Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsMuHomCuspIntegrable.lean

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
def MuHomCuspIntegrable.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt),
    IsPtsIntegrable (mCoordIdeal D.y) (fun (_ : Fin D.n) => phMu X.H) X.Cd.cuspWeight
end GroundTheory.Heights₂.Heights.LowerBoundFree


