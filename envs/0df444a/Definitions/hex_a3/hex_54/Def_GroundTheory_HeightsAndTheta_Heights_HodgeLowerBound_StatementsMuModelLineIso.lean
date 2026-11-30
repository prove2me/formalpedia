-- Prove2me | Definitions.hex_a3.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelLineIso
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelLineIso
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:56:08.538008+00:00
-- url     : https://prove2.me/theorems/a354764d-b170-54bc-b71a-975d76f9f08b
-- title:
--   Statements Mu Model Line Iso
-- statement:
--   Definitions and structural lemmas for Statements Mu Model Line Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsMuModelLineIso.lean

import Mathlib
import Definitions.hex_e8.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_IsHodgeFibrePt
import Definitions.hex_0c.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_FlagLine
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_02.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.HilbertSamuel
def MuModelLineIso.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentDataHodge II Ψ K ι Ω E) (P : PlueckerData D)
    (H : HodgeData D.toComponentData), (∀ τ, H.F τ = D.F τ) →
    genDeg (PXmu P) D.toComponentData.n (muDeg D) =
      genDeg (PXmu P) D.toComponentData.n (Sum.elim H.aMu (0 : Ψ ⊕ Ψ → ℤ))
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree


