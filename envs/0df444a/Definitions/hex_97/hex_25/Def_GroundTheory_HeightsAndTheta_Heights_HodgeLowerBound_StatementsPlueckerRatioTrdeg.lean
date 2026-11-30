-- Prove2me | Definitions.hex_97.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerRatioTrdeg
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerRatioTrdeg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T08:24:42.449899+00:00
-- url     : https://prove2.me/theorems/9725bb34-a15c-4fea-bc44-48710741891a
-- title:
--   Statements Pluecker Ratio Trdeg
-- statement:
--   Definitions and structural lemmas for Statements Pluecker Ratio Trdeg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsPlueckerRatioTrdeg.lean

import Mathlib
import Definitions.hex_83.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerArith
import Definitions.hex_03.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassHeight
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
def PlueckerRatioTrdeg.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (Pl : PlueckerData D)
    (c : ∀ k, Pl.ιY k), (∀ k, Pl.yY ⟨k, c k⟩ ≠ 0) →
    Algebra.trdeg ℤ (Subfield.closure (coneRatios Pl.yY c)) = ((D.n + D.flagDim : ℕ) : Cardinal)
end GroundTheory.Heights₂.Heights.LowerBoundFree


