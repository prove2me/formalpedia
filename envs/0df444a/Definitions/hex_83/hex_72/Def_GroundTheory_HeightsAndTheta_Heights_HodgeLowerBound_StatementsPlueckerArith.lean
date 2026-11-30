-- Prove2me | Definitions.hex_83.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerArith
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerArith
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:09:28.996354+00:00
-- url     : https://prove2.me/theorems/83721b71-52d3-4520-9683-d42e5c243f6f
-- title:
--   Statements Pluecker Arith
-- statement:
--   Definitions and structural lemmas for Statements Pluecker Arith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsPlueckerArith.lean

import Mathlib
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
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
def ComponentData.flagDim {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) : ℕ :=
  Fintype.card Ψ * (D.N * (D.N - 1) / 2)
def PlueckerArith.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (Pl : PlueckerData D),
    IsArithVar Pl.PY (D.n + 1 + D.flagDim)
end GroundTheory.Heights₂.Heights.LowerBoundFree


