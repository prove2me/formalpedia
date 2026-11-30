-- Prove2me | Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:25:18.878772+00:00
-- url     : https://prove2.me/theorems/192d09d9-6395-5953-8b73-d7bfdec83402
-- title:
--   PVert Factor Smooth
-- statement:
--   Definitions and structural lemmas for PVert Factor Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
namespace VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def mdeg (d : (Σ k, ι k) →₀ ℕ) : K →₀ ℕ := Finsupp.mapDomain Sigma.fst d
section Cone
variable {Ω : Type} [Field Ω]
open Classical in

def comp (u : MRing ι) (m : K →₀ ℕ) : MRing ι :=
  ∑ e ∈ u.support.filter (fun e => mdeg e = m), monomial e (coeff e u)
end Cone
section Component
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
end Component
end VertFactorSmooth
end GroundTheory.Heights₂.Heights.LowerBoundFree


