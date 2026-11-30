-- Prove2me | Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T14:29:37.108221+00:00
-- url     : https://prove2.me/theorems/aaa3b51e-c201-5cb8-9a5f-d707bdd21cde
-- title:
--   Casimir Bound Of Inputs
-- statement:
--   Definitions and structural lemmas for Casimir Bound Of Inputs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealInnerProducts/CasimirBoundOfInputs.lean

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
namespace PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace CasimirBoundOperators
section Comm
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
end Comm
section Ops
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
def uOp (Ω : Module.End ℂ M) (κ : ℝ) : Module.End ℂ M := (κ : ℂ) • LinearMap.id - Ω
def bOp (Ω : Module.End ℂ M) (κ R : ℝ) : Module.End ℂ M :=
  LinearMap.id + (((R ^ 2)⁻¹ : ℝ) : ℂ) • (uOp Ω κ * uOp Ω κ)
variable {Ω : Module.End ℂ M}
end Ops
section Group
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end Group
end CasimirBoundOperators
end PositivityTheory.RgHe3


