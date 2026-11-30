-- Prove2me | Definitions.hex_6a.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSecM
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSecM
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:14:31.311249+00:00
-- url     : https://prove2.me/theorems/6a299e6f-4706-5ae9-8901-c0e054227d1d
-- title:
--   Statements Rel Sec M
-- statement:
--   Definitions and structural lemmas for Statements Rel Sec M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRelSecM.lean

import Mathlib
import Definitions.hex_a9.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelLatticeFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
section Objects
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]
def relSecM (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) (b : K → ℕ) : Submodule R Ω :=
  Submodule.span R ((fun μ : (Σ k, ι k) → ℕ => ∏ p, y p ^ μ p) '' {μ | ∀ k, ∑ i, μ ⟨k, i⟩ = b k})
end Objects
section Inhabitants
open ProjLine
end Inhabitants
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


