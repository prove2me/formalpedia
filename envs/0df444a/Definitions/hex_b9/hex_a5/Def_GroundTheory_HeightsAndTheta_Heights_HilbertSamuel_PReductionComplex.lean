-- Prove2me | Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:11:07.533375+00:00
-- url     : https://prove2.me/theorems/b9a5a88b-1f6e-5f2e-99c6-b2f370e9fdd8
-- title:
--   PReduction Complex
-- statement:
--   Definitions and structural lemmas for PReduction Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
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
namespace FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
section Grading
variable {R : Type} [CommRing R]
open Classical in

def blockWt : (Σ k, ι k) → (K → ℕ) := fun q k => if q.1 = k then 1 else 0
end Grading
section Lift
variable (p : ℕ)
def liftPoly (F : MRingOver (ZMod p) ι) : MRingOver ℤ ι :=
  ∑ d ∈ F.support, monomial d ((coeff d F).val : ℤ)
end Lift
section Reduction
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
end Reduction
section Kernel
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
def ZeroOrHomog (c : K → ℤ) (F : MRingOver ℤ ι) : Prop :=
  F = 0 ∨ ((∀ k, 0 ≤ c k) ∧ IsMultiHomog F fun k => (c k).toNat)
variable {y p}
variable (y)
variable (p)
end Kernel
section Complex
variable [LinearOrder K] [∀ k, LinearOrder (ι k)] (y : (Σ k, ι k) → Ω) (p : ℕ)
end Complex
end FibreReduction
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


