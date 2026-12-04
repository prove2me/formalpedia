-- Prove2me | Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDetHermitianSumZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDetHermitianSumZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:28.957487+00:00
-- url     : https://prove2.me/theorems/072f7f5b-d05a-56a5-9797-07706acf3db6
-- title:
--   Polynomial Det Hermitian Sum Zero
-- statement:
--   Definitions and structural lemmas for Polynomial Det Hermitian Sum Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDetHermitianSumZero.lean

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
set_option autoImplicit false
namespace GlobalTheory.FibreProj.DetPol
variable (α β : Type) [Fintype α] [Fintype β]
def DepOn (T : Finset β) (g : (α ⊕ β → ℤ) → ℂ) : Prop :=
  ∀ n n' : α ⊕ β → ℤ, (∀ a, n (Sum.inl a) = n' (Sum.inl a)) →
    (∀ b ∈ T, n (Sum.inr b) = n' (Sum.inr b)) → g n = g n'
def lowDeg (k : ℕ) : Submodule ℂ ((α ⊕ β → ℤ) → ℂ) :=
  Submodule.span ℂ {g | ∃ T : Finset β, T.card ≤ k ∧ DepOn α β T g}
variable {α β}
end GlobalTheory.FibreProj.DetPol
namespace GlobalTheory.FibreProj.DetPol
end GlobalTheory.FibreProj.DetPol


