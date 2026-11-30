-- Prove2me | Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:00:19.149242+00:00
-- url     : https://prove2.me/theorems/80c5b893-793d-5b85-b74d-525bd1536d96
-- title:
--   Curve Filt
-- statement:
--   Definitions and structural lemmas for Curve Filt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
section Devissage
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end Devissage
section Lex
def lexDeg : (K → ℕ) →+ Lex (Fin (Fintype.card K) → ℕ) where
  toFun a := toLex fun i => a ((Fintype.equivFin K).symm i)
  map_zero' := rfl
  map_add' _ _ := rfl
instance lexDecEq : DecidableEq (Lex (Fin (Fintype.card K) → ℕ)) := LinearOrder.toDecidableEq
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end Lex
section Len
variable {R : Type*} [CommRing R]
def colonMul (I : Ideal R) (g : R) : (R ⧸ I.colon {g}) →ₗ[R] (R ⧸ I) :=
  Submodule.mapQ _ _ (LinearMap.mulLeft R g) fun x hx => by
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
    show g * x ∈ I
    rw [mul_comm]
    exact hx
end Len
end ReciprocityTheory.ChartRestriction.G.AI.I1


