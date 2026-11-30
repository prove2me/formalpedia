-- Prove2me | Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsClosedPointGenericFibre
-- name    : GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsClosedPointGenericFibre
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:29:21.064813+00:00
-- url     : https://prove2.me/theorems/da67e66f-e99b-43c9-99bb-71d425d687be
-- title:
--   Statements Closed Point Generic Fibre
-- statement:
--   Definitions and structural lemmas for Statements Closed Point Generic Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LocalDensities/StatementsClosedPointGenericFibre.lean

import Mathlib
import Definitions.hex_56.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsIntegralPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FourB
open IsDedekindDomain NumberField
noncomputable section
def ClosedPointOfGenericFibre.Hyp (R : Type) [CommRing R] (M : Ideal R) (g : R) : Prop :=
  M.IsMaximal ∧ g ≠ 0
def ClosedPointOfGenericFibre.Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (R : Type) [CommRing R] [IsDomain R] [Algebra (𝓞 F) R]
    [Module.Flat (𝓞 F) R] [Algebra.FiniteType (𝓞 F) R] (M : Ideal R) (g : R),
    ClosedPointOfGenericFibre.Hyp R M g →
    ∃ Q : Ideal R, Q.IsPrime ∧ Q ≤ M ∧ Q.comap (algebraMap (𝓞 F) R) = ⊥ ∧ g ∉ Q ∧
      Algebra.IsAlgebraic (𝓞 F) (R ⧸ Q)
def ClosedPointOfGenericFibre.exampleIdeal : Ideal (Polynomial (𝓞 ℚ)) :=
  RingHom.ker ((Ideal.Quotient.mk placeTwo.asIdeal).comp (Polynomial.evalRingHom 0))
end
end GroundTheory.Heights₂.Heights.FourB


