-- Prove2me | Definitions.hex_5e.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PMonomialBasis
-- name    : GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PMonomialBasis
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T02:32:47.68743+00:00
-- url     : https://prove2.me/theorems/5e7df4ed-e442-5718-80b7-735ddba7187b
-- title:
--   PMonomial Basis
-- statement:
--   Definitions and structural lemmas for PMonomial Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PMonomialBasis.lean

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open AlgebraicGeometry GroundTheory.Arith.SchemeCoh
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace SectionsLatticeFS
open ProjScheme
def monomialBasisGrading (A : Type u) [CommRing A] (N n : ℕ) :
    Module.Basis {a : Fin (N + 1) →₀ ℕ // a.degree = n} A (ProjSpace.grading A N n) :=
  (MvPolynomial.basisRestrictSupport A {a : Fin (N + 1) →₀ ℕ | a.degree = n}).map
    (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (σ := Fin (N + 1)) (R := A) n).symm)
end SectionsLatticeFS
end
end GroundTheory.Heights₂.Heights


