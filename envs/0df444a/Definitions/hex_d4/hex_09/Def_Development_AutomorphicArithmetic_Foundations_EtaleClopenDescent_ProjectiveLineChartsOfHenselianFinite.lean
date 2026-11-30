-- Prove2me | Definitions.hex_d4.hex_09.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ProjectiveLineChartsOfHenselianFinite
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ProjectiveLineChartsOfHenselianFinite
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:25:35.52225+00:00
-- url     : https://prove2.me/theorems/d40994e3-cc55-53f8-8326-c4c536d7d6f1
-- title:
--   Projective Line Charts Of Henselian Finite
-- statement:
--   Definitions and structural lemmas for Projective Line Charts Of Henselian Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ProjectiveLineChartsOfHenselianFinite.lean

import Mathlib
import Definitions.hex_60.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_ProjectiveLineTwoAffineChartsPolynomialGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization
namespace UpperTheory.Cb.ChartsOfProjectiveLine
section General
variable {σ : Type*} {R : Type} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
end General
section Line
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev G : ℕ → Submodule ℤ (MvPolynomial (Fin 2) ℤ) := homogeneousSubmodule (Fin 2) ℤ
theorem X_mem (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℤ) ∈ G 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X ℤ i)
end Line
end UpperTheory.Cb.ChartsOfProjectiveLine


