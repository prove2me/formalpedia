-- Prove2me | Definitions.hex_1e.hex_d1.Def_Development_EtaleCohomology_EtaleSheaves_LineExPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LineExPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:55:34.291243+00:00
-- url     : https://prove2.me/theorems/1ed1cd12-1b1f-5a8b-8edd-687d475d4602
-- title:
--   Line Ex Pf
-- statement:
--   Definitions and structural lemmas for Line Ex Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineExPf.lean

import Definitions.hex_a3.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_ChowLCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
namespace LateralTheory.E.LineExPf
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℤ
instance ft : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin 2) ℤ) :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℤ (𝒜 0) (MvPolynomial (Fin 2) ℤ)
end LateralTheory.E.LineExPf
end


