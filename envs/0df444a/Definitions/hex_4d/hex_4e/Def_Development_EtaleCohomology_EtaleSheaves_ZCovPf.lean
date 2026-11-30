-- Prove2me | Definitions.hex_4d.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_ZCovPf
-- name    : Development_EtaleCohomology_EtaleSheaves_ZCovPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:14.640219+00:00
-- url     : https://prove2.me/theorems/4d4e1732-dcc8-50d3-b972-150a8a880891
-- title:
--   ZCov Pf
-- statement:
--   Definitions and structural lemmas for ZCov Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZCovPf.lean

import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.LineHighPf
namespace LateralTheory.E.ZCovPf
set_option linter.style.haveILetI false
attribute [local instance] MvPolynomial.gradedAlgebra
def D (i : Fin 2) : P1.Opens := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ) (MvPolynomial.X i)
end LateralTheory.E.ZCovPf


