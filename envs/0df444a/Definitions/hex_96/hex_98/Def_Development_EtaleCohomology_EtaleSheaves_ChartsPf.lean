-- Prove2me | Definitions.hex_96.hex_98.Def_Development_EtaleCohomology_EtaleSheaves_ChartsPf
-- name    : Development_EtaleCohomology_EtaleSheaves_ChartsPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:49:19.947604+00:00
-- url     : https://prove2.me/theorems/9698bc05-4683-4db3-85c4-82bc63e28763
-- title:
--   Charts Pf
-- statement:
--   Definitions and structural lemmas for Charts Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsPf.lean

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
namespace LateralTheory.E.ChartsPf
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev D (i : Fin 2) : P1.Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ) (MvPolynomial.X i)
end LateralTheory.E.ChartsPf


