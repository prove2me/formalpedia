-- Prove2me | Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryZetaTermFunctionalEquationStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryZetaTermFunctionalEquationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:13.752611+00:00
-- url     : https://prove2.me/theorems/4bacb2b0-3f5c-5420-a6a2-935df08a1542
-- title:
--   Boundary Zeta Term Functional Equation Statement
-- statement:
--   Definitions and structural lemmas for Boundary Zeta Term Functional Equation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundaryZetaTermFunctionalEquationStatement.lean

import Mathlib
import Definitions.hex_a9.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryZetaTermFunctionalEquation
import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R


