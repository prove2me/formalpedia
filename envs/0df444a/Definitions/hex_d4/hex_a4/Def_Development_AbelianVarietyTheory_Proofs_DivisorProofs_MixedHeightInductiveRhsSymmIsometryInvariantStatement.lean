-- Prove2me | Definitions.hex_d4.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightInductiveRhsSymmIsometryInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightInductiveRhsSymmIsometryInvariantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:46:47.926484+00:00
-- url     : https://prove2.me/theorems/d4a4323a-f9ab-5991-b193-b42e511d8c6a
-- title:
--   Mixed Height Inductive Rhs Symm Isometry Invariant Statement
-- statement:
--   Definitions and structural lemmas for Mixed Height Inductive Rhs Symm Isometry Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedHeightInductiveRhsSymmIsometryInvariantStatement.lean

import Mathlib
import Definitions.hex_da.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightInductiveRhsSymmIsometryInvariant
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt


