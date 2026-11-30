-- Prove2me | Definitions.hex_34.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumIteratedDerivHilbertEisensteinSplitLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumIteratedDerivHilbertEisensteinSplitLatticeStatement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:56:22.781194+00:00
-- url     : https://prove2.me/theorems/34345458-d962-4dcc-975b-72be1e5c3b94
-- title:
--   Has Sum Iterated Deriv Hilbert Eisenstein Split Lattice Statement
-- statement:
--   Definitions and structural lemmas for Has Sum Iterated Deriv Hilbert Eisenstein Split Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumIteratedDerivHilbertEisensteinSplitLatticeStatement.lean

import Mathlib
import Definitions.hex_46.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumIteratedDerivHilbertEisensteinSplitLattice
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors


