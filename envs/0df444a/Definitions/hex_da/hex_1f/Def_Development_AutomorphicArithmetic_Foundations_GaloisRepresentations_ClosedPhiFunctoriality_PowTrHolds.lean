-- Prove2me | Definitions.hex_da.hex_1f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_PowTrHolds
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_PowTrHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:57.149745+00:00
-- url     : https://prove2.me/theorems/da1fb7ab-649b-57e9-86ec-44d4c30c3cf2
-- title:
--   Pow Tr Holds
-- statement:
--   Definitions and structural lemmas for Pow Tr Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ClosedPhiFunctoriality/PowTrHolds.lean

import Mathlib
import Definitions.hex_8b.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_IntBasisAlt
import Definitions.hex_e7.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_IsOp2One
import Definitions.hex_bf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapNormEqOfMapPowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong GlobalTheory.WeilDeligne Matrix
open scoped Formalism.Per NNReal
open UpperTheory.Gal.ClosedPhiFromClosedTrace


