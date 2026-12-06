-- Prove2me | Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryModelOfSelfDualLatticeCountNeZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryModelOfSelfDualLatticeCountNeZeroStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:12:12.167158+00:00
-- url     : https://prove2.me/theorems/8b5751c2-62d7-54c1-87ae-2fb39f5d9395
-- title:
--   Exists Unitary Model Of Self Dual Lattice Count Ne Zero Statement
-- statement:
--   Definitions and structural lemmas for Exists Unitary Model Of Self Dual Lattice Count Ne Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryModelOfSelfDualLatticeCountNeZeroStatement.lean

import Mathlib
import Definitions.hex_d0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryModelOfSelfDualLatticeCountNeZero
import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical


