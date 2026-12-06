-- Prove2me | Definitions.hex_4d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseDoubleCosetNonsplitStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseDoubleCosetNonsplitStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:08:40.490652+00:00
-- url     : https://prove2.me/theorems/4d9cab5c-7ec4-54d9-be1f-7f80b05bfd29
-- title:
--   Inverse Double Coset Nonsplit Statement
-- statement:
--   Definitions and structural lemmas for Inverse Double Coset Nonsplit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InverseDoubleCosetNonsplitStatement.lean

import Mathlib
import Definitions.hex_bd.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseDoubleCosetNonsplit
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


