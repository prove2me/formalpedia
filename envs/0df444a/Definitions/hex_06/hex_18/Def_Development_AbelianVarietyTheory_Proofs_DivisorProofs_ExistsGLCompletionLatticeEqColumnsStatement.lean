-- Prove2me | Definitions.hex_06.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGLCompletionLatticeEqColumnsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGLCompletionLatticeEqColumnsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T19:00:31.469411+00:00
-- url     : https://prove2.me/theorems/06182072-3255-5f5a-b0af-e9b4843719cc
-- title:
--   Exists GLCompletion Lattice Eq Columns Statement
-- statement:
--   Definitions and structural lemmas for Exists GLCompletion Lattice Eq Columns Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGLCompletionLatticeEqColumnsStatement.lean

import Mathlib
import Definitions.hex_04.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGLCompletionLatticeEqColumns
import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical


