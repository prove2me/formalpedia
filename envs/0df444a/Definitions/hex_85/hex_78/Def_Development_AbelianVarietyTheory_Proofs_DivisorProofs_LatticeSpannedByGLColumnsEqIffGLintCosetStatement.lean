-- Prove2me | Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpannedByGLColumnsEqIffGLintCosetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpannedByGLColumnsEqIffGLintCosetStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:18:45.089562+00:00
-- url     : https://prove2.me/theorems/8578b00b-ea47-5a67-95a0-a5800bdc6bf1
-- title:
--   Lattice Spanned By GLColumns Eq Iff GLint Coset Statement
-- statement:
--   Definitions and structural lemmas for Lattice Spanned By GLColumns Eq Iff GLint Coset Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpannedByGLColumnsEqIffGLintCosetStatement.lean

import Mathlib
import Definitions.hex_a5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpannedByGLColumnsEqIffGLintCoset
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


