-- Prove2me | Definitions.hex_87.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpannedByGLColumnsMulLeftMatrixEqMulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpannedByGLColumnsMulLeftMatrixEqMulStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:57:51.720667+00:00
-- url     : https://prove2.me/theorems/876357db-54d3-57f1-a60f-a63c054ef4d0
-- title:
--   Lattice Spanned By GLColumns Mul Left Matrix Eq Mul Statement
-- statement:
--   Definitions and structural lemmas for Lattice Spanned By GLColumns Mul Left Matrix Eq Mul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpannedByGLColumnsMulLeftMatrixEqMulStatement.lean

import Mathlib
import Definitions.hex_f4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpannedByGLColumnsMulLeftMatrixEqMul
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


