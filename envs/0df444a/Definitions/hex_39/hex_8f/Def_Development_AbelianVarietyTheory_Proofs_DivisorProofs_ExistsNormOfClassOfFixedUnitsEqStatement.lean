-- Prove2me | Definitions.hex_39.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOfClassOfFixedUnitsEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOfClassOfFixedUnitsEqStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T18:56:55.37878+00:00
-- url     : https://prove2.me/theorems/398f0758-7c0b-5ce3-8351-ee16fb1abd22
-- title:
--   Exists Norm Of Class Of Fixed Units Eq Statement
-- statement:
--   Definitions and structural lemmas for Exists Norm Of Class Of Fixed Units Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormOfClassOfFixedUnitsEqStatement.lean

import Mathlib
import Definitions.hex_27.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOfClassOfFixedUnitsEq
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


