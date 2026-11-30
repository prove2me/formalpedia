-- Prove2me | Definitions.hex_4a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMatrixOfConjugateTransportStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMatrixOfConjugateTransportStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:36:40.770832+00:00
-- url     : https://prove2.me/theorems/4aff0165-b9f8-5844-8bfd-603d5095dc1b
-- title:
--   Exists Torsion Matrix Of Conjugate Transport Statement
-- statement:
--   Definitions and structural lemmas for Exists Torsion Matrix Of Conjugate Transport Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionMatrixOfConjugateTransportStatement.lean

import Mathlib
import Definitions.hex_d7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMatrixOfConjugateTransport
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open NumberField GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory.CMVal GlobalTheory.HeckeGal
open ModularForm (E₄ E₆)


