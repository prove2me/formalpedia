-- Prove2me | Definitions.hex_9b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransportSecondEisensteinCmStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransportSecondEisensteinCmStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:20:01.345209+00:00
-- url     : https://prove2.me/theorems/9ba3be1b-19ec-4417-9ee4-86fa2d7043ff
-- title:
--   Galois Transport Second Eisenstein Cm Statement
-- statement:
--   Definitions and structural lemmas for Galois Transport Second Eisenstein Cm Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTransportSecondEisensteinCmStatement.lean

import Mathlib
import Definitions.hex_58.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransportSecondEisensteinCm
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


