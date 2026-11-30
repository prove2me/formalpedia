-- Prove2me | Definitions.hex_39.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundThreeInertStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundThreeInertStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:10:14.175851+00:00
-- url     : https://prove2.me/theorems/395f5e77-fadd-583a-8f9a-05d080f6ac4f
-- title:
--   Valuation Bound Three Inert Statement
-- statement:
--   Definitions and structural lemmas for Valuation Bound Three Inert Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationBoundThreeInertStatement.lean

import Mathlib
import Definitions.hex_46.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundThreeInert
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


