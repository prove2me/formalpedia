-- Prove2me | Definitions.hex_d8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassTorsionQExpansionIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassTorsionQExpansionIntegralStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:46:09.495503+00:00
-- url     : https://prove2.me/theorems/d80b4468-a1e5-4e33-862a-1384c97bb4f6
-- title:
--   Weierstrass Torsion QExpansion Integral Statement
-- statement:
--   Definitions and structural lemmas for Weierstrass Torsion QExpansion Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeierstrassTorsionQExpansionIntegralStatement.lean

import Mathlib
import Definitions.hex_d0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassTorsionQExpansionIntegral
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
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
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F


