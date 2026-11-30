-- Prove2me | Definitions.hex_b7.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicNormalizedWeierstrassValuesCmStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicNormalizedWeierstrassValuesCmStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:57:06.29065+00:00
-- url     : https://prove2.me/theorems/b7086d1d-c0a4-453b-a078-6e4d18082708
-- title:
--   Algebraic Normalized Weierstrass Values Cm Statement
-- statement:
--   Definitions and structural lemmas for Algebraic Normalized Weierstrass Values Cm Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicNormalizedWeierstrassValuesCmStatement.lean

import Mathlib
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicNormalizedWeierstrassValuesCm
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


