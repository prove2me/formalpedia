-- Prove2me | Definitions.hex_11.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImagQuadIntegerLatticeMulStableISqrtStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImagQuadIntegerLatticeMulStableISqrtStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:32:43.84005+00:00
-- url     : https://prove2.me/theorems/11a3ac25-e0d7-4596-b776-76a175af7bd9
-- title:
--   Imag Quad Integer Lattice Mul Stable ISqrt Statement
-- statement:
--   Definitions and structural lemmas for Imag Quad Integer Lattice Mul Stable ISqrt Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImagQuadIntegerLatticeMulStableISqrtStatement.lean

import Mathlib
import Definitions.hex_27.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImagQuadIntegerLatticeMulStableISqrt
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


