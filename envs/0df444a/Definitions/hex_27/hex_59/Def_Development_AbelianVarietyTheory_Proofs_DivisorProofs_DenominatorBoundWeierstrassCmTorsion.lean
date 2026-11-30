-- Prove2me | Definitions.hex_27.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenominatorBoundWeierstrassCmTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenominatorBoundWeierstrassCmTorsion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:15:48.571167+00:00
-- url     : https://prove2.me/theorems/2759c782-9dad-5626-87e6-7bd22e09a0c9
-- title:
--   Denominator Bound Weierstrass Cm Torsion
-- statement:
--   Definitions and structural lemmas for Denominator Bound Weierstrass Cm Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenominatorBoundWeierstrassCmTorsion.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_f7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundMultiplierSqrtNegDStatement
import Definitions.hex_22.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationBoundAtRamifiedPrimeStatement
import Definitions.hex_39.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundThreeInertStatement
import Definitions.hex_f3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFormulaWeierstrassPIntegralStatement
import Definitions.hex_fa.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastBasicPropertiesStatement
import Definitions.hex_cb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralWeierstrassPTorsionNonrealMultiplierStatement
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
namespace GlobalTheory.CMSize
end GlobalTheory.CMSize


