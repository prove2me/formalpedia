-- Prove2me | Definitions.hex_4c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFormulaWeierstrassPIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFormulaWeierstrassPIntegral
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:50:53.476633+00:00
-- url     : https://prove2.me/theorems/4caea710-c381-467a-ac1d-17415cee6119
-- title:
--   Isogeny Formula Weierstrass PIntegral
-- statement:
--   Definitions and structural lemmas for Isogeny Formula Weierstrass PIntegral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyFormulaWeierstrassPIntegral.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_44.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstIsogeny
import Definitions.hex_cf.hex_b1.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_MulStableIntegral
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
namespace GlobalTheory.IsogFormula
end GlobalTheory.IsogFormula


