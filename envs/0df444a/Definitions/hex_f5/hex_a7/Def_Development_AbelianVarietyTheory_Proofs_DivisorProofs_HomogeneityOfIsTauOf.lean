-- Prove2me | Definitions.hex_f5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneityOfIsTauOf
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneityOfIsTauOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T21:29:40.411059+00:00
-- url     : https://prove2.me/theorems/f5a75a32-1d62-522e-9bdd-c3c4537e04f1
-- title:
--   Homogeneity Of Is Tau Of
-- statement:
--   Definitions and structural lemmas for Homogeneity Of Is Tau Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneityOfIsTauOf.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_02.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_LatticeOnly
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
namespace GlobalTheory.WpFam
end GlobalTheory.WpFam


