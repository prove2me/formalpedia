-- Prove2me | Definitions.hex_10.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShimuraReciprocityModularFunctionFractionField
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShimuraReciprocityModularFunctionFractionField
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T16:52:43.410129+00:00
-- url     : https://prove2.me/theorems/10d78a2c-fde8-54fb-9c7a-df8b4bc033aa
-- title:
--   Shimura Reciprocity Modular Function Fraction Field
-- statement:
--   Definitions and structural lemmas for Shimura Reciprocity Modular Function Fraction Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ShimuraReciprocityModularFunctionFractionField.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_ab.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoDiagConjCongruenceLiftLevelStatement
import Definitions.hex_17.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReciprocityLargeLevelStatement
import Definitions.hex_78.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldSlRightActionStatement
import Definitions.hex_8b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisExponentRootOfUnityExpTwoPiIStatement
import Definitions.hex_f8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpTwoPiIRatInFieldRootsOfUnityPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
namespace GlobalTheory.FNRecip
end GlobalTheory.FNRecip


