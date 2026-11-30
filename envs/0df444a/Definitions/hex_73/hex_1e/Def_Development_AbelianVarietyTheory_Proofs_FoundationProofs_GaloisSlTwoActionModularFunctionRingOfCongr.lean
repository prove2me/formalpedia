-- Prove2me | Definitions.hex_73.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisSlTwoActionModularFunctionRingOfCongr
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisSlTwoActionModularFunctionRingOfCongr
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:18.355309+00:00
-- url     : https://prove2.me/theorems/731e44d1-f571-5c6c-84f0-91f307812b98
-- title:
--   Galois Sl Two Action Modular Function Ring Of Congr
-- statement:
--   Definitions and structural lemmas for Galois Sl Two Action Modular Function Ring Of Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisSlTwoActionModularFunctionRingOfCongr.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_77.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmpPropsStatement
import Definitions.hex_08.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoDiagConjCongruenceIffDiagOneUnitMatrixEqStatement
import Definitions.hex_65.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspExpansionCoeffConjOfQExpansionConjStatement
import Definitions.hex_e8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsComplexRingEquivExtendingSubfieldAutStatement
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelNFunctionGaloisConjQExpansionStatement
import Definitions.hex_fb.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionFieldExtClosureInjectiveStatement
import Definitions.hex_8b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisExponentRootOfUnityExpTwoPiIStatement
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
namespace GlobalTheory.FN
end GlobalTheory.FN


