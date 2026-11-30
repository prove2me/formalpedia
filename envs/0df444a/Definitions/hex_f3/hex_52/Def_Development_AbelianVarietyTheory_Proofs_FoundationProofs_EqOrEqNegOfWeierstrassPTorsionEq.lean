-- Prove2me | Definitions.hex_f3.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOrEqNegOfWeierstrassPTorsionEq
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOrEqNegOfWeierstrassPTorsionEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:35:46.836998+00:00
-- url     : https://prove2.me/theorems/f352e60a-63f8-47b1-b03b-095a89be8cf7
-- title:
--   Eq Or Eq Neg Of Weierstrass PTorsion Eq
-- statement:
--   Definitions and structural lemmas for Eq Or Eq Neg Of Weierstrass PTorsion Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOrEqNegOfWeierstrassPTorsionEq.lean

import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_b7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOfLatticeTauLatticeMembership
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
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
namespace GlobalTheory.FN.WpSep
end GlobalTheory.FN.WpSep


