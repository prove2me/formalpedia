-- Prove2me | Definitions.hex_ef.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralWeierstrassPTorsionNonrealMultiplier
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralWeierstrassPTorsionNonrealMultiplier
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:46:45.036643+00:00
-- url     : https://prove2.me/theorems/ef52755e-e141-5f8d-8640-b11d4ab41cf3
-- title:
--   Is Integral Weierstrass PTorsion Nonreal Multiplier
-- statement:
--   Definitions and structural lemmas for Is Integral Weierstrass PTorsion Nonreal Multiplier, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralWeierstrassPTorsionNonrealMultiplier.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_51.hex_63.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModLatTau
import Definitions.hex_58.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JTEqAndPowTwelveEqDD
import Definitions.hex_b7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOfLatticeTauLatticeMembership
import Definitions.hex_2e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneityOfIsTauOfStatement
import Definitions.hex_a1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJInvariantOfComplexMultiplicationStatement
import Definitions.hex_cd.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinWeierstrassValuesLatticeTauStatement
import Definitions.hex_ca.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralWeierstrassPTorsionDifferenceStatement
import Definitions.hex_23.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralWeierstrassPTorsionIntegralJStatement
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
namespace GlobalTheory.WpFam.LatTorsVal
end GlobalTheory.WpFam.LatTorsVal


