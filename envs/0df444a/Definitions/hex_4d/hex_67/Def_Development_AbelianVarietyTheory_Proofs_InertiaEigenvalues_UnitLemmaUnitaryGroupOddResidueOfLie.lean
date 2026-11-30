-- Prove2me | Definitions.hex_4d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaUnitaryGroupOddResidueOfLie
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaUnitaryGroupOddResidueOfLie
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:55:22.014075+00:00
-- url     : https://prove2.me/theorems/4d679da5-5955-40c3-b816-15f35bede4f2
-- title:
--   Unit Lemma Unitary Group Odd Residue Of Lie
-- statement:
--   Definitions and structural lemmas for Unit Lemma Unitary Group Odd Residue Of Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitLemmaUnitaryGroupOddResidueOfLie.lean

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_ac.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KappaSumZeroAndStableSumMulZeroOfNotIntegralStatement
import Definitions.hex_b7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultantStatement
import Definitions.hex_ba.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentityStatement
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaLocalOddResidueOfLieAlgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnitLemma.Orbit
open GlobalTheory.UnitLemma Polynomial
variable {K : UQ}
end GlobalTheory.UnitLemma.Orbit


