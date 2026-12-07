-- Prove2me | Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeFamilyPotentiallyCrystallineCommonTameExtens
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeFamilyPotentiallyCrystallineCommonTameExtens
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:07.814364+00:00
-- url     : https://prove2.me/theorems/976a045e-2ca2-52ca-a00a-f5b58fb36319
-- title:
--   Type Family Potentially Crystalline Common Tame Extens
-- statement:
--   Definitions and structural lemmas for Type Family Potentially Crystalline Common Tame Extens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypeFamilyPotentiallyCrystallineCommonTameExtens.lean

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixOfStabilizerTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
import Definitions.hex_42.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxUnramifiedSubfieldStableOfNormal
import Definitions.hex_43.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqOfMemDpcris
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedFamilyPotentiallyCrystallineFrobStableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
open Classical
namespace GlobalTheory.PotDirect
end GlobalTheory.PotDirect


