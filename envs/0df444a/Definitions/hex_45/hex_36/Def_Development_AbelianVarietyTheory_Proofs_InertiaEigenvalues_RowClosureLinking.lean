-- Prove2me | Definitions.hex_45.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowClosureLinking
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowClosureLinking
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T23:57:27.536066+00:00
-- url     : https://prove2.me/theorems/4536ce08-a94a-5f22-bfd1-ecb2a79e94de
-- title:
--   Row Closure Linking
-- statement:
--   Definitions and structural lemmas for Row Closure Linking, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RowClosureLinking.lean

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_4f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConclusionOfFamilyFactsStatement
import Definitions.hex_38.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinkNAlongFamilyOfLocalBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
namespace GlobalTheory.NLink
end GlobalTheory.NLink


