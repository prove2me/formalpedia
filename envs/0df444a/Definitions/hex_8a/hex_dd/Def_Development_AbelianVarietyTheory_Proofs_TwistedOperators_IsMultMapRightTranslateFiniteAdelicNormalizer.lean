-- Prove2me | Definitions.hex_8a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMultMapRightTranslateFiniteAdelicNormalizer
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMultMapRightTranslateFiniteAdelicNormalizer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:15:50.251314+00:00
-- url     : https://prove2.me/theorems/8add5703-6a1c-4b35-ae30-cb6afbdfa31d
-- title:
--   Is Mult Map Right Translate Finite Adelic Normalizer
-- statement:
--   Definitions and structural lemmas for Is Mult Map Right Translate Finite Adelic Normalizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsMultMapRightTranslateFiniteAdelicNormalizer.lean

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSmoothAutomorphicRightTranslateFiniteStatement
import Definitions.hex_db.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteRealPointsCommuteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory
end GlobalTheory


