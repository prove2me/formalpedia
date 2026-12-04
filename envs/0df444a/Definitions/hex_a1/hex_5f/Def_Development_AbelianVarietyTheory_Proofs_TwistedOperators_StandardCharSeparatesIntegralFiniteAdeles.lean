-- Prove2me | Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharSeparatesIntegralFiniteAdeles
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharSeparatesIntegralFiniteAdeles
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:16:51.200944+00:00
-- url     : https://prove2.me/theorems/a15ff829-3e8e-5e85-ad5b-8dbe38e40155
-- title:
--   Standard Char Separates Integral Finite Adeles
-- statement:
--   Definitions and structural lemmas for Standard Char Separates Integral Finite Adeles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StandardCharSeparatesIntegralFiniteAdeles.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.StdCharSep
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.StdCharSep


