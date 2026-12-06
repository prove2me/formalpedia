-- Prove2me | Definitions.hex_a8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLocalCompactSmall
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLocalCompactSmall
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:16:37.638331+00:00
-- url     : https://prove2.me/theorems/a83c20c8-0333-5e9b-ac44-a4b91fd5e1fe
-- title:
--   Eventually Local Compact Small
-- statement:
--   Definitions and structural lemmas for Eventually Local Compact Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyLocalCompactSmall.lean

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Gl2LocalToAdelicEmbedding
import Definitions.hex_c0.hex_2a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MemSpanCentreTranslates_a7dade5361c99a1c
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.IdTorus GlobalTheory.GLTwoHecke
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut (IsMaxCpt)
open GlobalTheory.StdPar
namespace GlobalTheory.GLTwoHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.GLTwoHecke


