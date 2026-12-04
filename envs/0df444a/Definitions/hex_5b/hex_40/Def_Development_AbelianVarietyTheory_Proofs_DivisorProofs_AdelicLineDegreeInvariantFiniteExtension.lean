-- Prove2me | Definitions.hex_5b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineDegreeInvariantFiniteExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineDegreeInvariantFiniteExtension
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:38:57.16057+00:00
-- url     : https://prove2.me/theorems/5b400817-9e74-5f7f-80d1-dd2944cbc147
-- title:
--   Adelic Line Degree Invariant Finite Extension
-- statement:
--   Definitions and structural lemmas for Adelic Line Degree Invariant Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLineDegreeInvariantFiniteExtension.lean

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_94.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationWeightedLogNormSum
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingSumDegreeFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module GlobalTheory.FlatLine Formalism.BasicNotions
namespace GlobalTheory.FlatLine
section Descent
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']
end Descent
end GlobalTheory.FlatLine


