-- Prove2me | Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:22:25.151473+00:00
-- url     : https://prove2.me/theorems/748a807d-afe5-50c3-8b2c-5a836b801c39
-- title:
--   Block Pair Cyc Pow
-- statement:
--   Definitions and structural lemmas for Block Pair Cyc Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/BlockPairCycPow.lean

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_9b.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ConclusionAbsPow_62651d105448ad37
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.Published.CharAboveModel
namespace GlobalTheory.ExpFrame.Inhab
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime]
end GlobalTheory.ExpFrame.Inhab
end


