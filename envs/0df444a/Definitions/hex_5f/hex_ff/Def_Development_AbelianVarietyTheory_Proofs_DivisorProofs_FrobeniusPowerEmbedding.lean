-- Prove2me | Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbedding
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:49.773151+00:00
-- url     : https://prove2.me/theorems/5fff6df1-8485-5fc8-b2e2-6b98f9660802
-- title:
--   Frobenius Power Embedding
-- statement:
--   Definitions and structural lemmas for Frobenius Power Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPowerEmbedding.lean

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula
set_option linter.style.haveILetI false
namespace GlobalTheory.FrobEmb
end GlobalTheory.FrobEmb


