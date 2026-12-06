-- Prove2me | Definitions.hex_d9.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_WtUnit
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_WtUnit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:59.014943+00:00
-- url     : https://prove2.me/theorems/d9eb0063-dfdf-5aa6-a8cf-4ec3c4496d39
-- title:
--   Wt Unit
-- statement:
--   Definitions and structural lemmas for Wt Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/ScalarIrreducibility/WtUnit.lean

import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_1c.hex_25.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ComplY
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.W
namespace UpperTheory.V.J.Wu
section Ball
variable {l : ℕ} [Fact l.Prime]
end Ball
section Place
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime] {w : Plc F}
end Place
section Unit
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime] {w : Plc F}
end Unit
section Sep
variable {L Ω : Type} [Field L] [NumberField L] [Field Ω] [CharZero Ω] [Algebra L Ω] {l : ℕ} [Fact l.Prime]
end Sep
end UpperTheory.V.J.Wu


