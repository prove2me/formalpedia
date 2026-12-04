-- Prove2me | Definitions.hex_40.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHermitianDualQuotientCyclicSplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHermitianDualQuotientCyclicSplitPlace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:30:24.916781+00:00
-- url     : https://prove2.me/theorems/40626c70-0d51-5a44-8abb-82e4c297fc9c
-- title:
--   Local Hermitian Dual Quotient Cyclic Split Place
-- statement:
--   Definitions and structural lemmas for Local Hermitian Dual Quotient Cyclic Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalHermitianDualQuotientCyclicSplitPlace.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_f9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponentsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.St.G.CyclicQuot
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.St.G.CyclicQuot
end


