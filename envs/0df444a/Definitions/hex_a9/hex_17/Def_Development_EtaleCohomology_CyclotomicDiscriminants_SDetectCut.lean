-- Prove2me | Definitions.hex_a9.hex_17.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SDetectCut
-- name    : Development_EtaleCohomology_CyclotomicDiscriminants_SDetectCut
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:33:25.584076+00:00
-- url     : https://prove2.me/theorems/a91746d2-cd9a-5b40-924e-eca407e502e7
-- title:
--   SDetect Cut
-- statement:
--   Definitions and structural lemmas for SDetect Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SDetectCut.lean

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual UpperTheory.V.ZK
namespace LateralTheory.Q.SDetectCut
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
end LateralTheory.Q.SDetectCut


