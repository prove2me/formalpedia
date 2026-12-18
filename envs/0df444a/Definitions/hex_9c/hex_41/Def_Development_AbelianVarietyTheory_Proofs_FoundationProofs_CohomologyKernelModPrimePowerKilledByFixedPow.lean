-- Prove2me | Definitions.hex_9c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CohomologyKernelModPrimePowerKilledByFixedPow
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CohomologyKernelModPrimePowerKilledByFixedPow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T10:02:42.456342+00:00
-- url     : https://prove2.me/theorems/9c41828d-41fc-5b99-930e-c89361976032
-- title:
--   Cohomology Kernel Mod Prime Power Killed By Fixed Pow
-- statement:
--   Definitions and structural lemmas for Cohomology Kernel Mod Prime Power Killed By Fixed Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CohomologyKernelModPrimePowerKilledByFixedPow.lean

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_9f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsQuotientMapToGSProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
namespace GlobalTheory.Ord2.Kill
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.Ord2.Kill
namespace GlobalTheory.Ord2
end GlobalTheory.Ord2


