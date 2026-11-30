-- Prove2me | Definitions.hex_4f.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Inertia
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Inertia
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:03:23.955533+00:00
-- url     : https://prove2.me/theorems/4f9ea4eb-420f-5551-bc45-74beca0185cb
-- title:
--   Inertia
-- statement:
--   Definitions and structural lemmas for Inertia, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/Inertia.lean

import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace Formalism.L2.Th1.GD
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
section SlopeTestRemainingChoices
variable {p : ℕ} [hp : Fact p.Prime]
end SlopeTestRemainingChoices
end Formalism.L2.Th1.GD


