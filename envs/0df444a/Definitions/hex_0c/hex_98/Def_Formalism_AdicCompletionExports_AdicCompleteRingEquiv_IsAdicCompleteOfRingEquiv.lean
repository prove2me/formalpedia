-- Prove2me | Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
-- name    : Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T18:09:27.568158+00:00
-- url     : https://prove2.me/theorems/0c9822c0-9326-5da0-b018-557e4f0f13d9
-- title:
--   Is Adic Complete Of Ring Equiv
-- statement:
--   Definitions and structural lemmas for Is Adic Complete Of Ring Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdicCompletionExports/AdicCompleteRingEquiv/IsAdicCompleteOfRingEquiv.lean

import Definitions.hex_8b.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremWithGenerator
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.RepresentationBoundsCohomology.ringDataObjects (AbsIrr BlockDiagonalIrreducibleAt)
open Formalism.RepresentationBoundsCohomology.FIN (IsCycG)
namespace Formalism.AdicCompletionExports
section Mat
variable {k k' : Type*} [Field k] [Field k'] (σ : k ≃+* k')
end Mat
end Formalism.AdicCompletionExports


