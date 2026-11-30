-- Prove2me | Definitions.hex_9c.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCutNonempty
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCutNonempty
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-25T06:58:35.269545+00:00
-- url     : https://prove2.me/theorems/9c8546eb-aca9-5cde-ba21-6373600c24af
-- title:
--   PCut Nonempty
-- statement:
--   Definitions and structural lemmas for PCut Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCutNonempty.lean

import Mathlib
import Definitions.hex_4c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CutOneGeneratorSt
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
section Chart
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
end Chart
end
end GroundTheory.Heights₂.Heights.Kleiman


