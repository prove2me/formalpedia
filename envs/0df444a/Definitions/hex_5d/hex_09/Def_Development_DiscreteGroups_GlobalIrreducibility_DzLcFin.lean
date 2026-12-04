-- Prove2me | Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:54:31.425372+00:00
-- url     : https://prove2.me/theorems/5d09dbed-fa96-5b82-852d-158c4715a13e
-- title:
--   Dz Lc Fin
-- statement:
--   Definitions and structural lemmas for Dz Lc Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcFin.lean

import Mathlib
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq
open scoped Classical
namespace DiscreteGroups.sglob.DzLc
variable {g : ℕ} [Fact g.Prime]
end DiscreteGroups.sglob.DzLc


