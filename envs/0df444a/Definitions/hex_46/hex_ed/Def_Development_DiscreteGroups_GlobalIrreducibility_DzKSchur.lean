-- Prove2me | Definitions.hex_46.hex_ed.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKSchur
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzKSchur
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T18:06:27.486027+00:00
-- url     : https://prove2.me/theorems/46edeb39-9bd4-5af2-b4fb-3de4da6908db
-- title:
--   Dz KSchur
-- statement:
--   Definitions and structural lemmas for Dz KSchur, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKSchur.lean

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
noncomputable section
namespace DiscreteGroups.sglob.DzType.Kon
variable {G : Type} [Group G] [Fintype G]
end DiscreteGroups.sglob.DzType.Kon


