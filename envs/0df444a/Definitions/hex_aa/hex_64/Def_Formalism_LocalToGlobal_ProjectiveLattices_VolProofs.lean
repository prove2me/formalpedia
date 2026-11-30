-- Prove2me | Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:07:03.09508+00:00
-- url     : https://prove2.me/theorems/aa642ad5-1a83-427e-a766-d3a45fe2d56a
-- title:
--   Vol Proofs
-- statement:
--   Definitions and structural lemmas for Vol Proofs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/VolProofs.lean

import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Pj
variable {D : D7}
def VolPairEx (V : HSp D) : Prop := ∃ p : Measure (GA D V) × Set (GA D V), IsVolPair D V p.1 p.2
end Formalism.L2.Pj


