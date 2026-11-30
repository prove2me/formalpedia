-- Prove2me | Definitions.hex_23.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_MaxCuspsTie
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_MaxCuspsTie
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T20:04:06.076294+00:00
-- url     : https://prove2.me/theorems/23374302-e005-4299-a117-48f18c36d510
-- title:
--   Max Cusps Tie
-- statement:
--   Definitions and structural lemmas for Max Cusps Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/MaximalCuspKernels/MaxCuspsTie.lean

import Definitions.hex_76.hex_40.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpanRatSmulMem
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj.QAt
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj.FJ
def MaxCuspsTieStatement : Prop :=
  ∀ (D : D7) (T : Core D) (j : ℕ) (cu : T.Cu j),
    WeightFamilies.dualZ D (T.Xc j cu) = (crdI 1 cu.1.2 : Set (Fin (WeightFamilies.rho D j) → D.host.E))
end Formalism.L2.Pj.QAt


