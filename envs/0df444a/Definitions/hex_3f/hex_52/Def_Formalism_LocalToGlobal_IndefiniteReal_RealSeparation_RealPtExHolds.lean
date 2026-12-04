-- Prove2me | Definitions.hex_3f.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_RealPtExHolds
-- name    : Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_RealPtExHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:06:13.852218+00:00
-- url     : https://prove2.me/theorems/3f52d214-c763-53b9-a13d-a5c56791bf48
-- title:
--   Real Pt Ex Holds
-- statement:
--   Definitions and structural lemmas for Real Pt Ex Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/RealPtExHolds.lean

import Definitions.hex_90.hex_11.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_IsRealPtO
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Fock.DRho Matrix
namespace Formalism.IndefR.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Formalism.IndefR.Mi


