-- Prove2me | Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
-- name    : Formalism_AdmissibleDesigns_MsContW
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T18:44:06.520352+00:00
-- url     : https://prove2.me/theorems/0b781741-33e3-55e3-918d-c51bd439c841
-- title:
--   Ms Cont W
-- statement:
--   Definitions and structural lemmas for Ms Cont W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MsContW.lean

import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_8a.hex_fc.Def_Formalism_AdmissibleDesigns_YtTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
namespace Formalism.MainNotions.N.KOrb
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
end Formalism.MainNotions.N.KOrb
end


