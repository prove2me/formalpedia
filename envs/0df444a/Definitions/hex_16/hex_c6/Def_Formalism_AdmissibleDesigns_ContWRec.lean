-- Prove2me | Definitions.hex_16.hex_c6.Def_Formalism_AdmissibleDesigns_ContWRec
-- name    : Formalism_AdmissibleDesigns_ContWRec
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:45:31.716259+00:00
-- url     : https://prove2.me/theorems/16c65457-2975-5d98-bb30-07aa282e8bbc
-- title:
--   Cont WRec
-- statement:
--   Definitions and structural lemmas for Cont WRec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ContWRec.lean

import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_f7.hex_14.Def_Formalism_AdmissibleDesigns_TheoremN5OfNormalizedItems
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
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
end Formalism.MainNotions.N.KOrb
end


