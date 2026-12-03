-- Prove2me | Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
-- name    : Formalism_AdmissibleDesigns_LocCont
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T18:44:18.847529+00:00
-- url     : https://prove2.me/theorems/7cbcb3a0-8b8f-5e26-a7e3-fa82b62277b3
-- title:
--   Loc Cont
-- statement:
--   Definitions and structural lemmas for Loc Cont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/LocCont.lean

import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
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
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i)))
  (π : D.nd.X i)
end Formalism.MainNotions.N.KOrb
end


