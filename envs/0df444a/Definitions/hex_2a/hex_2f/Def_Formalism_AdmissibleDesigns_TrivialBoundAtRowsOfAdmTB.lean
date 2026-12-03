-- Prove2me | Definitions.hex_2a.hex_2f.Def_Formalism_AdmissibleDesigns_TrivialBoundAtRowsOfAdmTB
-- name    : Formalism_AdmissibleDesigns_TrivialBoundAtRowsOfAdmTB
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T18:46:19.397405+00:00
-- url     : https://prove2.me/theorems/2a2f3419-c564-525e-931b-cd86316e1dab
-- title:
--   Trivial Bound At Rows Of Adm TB
-- statement:
--   Definitions and structural lemmas for Trivial Bound At Rows Of Adm TB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TrivialBoundAtRowsOfAdmTB.lean

import Definitions.hex_63.hex_e4.Def_Formalism_AdmissibleDesigns_TrivialBoundTargetOfDict
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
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
namespace Formalism.MainNotions.N.K.TB
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i)
end Formalism.MainNotions.N.K.TB
end


