-- Prove2me | Definitions.hex_97.hex_82.Def_Formalism_AdmissibleDesigns_NormalizedRingData
-- name    : Formalism_AdmissibleDesigns_NormalizedRingData
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:41:37.672955+00:00
-- url     : https://prove2.me/theorems/9782275b-5172-5e4e-9969-75559519416d
-- title:
--   Normalized Ring Data
-- statement:
--   Definitions and structural lemmas for Normalized Ring Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/NormalizedRingData.lean

import Definitions.hex_03.hex_13.Def_Formalism_AdmissibleDesigns_RealDisplayAllKOf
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
namespace Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.NG Formalism.MainNotions.N.RepresentationBoundsCohomology
variable {D : D7} (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
end Formalism.MainNotions.N.K
end


