-- Prove2me | solution 1 for Formalism.MainNotions.N.K.card_first_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:38:59.933992+00:00
-- url     : https://prove2.me/submissions/5c0ec370-babb-43a0-a2a5-88c2f4aa54af

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound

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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i)
open Formalism.MainNotions.N.Glob Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.N.K
theorem _root_.solution : Fintype.card {a // RepresentationBoundsCohomology.blk D.R a = 0} = D.R.r :=
  (Fintype.card_congr (Formalism.MainNotions.N.RepresentationBoundsCohomology.blockZeroEquiv D.R.r D.R.t).symm).trans (Fintype.card_fin _)
end Formalism.MainNotions.N.K
