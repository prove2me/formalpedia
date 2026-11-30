-- Prove2me | solution 1 for Formalism.L2.etaN_eq_etaJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:15:20.364127+00:00
-- url     : https://prove2.me/submissions/e6a7363f-1ae7-4fbd-a873-af73726dc467

import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Theorems.hex_0e.hex_9f.Thm_Formalism_L2_etaC_goodPts_eq_etaJ_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hstd : HeckeStdTw T.B) (HT : HeckeTied D M) (hex : SplitEx D)
    {j : ℕ} {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0) :
    etaN T j w = D.what₂.etaJ j w := etaC_goodPts_eq_etaJ_of T hstd HT hex h1 h2 hw
end Formalism.L2
