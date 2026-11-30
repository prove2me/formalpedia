-- Prove2me | solution 1 for Formalism.L2.NR.rowRho_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:27:53.368565+00:00
-- url     : https://prove2.me/submissions/2897404a-0eb2-4384-9b10-d92521e0e665

import Definitions.hex_28.hex_19.Def_Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open Formalism Formalism.L2 Formalism.L2.NR
namespace Formalism.L2.NR
theorem _root_.solution (D : D7) (hG : GalRepEx D) (a : D.nd.Loc) (π : D.naut.CG D.R.r) (hc : D.naut.csd π)
    (hr : D.naut.ralg π) : IsRepOfSigQ D a D.R.r [⟨D.R.r, π, 1⟩] (rowRho D hG a π hc hr) :=
  Classical.choose_spec (hG a D.R.r (one_le_r D) π hc hr)
end Formalism.L2.NR
