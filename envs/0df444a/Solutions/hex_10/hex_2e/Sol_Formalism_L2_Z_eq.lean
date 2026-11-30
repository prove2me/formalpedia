-- Prove2me | solution 1 for Formalism.L2.Z_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:16:59.066134+00:00
-- url     : https://prove2.me/submissions/cd302db1-73fd-407b-a167-44e5bd23e5a8

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2
variable (D : D7)
namespace Formalism.L2
theorem _root_.solution (i : D.nd.Loc) : (↑(D.nd.Z i) : Set (D.nd.X i)) = Formalism.MainNotions.N.ZN D.nd D.naut i :=
  Set.ext (D.Z_tie i)
end Formalism.L2
