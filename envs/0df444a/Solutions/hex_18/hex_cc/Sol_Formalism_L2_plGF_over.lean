-- Prove2me | solution 1 for Formalism.L2.plGF_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:40.464716+00:00
-- url     : https://prove2.me/submissions/6f5e64a0-9196-46ec-ac19-e03c15f58c78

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
namespace Formalism.L2
theorem _root_.solution (D : D7) (k : Fin 2) (v : D.nd.PlG k) : NG.OverPl (D.naut.plGw k v) (plGF D k v) := rfl
end Formalism.L2
