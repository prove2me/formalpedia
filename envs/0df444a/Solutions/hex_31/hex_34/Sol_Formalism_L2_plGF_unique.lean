-- Prove2me | solution 1 for Formalism.L2.plGF_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:15:27.145179+00:00
-- url     : https://prove2.me/submissions/9fa5e698-2d44-406f-84f5-ed57f882edb4

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Theorems.hex_18.hex_cc.Thm_Formalism_L2_plGF_over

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
theorem _root_.solution (D : D7) (k : Fin 2) (v : D.nd.PlG k)
    (u : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E))) (h : NG.OverPl (D.naut.plGw k v) u) :
    u = plGF D k v :=
  HeightOneSpectrum.ext (h.symm.trans (plGF_over D k v))
end Formalism.L2
