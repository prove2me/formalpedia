-- Prove2me | solution 2 for Formalism.BasicNotions.D7.T_mod_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:21:39.293155+00:00
-- url     : https://prove2.me/submissions/8efd7d28-2d84-4cf7-8243-3147235e962a

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Theorems.hex_78.hex_ed.Thm_Formalism_BasicNotions_D7_T_mod_of_dvd
import Theorems.hex_2a.hex_31.Thm_Formalism_BasicNotions_D7_cond_dvd_modT
import Theorems.hex_5a.hex_cd.Thm_Formalism_BasicNotions_D7_d_prime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open Formalism.BasicNotions.D7
variable (D : D7)
namespace Formalism.BasicNotions.D7
theorem _root_.solution (u : D.what₂.Word) : (D.mem u).A.T % D.host.d = 1 :=
  D.T_mod_of_dvd u (dvd_trans ⟨D.host.QS * D.host.q, by ring⟩ D.cond_dvd_modT) D.d_prime.one_lt
end Formalism.BasicNotions.D7
