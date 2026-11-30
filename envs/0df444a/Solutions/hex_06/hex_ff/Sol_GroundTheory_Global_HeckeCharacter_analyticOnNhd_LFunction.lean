-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.analyticOnNhd_LFunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:18:07.809413+00:00
-- url     : https://prove2.me/submissions/95b560a3-4af5-4ba2-9fa3-bd7760eb92bc

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f2.hex_bf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SummableAbsNormRpowInv
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Theorems.hex_b3.hex_2b.Thm_GroundTheory_Global_HeckeCharacter_abscissaOfAbsConv_LCoeff_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter NumberField IsDedekindDomain WithZero FractionalIdeal Function Ideal
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.HeckeCharacter
variable {K : Type*} [Field K] [NumberField K] (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution : AnalyticOnNhd ℂ χ.LFunction {s | 1 < s.re} :=
  (LSeries_analyticOnNhd χ.LCoeff).mono fun s hs ↦
    χ.abscissaOfAbsConv_LCoeff_le.trans_lt (by exact_mod_cast hs)
end GroundTheory.Global.HeckeCharacter
