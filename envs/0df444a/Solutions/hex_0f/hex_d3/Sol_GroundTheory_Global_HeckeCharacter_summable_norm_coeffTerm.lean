-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.summable_norm_coeffTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:25:12.589531+00:00
-- url     : https://prove2.me/submissions/64ed28ad-e627-4722-88df-e828cd4ac98e

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f2.hex_bf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SummableAbsNormRpowInv
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Theorems.hex_a6.hex_28.Thm_GroundTheory_Global_summable_absNorm_rpow_inv
import Theorems.hex_1b.hex_94.Thm_GroundTheory_Global_HeckeCharacter_norm_coeffTerm_le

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
theorem _root_.solution {s : ℂ} (hs : 1 < s.re) :
    Summable fun I ↦ ‖χ.coeffTerm s I‖ :=
  (summable_absNorm_rpow_inv hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) χ.norm_coeffTerm_le
end GroundTheory.Global.HeckeCharacter
