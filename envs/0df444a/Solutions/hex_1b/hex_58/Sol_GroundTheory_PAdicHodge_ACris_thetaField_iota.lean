-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.thetaField_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:40:09.378485+00:00
-- url     : https://prove2.me/submissions/017aa30c-e390-47ef-a087-12698e12d96b

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Theorems.hex_da.hex_7b.Thm_GroundTheory_PAdicHodge_ACris_thetaField_toBDeRhamPlus
import Theorems.hex_c3.hex_da.Thm_GroundTheory_PAdicHodge_ACris_exists_thetaField_iota_eq
import Theorems.hex_2c.hex_62.Thm_GroundTheory_PAdicHodge_ACris_coe_thetaZero
import Theorems.hex_31.hex_64.Thm_GroundTheory_PAdicHodge_ACris_iota_of
import Theorems.hex_87.hex_8b.Thm_GroundTheory_PAdicHodge_ACris_theta_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
variable [CharZero K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (y : ACris K p) :
    IsPerfectoidField.thetaBDeRhamPlusField p (iota K p y) = (theta K p y : K) := by
  let F : ACris K p →+* normInteger K :=
    ((IsPerfectoidField.thetaBDeRhamPlusField p).comp (iota K p)).codRestrict (normInteger K)
      fun y => by
        obtain ⟨a, ha⟩ := exists_thetaField_iota_eq (K := K) (p := p) y
        rw [RingHom.comp_apply, ha]
        exact acrisZero_le_thetaIntegral a.2
  have hF : F = theta K p := ringHom_ext fun a => Subtype.ext (by
    change IsPerfectoidField.thetaBDeRhamPlusField p (iota K p (_root_.AdicCompletion.of _ _ a)) = _
    rw [iota_of, thetaField_toBDeRhamPlus, theta_of, coe_thetaZero])
  exact congrArg Subtype.val (RingHom.congr_fun hF y)
end GroundTheory.PAdicHodge.ACris
