-- Prove2me | solution 1 for GroundTheory.PAdicHodge.IsPerfectoidField.thetaBDeRhamPlusField_wittToBDeRhamPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:43:45.564979+00:00
-- url     : https://prove2.me/submissions/2aa49b38-ee75-4162-bb2c-547ef6a5b462

import Mathlib
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_9a.hex_c1.Def_GroundTheory_PAdicHodge_ThetaPlus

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
open Ideal WittVector IsLocalRing
open GroundTheory.PAdicHodge.IsPerfectoidField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger K) p)
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔹" => BDeRhamPlus (normInteger K) p
namespace GroundTheory.PAdicHodge.IsPerfectoidField
theorem _root_.solution [CharZero K] (x : 𝕎𝒪♭) :
    thetaBDeRhamPlusField p (wittToBDeRhamPlus 𝒪 p x) = (θ x : K) := by
  simp only [thetaBDeRhamPlusField, RingHom.comp_apply, thetaBDeRhamPlus_wittToBDeRhamPlus]
  exact (awayEquiv (K := K) p).commutes (θ x)
end GroundTheory.PAdicHodge.IsPerfectoidField
