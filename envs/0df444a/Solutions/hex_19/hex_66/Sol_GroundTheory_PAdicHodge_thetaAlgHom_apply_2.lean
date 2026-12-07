-- Prove2me | solution 2 for GroundTheory.PAdicHodge.thetaAlgHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:55.834236+00:00
-- url     : https://prove2.me/submissions/c123b4e1-cb64-4041-a900-6f6cf6fcdd96

import Mathlib
import Definitions.hex_9a.hex_c1.Def_GroundTheory_PAdicHodge_ThetaPlus
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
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
variable (p : ℕ) [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
theorem solution (x : 𝔹) :
    thetaAlgHom p x = IsPerfectoidField.thetaBDeRhamPlusField p x := by 
  rfl
