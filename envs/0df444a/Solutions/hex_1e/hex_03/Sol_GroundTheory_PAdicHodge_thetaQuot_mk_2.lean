-- Prove2me | solution 2 for GroundTheory.PAdicHodge.thetaQuot_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:32.249339+00:00
-- url     : https://prove2.me/submissions/065a5016-0491-4e20-9454-a3cdc5cf2d44

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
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
open IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable (p : ℕ) [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
theorem solution (n : ℕ) (x : 𝔹) :
    thetaQuot p n (Ideal.Quotient.mk _ x) = thetaAlgHom p x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
