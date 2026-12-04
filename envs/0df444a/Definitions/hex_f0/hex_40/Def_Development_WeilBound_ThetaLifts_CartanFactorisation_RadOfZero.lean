-- Prove2me | Definitions.hex_f0.hex_40.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RadOfZero
-- name    : Development_WeilBound_ThetaLifts_CartanFactorisation_RadOfZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T20:47:28.110482+00:00
-- url     : https://prove2.me/theorems/f04034c6-6c7d-5f9b-820a-eedf1abe63d6
-- title:
--   Rad Of Zero
-- statement:
--   Definitions and structural lemmas for Rad Of Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/RadOfZero.lean

import Definitions.hex_12.hex_e5.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_SpanOrbitStab
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKF
open scoped InnerProductSpace
open Abs
section
variable {Q : Type} [AddCommGroup Q] [Module ℂ Q] (β : Q →ₗ⋆[ℂ] Q →ₗ[ℂ] ℂ)
def QR : Type := Q ⧸ LinearMap.ker β
instance : AddCommGroup (QR β) := inferInstanceAs (AddCommGroup (Q ⧸ LinearMap.ker β))
instance : Module ℂ (QR β) := inferInstanceAs (Module ℂ (Q ⧸ LinearMap.ker β))
def mkR : Q →ₗ[ℂ] QR β := (LinearMap.ker β).mkQ
end
end PositivityTheory.ThKF
end


