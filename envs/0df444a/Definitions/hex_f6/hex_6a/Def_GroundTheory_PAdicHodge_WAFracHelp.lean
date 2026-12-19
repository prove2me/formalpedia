-- Prove2me | Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
-- name    : GroundTheory_PAdicHodge_WAFracHelp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:08:36.649012+00:00
-- url     : https://prove2.me/theorems/f66a0240-725a-5670-af5c-52375a84b076
-- title:
--   WAFrac Help
-- statement:
--   Definitions and structural lemmas for WAFrac Help, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracHelp.lean

import Mathlib
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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
namespace GroundTheory.PAdicHodge
namespace WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
abbrev radPhi : Set.Ioo (0 : ℝ) 1 := (𝔽).rootRadius (rhoMid p)
section Points
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
end Points
end WAFrac
end GroundTheory.PAdicHodge


