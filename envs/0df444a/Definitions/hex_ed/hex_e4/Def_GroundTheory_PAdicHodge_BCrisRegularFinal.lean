-- Prove2me | Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
-- name    : GroundTheory_PAdicHodge_BCrisRegularFinal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:11:31.531065+00:00
-- url     : https://prove2.me/theorems/ede4cdf4-b680-59e0-8260-e688c5aba795
-- title:
--   BCris Regular Final
-- statement:
--   Definitions and structural lemmas for BCris Regular Final, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegularFinal.lean

import Mathlib
import Definitions.hex_ad.hex_71.Def_GroundTheory_PAdicHodge_BCrisRegularSenTate
import Theorems.hex_35.hex_ca.Thm_GroundTheory_PAdicHodge_ACris_smulCommClass_galBAction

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
open Module
variable {p : ℕ} [hp : Fact p.Prime]
namespace ACris
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (ρ : Representation ℚ_[p] Gal(PadicAlgCl p/K) V)
def IsCrystalline : Prop :=
  letI := galBAction (K := K) hε
  haveI := smulCommClass_galBAction (K := K) hε
  IsAdmissible (BCris hε) ρ
end ACris
end GroundTheory.PAdicHodge


