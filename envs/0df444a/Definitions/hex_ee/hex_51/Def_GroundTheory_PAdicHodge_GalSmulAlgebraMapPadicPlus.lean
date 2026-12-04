-- Prove2me | Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
-- name    : GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T14:31:54.503779+00:00
-- url     : https://prove2.me/theorems/ee51928e-9a8a-59d0-a448-f04f9927e7ed
-- title:
--   Gal Smul Algebra Map Padic Plus
-- statement:
--   Definitions and structural lemmas for Gal Smul Algebra Map Padic Plus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/GalSmulAlgebraMapPadicPlus.lean

import Mathlib
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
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
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
section Algebra
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
end Algebra
section Invariants
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
end Invariants
end ACris
end GroundTheory.PAdicHodge


