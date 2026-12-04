-- Prove2me | Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
-- name    : GroundTheory_PAdicHodge_BCrisNewtonFrac
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T14:30:59.368876+00:00
-- url     : https://prove2.me/theorems/558c9f59-cf7d-5654-af26-b77bb61dd5bf
-- title:
--   BCris Newton Frac
-- statement:
--   Definitions and structural lemmas for BCris Newton Frac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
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
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
def IsACrisFraction (y : PadicAlgCl p) : Prop :=
  ∃ a b : ACris ℂ_[p] p, b ≠ 0 ∧ iota ℂ_[p] p a = algClToBdR p y * iota ℂ_[p] p b
end ACris
end GroundTheory.PAdicHodge


