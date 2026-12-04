-- Prove2me | Definitions.hex_e4.hex_b9.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunAvg
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_FunAvg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T12:00:57.069299+00:00
-- url     : https://prove2.me/theorems/e4b99ca8-b2f2-55d1-95e1-66219dc20053
-- title:
--   Fun Avg
-- statement:
--   Definitions and structural lemmas for Fun Avg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunAvg.lean

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Sph
section AvgAbs
variable {Γ : Type} [Group Γ]
def avgQ (H : Subgroup Γ) (f : Γ → ℂ) : ℂ := (H.index : ℂ)⁻¹ * ∑ᶠ q : Γ ⧸ H, f (Quotient.out q)
end AvgAbs
end PositivityTheory.Sph
end


