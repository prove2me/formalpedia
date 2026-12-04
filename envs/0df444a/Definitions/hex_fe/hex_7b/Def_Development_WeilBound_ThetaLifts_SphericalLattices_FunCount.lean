-- Prove2me | Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:00:42.555524+00:00
-- url     : https://prove2.me/theorems/fe7bb813-6846-5075-9dad-83924c407e3d
-- title:
--   Fun Count
-- statement:
--   Definitions and structural lemmas for Fun Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean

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
section Count
variable {G : Type} [Group G]
def orb (H : Subgroup G) (y : G) : Set (G ⧸ H) := {c | ∃ a ∈ H, c = ((a * y : G) : G ⧸ H)}
def dblK (K : Subgroup G) (x : G) : Set G := {y | ∃ a ∈ K, ∃ b ∈ K, y = a * x * b}
def cosT (P K : Subgroup G) (x : G) : Set (G ⧸ (P ⊓ K)) := {d | ∃ p ∈ P, p ∈ dblK K x ∧ d = (p : G ⧸ (P ⊓ K))}
end Count
end PositivityTheory.Sph
end


