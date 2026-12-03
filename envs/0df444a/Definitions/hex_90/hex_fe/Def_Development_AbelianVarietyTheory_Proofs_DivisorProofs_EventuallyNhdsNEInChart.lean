-- Prove2me | Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:03:06.018162+00:00
-- url     : https://prove2.me/theorems/90feac72-c8fd-59b9-b25b-6141ecc196b1
-- title:
--   Eventually Nhds NEIn Chart
-- statement:
--   Definitions and structural lemmas for Eventually Nhds NEIn Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyNhdsNEInChart.lean

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ProjHol
variable {N : ℕ}
abbrev InChart (x : Sp ℂ ⟶ PSpace ℂ N) (i : Fin (N + 1)) : Prop := ⊤ ≤ x ⁻¹ᵁ chart ℂ N i
def rv (x : Sp ℂ ⟶ PSpace ℂ N) (i j : Fin (N + 1)) : ℂ := valAt' x (chart ℂ N i) (ratio ℂ N i j)
section Hol
variable {φ ψ : ℂ → (Sp ℂ ⟶ PSpace ℂ N)}
end Hol
end GlobalTheory.ProjHol


