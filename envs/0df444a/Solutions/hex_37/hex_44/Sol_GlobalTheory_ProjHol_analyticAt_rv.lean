-- Prove2me | solution 1 for GlobalTheory.ProjHol.analyticAt_rv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:51:44.015101+00:00
-- url     : https://prove2.me/submissions/b7ba7be4-dba1-4dac-a3fc-8dccd700f67f

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart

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
open GlobalTheory GlobalTheory.ProjHol
variable {N : ℕ}
variable {φ ψ : ℂ → (Sp ℂ ⟶ PSpace ℂ N)}
namespace GlobalTheory.ProjHol
theorem _root_.solution (hφ : IsHolTo (Set.univ : Set ℂ) φ) {z : ℂ} {i : Fin (N + 1)} (h : InChart (φ z) i)
    (j : Fin (N + 1)) : AnalyticAt ℂ (fun w => rv (φ w) i j) z :=
  (hφ (chart ℂ N i) (ratio ℂ N i j)).2.analyticAt ((hφ _ (ratio ℂ N i j)).1.mem_nhds ⟨trivial, h⟩)
end GlobalTheory.ProjHol
