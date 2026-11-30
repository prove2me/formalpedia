-- Prove2me | solution 1 for P2M_GlobalTheory_Points_continuous_iff_valAt__7307cf964ae5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:59:51.340185+00:00
-- url     : https://prove2.me/submissions/2376cbde-95d2-4a44-8d5c-19f3a92eb2db

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm.R
variable {X : Scheme.{0}}
namespace GlobalTheory.Points
theorem _root_.solution {B : Type*} [TopologicalSpace B] {e : B → (Sp ℂ ⟶ X)} :
    Continuous e ↔ ∀ U : X.Opens, IsOpen {b | ⊤ ≤ e b ⁻¹ᵁ U} ∧
      ∀ f : Γ(X, U), ContinuousOn (fun b => valAt' (e b) U f) {b | ⊤ ≤ e b ⁻¹ᵁ U} :=
  continuous_iff
end GlobalTheory.Points
