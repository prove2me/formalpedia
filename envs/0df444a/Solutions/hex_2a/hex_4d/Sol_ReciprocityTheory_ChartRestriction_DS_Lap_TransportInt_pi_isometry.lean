-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt.pi_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:34:26.444581+00:00
-- url     : https://prove2.me/submissions/f0206671-4b35-4473-8b9f-4e249bacbbd6

import Definitions.hex_cd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_Transport
import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_5c.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportIntA
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Theorems.hex_60.hex_a3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uw_eq_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
theorem _root_.solution {k r : ℕ} {u : Fin k → ℝ} {Vp : Type*} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
    {z : Fin (2 * r + k + 1) → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)} (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hπ : Formalism.MainNotions.S.IsHCTypeW k r z u π) : ∀ h ∈ UWset k r z, ∀ ξ : Vp, ‖π h ξ‖ = ‖ξ‖ := by
  intro h hh ξ
  obtain ⟨g, hg, hρ⟩ := hπ
  obtain ⟨h₀, hh₀, rfl⟩ := TransportGeo.uw_eq_frame hT hg hh
  exact hρ.2.2.1.2.1 h₀ hh₀ ξ
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportInt
