-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.BlowupChart.restrictIdeal_strictTransform_coordIdeal_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:40:33.533081+00:00
-- url     : https://prove2.me/submissions/d6f0654d-efff-4f3f-b8d5-672e1e6e6ed0

import Mathlib
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Theorems.hex_03.hex_d8.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_saturation_coordIdeal_of_ne
import Theorems.hex_f8.hex_92.Thm_FunctorialResolution_Blowup_exceptionalIdeal_eq_comap
import Theorems.hex_aa.hex_40.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_comap_coordIdeal_of_not_mem
import Theorems.hex_11.hex_3c.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_exceptionalIdeal
import Theorems.hex_5e.hex_bd.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_saturation
import Theorems.hex_c1.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_strictTransform_eq_saturation
import Theorems.hex_ec.hex_b3.Thm_P2M_FunctorialResolution_EmbeddedResolution_quasiCompact_saturation__restrictIdeal_8f040416f821


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.BlowupChart
variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleChart p U m} {S : Finset (Fin m)} {s : Fin m}
namespace FunctorialResolution.EmbeddedResolution.BlowupChart
theorem _root_.solution (B : BlowupChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (strictTransformι π Z D)]
    (hs : s ∈ S) (hZ : restrictIdeal Z U = c.coordIdeal S)
    (j : Fin m) (hj : j ∉ S)
    (hD : restrictIdeal D U = c.coordIdeal {j}) :
    restrictIdeal (Blowup.strictTransform π Z D) B.domain = B.chart.coordIdeal {j} := by
  have hqc : QuasiCompact (saturationι (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (strictTransformι π Z D))
  have hjs : j ≠ s := by
    rintro rfl
    exact hj hs
  have hE : restrictIdeal (Z.comap π) B.domain = B.chart.coordIdeal {s} := by
    have h := B.restrictIdeal_exceptionalIdeal Z hs hZ
    rwa [Blowup.exceptionalIdeal_eq_comap] at h
  have hDrestrict : restrictIdeal (D.comap π) B.domain = B.chart.coordIdeal {j} :=
    B.restrictIdeal_comap_coordIdeal_of_not_mem D j hj hD
  have hq := quasiCompact_saturationι_restrictIdeal (Z.comap π) (D.comap π) B.domain
  rw [hE, hDrestrict] at hq
  have := hq
  rw [strictTransform_eq_saturation, restrictIdeal_saturation (Z.comap π) (D.comap π) B.domain,
    hE, hDrestrict]
  exact B.chart.saturation_coordIdeal_of_ne j s hjs
end FunctorialResolution.EmbeddedResolution.BlowupChart
