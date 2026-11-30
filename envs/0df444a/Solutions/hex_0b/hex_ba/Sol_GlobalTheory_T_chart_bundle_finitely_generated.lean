-- Prove2me | solution 1 for GlobalTheory.T.chart_bundle_finitely_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:56:55.521276+00:00
-- url     : https://prove2.me/submissions/44807968-b5ac-469f-839e-ee52e062e1e1

import Mathlib
import Definitions.hex_27.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleFinitelyGenerated
import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_57.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleFinitelyGeneratedStatement
import Theorems.hex_0b.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Geo_chartBundle_lat_fg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GlobalTheory.CompanionTheory.Ar.Num (dotDual)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (ι : Type) (x : ι → Ω) (r : ℕ)
    (B : ChartBundle O x r (Fin r → Ω)) (c : ι), x c ≠ 0 → ∃ (n : ℕ) (s : Fin n → Fin r → Ω), (∀ k, s k ∈ B.lat c) ∧
      ∀ e ∈ B.lat c, ∃ a : Fin n → Ω, (∀ k, a k ∈ chartRing O x c) ∧ e = ∑ k, a k • s k := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Geo.chartBundle_lat_fg | exact GlobalTheory.CompanionTheory.Ar.Geo.chartBundle_lat_fg | (intros; apply GlobalTheory.CompanionTheory.Ar.Geo.chartBundle_lat_fg <;> assumption)
end _root_.GlobalTheory.T
