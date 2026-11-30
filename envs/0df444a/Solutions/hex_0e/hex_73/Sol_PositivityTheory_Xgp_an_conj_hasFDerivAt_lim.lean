-- Prove2me | solution 1 for PositivityTheory.Xgp.an_conj.hasFDerivAt_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:48:30.325624+00:00
-- url     : https://prove2.me/submissions/0363a1b5-ab74-4dd5-aebb-a3d6f1257aba

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.an_conj
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Xgp.an_conj
theorem _root_.solution {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {f : ℝ → E → F} {g : E → F} {g' : E → E →L[ℝ] F}
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ U, DifferentiableAt ℝ (f t) z)
    (h0 : TendstoLocallyUniformlyOn f g (𝓝[>] 0) U)
    (h1 : TendstoLocallyUniformlyOn (fun t => fderiv ℝ (f t)) g' (𝓝[>] 0) U) {z : E} (hz : z ∈ U) :
    HasFDerivAt g (g' z) z := by
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[>] (0 : ℝ)) (f := f)
    (f' := fun t => fderiv ℝ (f t)) ?_ ?_ ?_
  · have := tendstoLocallyUniformlyOn_iff_filter.1 h1 z hz
    rwa [hU.nhdsWithin_eq hz] at this
  · filter_upwards [hf.prod_mk (hU.mem_nhds hz)] with p hp
    exact (hp.1 p.2 hp.2).hasFDerivAt
  · filter_upwards [hU.mem_nhds hz] with y hy using h0.tendsto_at hy
end PositivityTheory.Xgp.an_conj
