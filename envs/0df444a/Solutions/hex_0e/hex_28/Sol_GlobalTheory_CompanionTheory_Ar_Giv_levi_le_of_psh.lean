-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.levi_le_of_psh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:47:58.263547+00:00
-- url     : https://prove2.me/submissions/5c1cb9c5-dc50-427a-918a-18833026fa57

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_7c.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BdryIsAnalyticSubsetInteriorEmpty
import Definitions.hex_ad.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHoldsStatement
import Definitions.hex_c4.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformEnergyBoundOfSectionStatement
import Definitions.hex_ac.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedMeasureConvergenceSnc
import Theorems.hex_d3.hex_19.Thm_ReciprocityTheory_AnForm_M_potential_contDiffAt_chart
import Theorems.hex_15.hex_8a.Thm_ReciprocityTheory_AnForm_P_TailChernBound_levi_lin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.AnalyticLimit (UIData KaehlerForm TailLogBound greenEp secNorm potForm
  mixedForms restForms restrictForms curForms IsSmoothPotForm IsBoundedPotForm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (A : FinHolAtlas e X) (Θ P : LocPot X) (hΘ : IsPotential A Θ)
    (hP : IsPotential A P) (K : ℝ) (h : IsPsh A (Θ.rsmul K + P.rsmul (-1))) (x : X) (j : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) (h1 : (A.chart j).symm y ∈ Θ.U x)
    (h2 : (A.chart j).symm y ∈ P.U x) (w : Fin e → ℂ) :
    levi (P.φ x ∘ (A.chart j).symm) y w ≤ K * levi (Θ.φ x ∘ (A.chart j).symm) y w := by
  have c1 := potential_contDiffAt_chart hΘ x j hy h1
  have c2 := potential_contDiffAt_chart hP x j hy h2
  have h0 : 0 ≤ levi (fun z => K * (Θ.φ x ∘ (A.chart j).symm) z +
      (-1) * (P.φ x ∘ (A.chart j).symm) z) y w := h x j y ⟨hy, ⟨h1, h2⟩⟩ w
  rw [TailChernBound.levi_lin K (-1) c1 c2 w] at h0
  linarith
end GlobalTheory.CompanionTheory.Ar.Giv
