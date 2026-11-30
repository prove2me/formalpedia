-- Prove2me | solution 1 for CoverDenseAlt.Met.wt_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:10:45.124307+00:00
-- url     : https://prove2.me/submissions/8dafa2dc-0c39-474a-98a8-f414cfc4a8f5

import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_ae.hex_60.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_RhoEventually
import Theorems.hex_55.hex_58.Thm_CoverDenseAlt_Met_evp_cont
import Theorems.hex_99.hex_af.Thm_CoverDenseAlt_Met_chi_cont
import Theorems.hex_27.hex_97.Thm_CoverDenseAlt_Met_chi_zero
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_fd.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_chi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Met
open GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace CoverDenseAlt.Met
theorem _root_.solution (c : (k : K) → J k) (P : MvPolynomial ((k : K) → J k) ℤ) {w : (Σ k, J k) → ℂ}
    (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) : ContinuousAt (wt c P) w := by
  by_cases hc : ∀ k, w ⟨k, c k⟩ ≠ 0
  · exact (continuousAt_const.max ((chi_cont c hw).sub continuousAt_const)).mul (evp_cont c P hc).norm
  · have h1 : ∀ᶠ v in 𝓝 w, chi c v < 1 / 2 :=
      (chi_cont c hw).eventually_lt continuousAt_const (by rw [chi_zero hc]; norm_num)
    refine (continuousAt_const (y := (0 : ℝ))).congr (h1.mono fun v hv => ?_)
    show 0 = wt c P v
    rw [wt, max_eq_left (by linarith), zero_mul]
end CoverDenseAlt.Met
