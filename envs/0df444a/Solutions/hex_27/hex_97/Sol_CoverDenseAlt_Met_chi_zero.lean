-- Prove2me | solution 1 for CoverDenseAlt.Met.chi_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:45:46.4573+00:00
-- url     : https://prove2.me/submissions/9e031446-a194-4587-b906-2e11ed9c794c

import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_ae.hex_60.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_RhoEventually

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
theorem _root_.solution {c : (k : K) → J k} {w : (Σ k, J k) → ℂ} (h : ¬ ∀ k, w ⟨k, c k⟩ ≠ 0) : chi c w = 0 := by
  push Not at h
  obtain ⟨k, hk⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, norm_zero, zero_div])
end CoverDenseAlt.Met
