-- Prove2me | solution 1 for GlobalTheory.T.chart_open_mem_cover_of_O1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:05:40.235308+00:00
-- url     : https://prove2.me/submissions/b6dd7a9c-3a88-494d-8be9-82eccfcd6b7f

import Mathlib
import Definitions.hex_98.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartOpenMemCoverOfO1
import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_91.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartOpenMemCoverOfO1Statement
import Theorems.hex_29.hex_b4.Thm_GlobalTheory_CompanionTheory_ConeWchMem_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] {X : Scheme.{0}} (D : E.LineData X) (N : ℕ) (i : X ⟶ PSpace K N),
    IsTautologicalLineAt D N i → ∀ j, wch i j ∈ 𝒱D D := by
  first | exact @GlobalTheory.CompanionTheory.ConeWchMem.main | exact GlobalTheory.CompanionTheory.ConeWchMem.main | (intros; apply GlobalTheory.CompanionTheory.ConeWchMem.main <;> assumption)
end _root_.GlobalTheory.T
