-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FirstChernComparison.dd_dxi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:18:05.530523+00:00
-- url     : https://prove2.me/submissions/54eabf9d-b305-4e64-81b8-1e096ed5a94c

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
import Theorems.hex_ec.hex_de.Thm_CrystallineSemistableComparison_PAlg_dp_fil_pfil
import Theorems.hex_5a.hex_6c.Thm_CrystallineSemistableComparison_PAlg_dpow_dxi
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstChernComparison
open CrystallineSemistableComparison.CH
universe w w' u v u' v' u'' v''
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.FirstChernComparison
theorem _root_.solution (k : Bool) (A : PAlg l) (n m : ℕ) : (DD k A n).dpow m (A.dxi n 1) = A.dxi n m := by
  cases k
  · exact A.dpow_dxi n m
  · have h := (A.dp_fil_pfil n).2 (A.dxi n 1) (Ideal.subset_span ⟨1, le_rfl, rfl⟩) (n := m)
    exact h.trans (A.dpow_dxi n m)
end GlobalTheory.CompanionTheory.FirstChernComparison
