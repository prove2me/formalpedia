-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FirstChernComparison.dxi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:18:08.58251+00:00
-- url     : https://prove2.me/submissions/7ce398df-3211-43d1-bcfe-393727af706f

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs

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
theorem _root_.solution (k : Bool) (A : PAlg l) (n : ℕ) : A.dxi n 1 ∈ JJ k A n :=
  fil_le k A n (Ideal.subset_span ⟨1, le_rfl, rfl⟩)
end GlobalTheory.CompanionTheory.FirstChernComparison
