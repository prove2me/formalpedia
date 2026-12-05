-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QredFlat.redg_surj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:29:29.848019+00:00
-- url     : https://prove2.me/submissions/6cdeb356-83de-453f-beba-707127861d2c

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
import Theorems.hex_a8.hex_1c.Thm_GlobalTheory_CompanionTheory_QredFlat_prj_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
variable {l : ℕ}
theorem solution (L : Cx.{1} W) {b m : ℕ} (h : b ≤ m) (i : ℕ) : Function.Surjective ((redg l L h).f i) := by
  intro z
  obtain ⟨y, rfl⟩ := prj_surj (l := l) L b i z
  exact ⟨(prj l L m).f i y, rfl⟩
