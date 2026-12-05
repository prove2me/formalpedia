-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QredFlat.B_shD
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:55:25.461884+00:00
-- url     : https://prove2.me/submissions/ccba55ed-6822-4f40-862b-e95e508d0888

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat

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
theorem solution (L : Cx.{1} W) (n : ℕ) (y : L.X n) (hy : y ∈ L.B n) : ∃ t : Sh L n, sdL L n t = y := by
  cases n with
  | zero => exact ⟨PUnit.unit, (show y = 0 from hy).symm⟩
  | succ n =>
    obtain ⟨g, rfl⟩ := hy
    exact ⟨g, rfl⟩
