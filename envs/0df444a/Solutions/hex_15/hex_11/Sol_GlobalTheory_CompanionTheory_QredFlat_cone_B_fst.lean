-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QredFlat.cone_B_fst
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:59:02.08221+00:00
-- url     : https://prove2.me/submissions/618fb82b-1769-48c9-84f7-196ee36bbdf1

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
theorem solution {K L : Cx.{1} W} (f : Cx.Hom K L (RingHom.id W)) (n : ℕ) (v : (cone f).X n)
    (hv : v ∈ (cone f).B n) : v.1 ∈ K.B n := by
  cases n with
  | zero =>
    have h : v = 0 := hv
    rw [h]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨g, rfl⟩ := hv
    exact ⟨g.1, rfl⟩
