-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CechPts.map_aug
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:08:25.331842+00:00
-- url     : https://prove2.me/submissions/cf0d6961-7893-42ce-b66a-a9b35b8c45b1

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_6a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompOfCechPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechPts
open CategoryTheory.Limits
variable {Y X : Scheme.{0}} (f : Y ⟶ X)
theorem solution {k : ℕ} {U : Scheme.{0}} (z : Sx (cech f) k U) :
    Sx.map (cechAug f) z = baseOf f z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
