-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerEx.exists_theta_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:51:33.419586+00:00
-- url     : https://prove2.me/submissions/bf8ab560-c196-4381-9b33-723ff143d9f4

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Definitions.hex_8c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueLiftOfNilpotent
import Definitions.hex_7d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleRootExt
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_31.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompletionComplete
import Definitions.hex_62.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplNonZeroDivisor
import Definitions.hex_27.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PfOfIsCompl
import Definitions.hex_36.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSpanIffOfBijective
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_19.hex_c7.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_surjective_fontaineTheta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerEx
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TowerEx
theorem _root_.solution (w : Ainf l) (y : OC l) (h : theta0 l w - y ∈ Ideal.span {(l : OC l)}) :
    ∃ w' : Ainf l, theta0 l w' = y ∧ w'.coeff 0 = w.coeff 0 := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h
  obtain ⟨v, rfl⟩ := IsPerfectoidField.surjective_fontaineTheta (K := ℂ_[l]) l c
  refine ⟨w - (l : Ainf l) * v, ?_, ?_⟩
  · rw [map_sub, map_mul, map_natCast, ← hc]; ring
  · have hl : (l : Ob l) = 0 := (base l).natCast_l
    rw [← WittVector.constantCoeff_apply, map_sub, map_mul, map_natCast, hl, zero_mul, sub_zero,
      WittVector.constantCoeff_apply]
end GlobalTheory.CompanionTheory.TowerEx
