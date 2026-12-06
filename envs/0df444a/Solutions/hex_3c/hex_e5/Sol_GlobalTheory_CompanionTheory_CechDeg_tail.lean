-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechDeg.tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:33:50.775266+00:00
-- url     : https://prove2.me/submissions/5bb293b4-c73d-4495-b041-aee00868444c

import Mathlib
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_dd.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
import Definitions.hex_25.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CocycleZero
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_28.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIff
import Definitions.hex_f5.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovGlue
import Theorems.hex_8e.hex_eb.Thm_GlobalTheory_CompanionTheory_CechDeg_D_sh
import Theorems.hex_1b.hex_30.Thm_GlobalTheory_CompanionTheory_CechDeg_D_un
import Theorems.hex_da.hex_1d.Thm_GlobalTheory_CompanionTheory_CechDeg_un_sh
import Theorems.hex_c9.hex_cb.Thm_GlobalTheory_CompanionTheory_CechDeg_vanish
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_23.hex_8b.Thm_GlobalTheory_CompanionTheory_TowerEnd_vanish
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechDeg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w w'
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.CechDeg
theorem _root_.solution (K : DCx.{w} R) (a n : ℕ) (h : Ex K a) (hn : n ≤ a) (x : ∀ p q, K.X p q) (hx : x ∈ K.T n)
    (hD : K.D x = 0) (h0 : ∀ q, x 0 q = 0) :
    ∃ y : ∀ p q, K.X p q, (∀ p q, p + q + 1 ≠ n → y p q = 0) ∧ (∀ q, y 0 q = 0) ∧ K.D y = x := by
  cases n with
  | zero =>
    have hx0 : x = 0 := by
      funext p q
      rcases p with _ | p
      · exact h0 q
      · exact hx (p + 1) q (by omega)
    exact ⟨0, fun _ _ _ => rfl, fun _ => rfl, by rw [map_zero, hx0]⟩
  | succ m =>
    obtain ⟨z, hz, hDz⟩ := vanish (shC K) a m h.sh (by omega) (sh K x) (fun p q hpq => hx (p + 1) q (by omega))
      (by rw [D_sh K x h0, hD]; rfl)
    refine ⟨un K z, fun p q hpq => ?_, fun q => rfl, ?_⟩
    · rcases p with _ | p
      · rfl
      · exact hz p q (by omega)
    · rw [D_un, hDz, un_sh K x h0]
end GlobalTheory.CompanionTheory.CechDeg
