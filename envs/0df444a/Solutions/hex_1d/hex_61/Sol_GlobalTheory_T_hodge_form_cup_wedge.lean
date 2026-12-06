-- Prove2me | solution 1 for GlobalTheory.T.hodge_form_cup_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:50:37.865847+00:00
-- url     : https://prove2.me/submissions/0ae63338-1b4d-4713-a22d-f327a79112c2

import Mathlib
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFormCupWedge
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_50.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFormCupWedgeStatement
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_CompanionTheory_CoordRes_main
import Theorems.hex_42.hex_4b.Thm_GlobalTheory_CompanionTheory_GrForm_main
import Theorems.hex_15.hex_72.Thm_GlobalTheory_CompanionTheory_GrVB_main
import Theorems.hex_aa.hex_6a.Thm_GlobalTheory_CompanionTheory_KFin_main
import Theorems.hex_85.hex_3e.Thm_GlobalTheory_CompanionTheory_LocBC_main
import Theorems.hex_bd.hex_b9.Thm_GlobalTheory_CompanionTheory_OmCup_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (a b c : ℕ) (h : a + b = c)
    (eA : CrystallineSemistableComparison.HT.Hdg q a a ≃ₗ[K] OmU q ⊤ a) (eB : CrystallineSemistableComparison.HT.Hdg q b b ≃ₗ[K] OmU q ⊤ b) (eC : CrystallineSemistableComparison.HT.Hdg q c c ≃ₗ[K] OmU q ⊤ c),
    CrystallineSemistableComparison.Om.L2.IsOmT q a eA → CrystallineSemistableComparison.Om.L2.IsOmT q b eB → CrystallineSemistableComparison.Om.L2.IsOmT q c eC → ∀ x y,
      eC (CrystallineSemistableComparison.HT.cupH q h h x y) = wedgeOm K (Sec q ⊤) h (eA x) (eB y) := by
  first | exact @GlobalTheory.CompanionTheory.OmCup.main | exact GlobalTheory.CompanionTheory.OmCup.main | (intros; apply GlobalTheory.CompanionTheory.OmCup.main <;> assumption)
end _root_.GlobalTheory.T
