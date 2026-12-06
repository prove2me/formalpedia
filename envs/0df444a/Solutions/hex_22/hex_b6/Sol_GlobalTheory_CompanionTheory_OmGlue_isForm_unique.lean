-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OmGlue.isForm_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:35:31.801329+00:00
-- url     : https://prove2.me/submissions/7b4f7aa7-726f-4f3a-ac61-3710cd0d871b

import Mathlib
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_f5.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovGlue
import Definitions.hex_aa.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupH0NormalCoboundary
import Definitions.hex_2d.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmMapEqMOm
import Definitions.hex_1f.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorId
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentativeRestrict
import Definitions.hex_49.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineSmoothFormsBijective
import Theorems.hex_28.hex_34.Thm_GlobalTheory_CompanionTheory_OmGlue_lifts_nonempty
import Theorems.hex_be.hex_26.Thm_GlobalTheory_CompanionTheory_OmGlue_rep_unique
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_88.hex_cc.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_unique
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmGlue
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {K : Type} [CommRing K] {Z : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.OmGlue
theorem _root_.solution (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens) {a : ℕ} {g₀ : Sec q V} {g : Fin a → Sec q V}
    {c c' : HV q V a a} (h : IsForm q V g₀ g c) (h' : IsForm q V g₀ g c') : c = c' := by
  obtain ⟨Λ⟩ := lifts_nonempty q V
  exact rep_unique (A := (inU q V).ι ⋙ thA (smFun Z q)) ((thFil (smFun Z q) (a : ℤ)).res (inU q V).ι)
    ((thFil (smFun Z q) ((a : ℤ) + 1)).res (inU q V).ι) (h Λ) (h' Λ)
end GlobalTheory.CompanionTheory.OmGlue
