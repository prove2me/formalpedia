-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Pos2.isUnitarisable_twist_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:39.966625+00:00
-- url     : https://prove2.me/submissions/577ecdca-5325-4e11-b010-ebc3116c66ad

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Definitions.hex_73.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquivStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_SubquotientBounds_LeOfSubsingletonSubQuot
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos2
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
namespace PositivityTheory.RgUd.Prod.Pos2
theorem _root_.solution (hu : IsUnitarisable ρ) (χ : G →* ℂˣ) (hχ : ∀ g, χ g = 1) :
    IsUnitarisable (twist ρ χ) := by
  obtain ⟨B, h1, h2, h3⟩ := hu
  refine ⟨B, h1, h2, fun g v w => ?_⟩
  rw [twist_apply, twist_apply, hχ g, Units.val_one, one_smul, one_smul]
  exact h3 g v w
end PositivityTheory.RgUd.Prod.Pos2
