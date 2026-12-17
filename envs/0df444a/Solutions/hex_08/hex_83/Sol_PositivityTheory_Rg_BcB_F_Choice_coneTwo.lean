-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Choice.coneTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:30:13.62367+00:00
-- url     : https://prove2.me/submissions/9e8af449-280b-43e7-a0b8-687fd9dee1b7

import Definitions.hex_d2.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ShufStd
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Definitions.hex_b0.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ValEqCard
import Theorems.hex_15.hex_6e.Thm_PositivityTheory_Rg_BcB_F_Choice_StandardSymmetricSums_lOf_eq
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Choice
open StandardSymmetricSums
namespace PositivityTheory.Rg.BcB.F.Choice
theorem _root_.solution : ConeTwo := by
  intro n x _ hx
  have hx' : ∀ p q : Fin n, p < q → x q + 2 ≤ x p := hx
  unfold Cone
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have hi' := i.isLt; have hj' := j.isLt
    rw [lOf_eq, lOf_eq]
    have c1 : loF n i < loF n j := show i.val < j.val by omega
    have c4 : hiF n j < hiF n i := show n - 1 - j.val < n - 1 - i.val by omega
    have := hx' _ _ c1; have := hx' _ _ c4; linarith
  · have hi' := i.isLt
    rw [lOf_eq]
    have c : loF n i < hiF n i := show i.val < n - 1 - i.val by omega
    have := hx' _ _ c; linarith
end PositivityTheory.Rg.BcB.F.Choice
