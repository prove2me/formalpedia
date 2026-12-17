-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums.lOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:13:30.805807+00:00
-- url     : https://prove2.me/submissions/def47681-d8a6-4efa-9bd1-966b922c6483

import Definitions.hex_d2.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ShufStd
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Definitions.hex_b0.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ValEqCard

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
open PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums
namespace PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums
theorem _root_.solution {n : ℕ} (x : Fin n → ℤ) (i : Fin (n / 2)) : lOf x i = x (loF n i) - x (hiF n i) := rfl
end PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums
