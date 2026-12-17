-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums.gg_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:28:41.730711+00:00
-- url     : https://prove2.me/submissions/a3025e68-6ec9-4b61-bb14-689fdc5a0e71

import Definitions.hex_d2.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ShufStd
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Definitions.hex_b0.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ValEqCard
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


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
theorem _root_.solution {n : ℕ} (x : Fin n → ℤ) (p q : Fin n) (h : p < q) : gg x p q = x p - x q := by
  unfold gg; rw [if_neg (not_lt.2 h.le), if_pos h]; ring
end PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums
