-- Prove2me | solution 1 for GlobalTheory.SepRows.parRow_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:01:59.586241+00:00
-- url     : https://prove2.me/submissions/edbe8ee3-e5f0-4a15-b09c-5c3bb227b3aa

import Mathlib
import Definitions.hex_8d.hex_83.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OffQOfSizeRows
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BesselFormsTrivialNeBot
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Theorems.hex_4f.hex_ae.Thm_GlobalTheory_ChiGrid_parV_zero
import Theorems.hex_0b.hex_98.Thm_GlobalTheory_Grid_parV_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SepRows
theorem _root_.solution (D : D7) (C : ℝ) : parRow D C 0 = parB (Ptw D) 0 :=
  funext fun τ => congrArg dualPar (parV_zero D C (Nat.zero_le _) τ)
end GlobalTheory.SepRows
