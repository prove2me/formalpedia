-- Prove2me | solution 1 for GlobalTheory.SepRows.Gap.ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:02:22.236419+00:00
-- url     : https://prove2.me/submissions/be411add-32b7-4790-9594-a53d90bfaab6

import Mathlib
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_a7.hex_49.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OwnPrimeIntegralOfBqd
import Definitions.hex_2e.hex_53.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunKit
import Definitions.hex_8d.hex_83.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OffQOfSizeRows
import Theorems.hex_38.hex_bd.Thm_GlobalTheory_SepRows_offQ_of_sizeRows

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
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable (G : GridData L sc)
variable {G} (W : G.Weil)
namespace GlobalTheory.SepRows
namespace Gap
theorem _root_.solution {Q : GP} (hs : SizeGap) (h : Gap Q) : Ev Q := fun ε _ _ => by
  obtain ⟨x, hx⟩ := hs ε
  exact ⟨x, fun D large₂ e a b T L μ0 hL G W M hM => h D (offQ_of_sizeRows b) (hx D large₂ e a b) T L μ0 hL _ rfl G W M hM⟩
end Gap
end GlobalTheory.SepRows
