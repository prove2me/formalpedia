-- Prove2me | solution 1 for GlobalTheory.Survey.LevelVectorSizeBounds.locK_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:18:58.346222+00:00
-- url     : https://prove2.me/submissions/f337fca7-4e2c-4423-acd3-b2b540421bc7

import Mathlib
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistedLevelValues
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LiftFormsMainTerm
import Definitions.hex_91.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LevelVectorSizeBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.LevelVectorSizeBounds
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Survey.LevelVectorSizeBounds
theorem _root_.solution {E : Type} [Field E] [NumberField E] {χ : Formalism.L2.Host.HChar E} {P : HeightOneSpectrum (𝓞 E)}
    (h : χ.UnrAt P) (a : 𝓞 E) (k : Eˣ) (hk : (k : E) = a) (ha : a ∉ P.asIdeal) : χ.locK P k = 1 := by
  refine h _ ?_
  show Valued.v (((k : E)) : P.adicCompletion E) = 1
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hk]
  have := (P.valuation_eq_one_iff_notMem (K := E) (r := a)).2 ha
  exact this
end GlobalTheory.Survey.LevelVectorSizeBounds
