-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures.basConj_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:34:43.586237+00:00
-- url     : https://prove2.me/submissions/43a93c86-f9c8-4da6-800e-6d2525e0aab0

import Mathlib
import Definitions.hex_57.hex_16.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedKfin
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_55.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SymplecticTensorMeasures

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures
theorem _root_.solution {X : ThetaX D} {T : ThetaTied D X} {Wl : WeilTied D X T} (K : KfinTied Wl) (V : HSp D) (hV : V.SigOK) :
    (basConj K V hV).P.val * (K.bas V).map (cE D) = K.bas V := by
  set Q := Matrix.nonsingInvUnit (K.bas V) (K.bas_unit V hV)
  have h : (basConj K V hV).P * Matrix.GeneralLinearGroup.map (cE D) Q = Q := inv_mul_cancel_right Q _
  exact congrArg Units.val h
end GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures
