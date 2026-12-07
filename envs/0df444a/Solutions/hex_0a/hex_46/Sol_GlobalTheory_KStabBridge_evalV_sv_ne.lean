-- Prove2me | solution 1 for GlobalTheory.KStabBridge.evalV_sv_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:16:30.34077+00:00
-- url     : https://prove2.me/submissions/99266f1c-7997-4073-9355-3fc2e04594d0

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Theorems.hex_37.hex_55.Thm_GlobalTheory_LatVac_evalV_singleV_ne
import Theorems.hex_85.hex_f8.Thm_GlobalTheory_SplitHeckeLabel_evalV_singleV_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KStabBridge
variable {D : D7}
namespace GlobalTheory.KStabBridge
theorem _root_.solution {v w : Pl D} (h : w ≠ v) : evalV D.host.F w (singleV D.host.F v 1) = 0 :=
  GlobalTheory.SplitIdem.evalV_singleV_ne _ _ _ h
end GlobalTheory.KStabBridge
