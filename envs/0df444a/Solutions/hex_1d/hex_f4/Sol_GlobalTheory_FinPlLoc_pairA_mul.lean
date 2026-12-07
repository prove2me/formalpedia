-- Prove2me | solution 1 for GlobalTheory.FinPlLoc.pairA_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:02:06.307606+00:00
-- url     : https://prove2.me/submissions/c8810280-07a6-4102-a981-cb7172bd11ae

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FinPlLoc
variable {D : D7}
namespace GlobalTheory.FinPlLoc
theorem _root_.solution (a b : Af D.host.F) : pairA D.host.F 0 (a * b) = pairA D.host.F 0 a * pairA D.host.F 0 b := by
  exact Prod.ext (α := Ainf D.host.F) (β := Af D.host.F) (mul_zero (0 : Ainf D.host.F)).symm rfl
end GlobalTheory.FinPlLoc
