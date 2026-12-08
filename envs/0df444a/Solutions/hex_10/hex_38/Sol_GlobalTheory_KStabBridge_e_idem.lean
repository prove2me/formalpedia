-- Prove2me | solution 1 for GlobalTheory.KStabBridge.e_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:22:59.945492+00:00
-- url     : https://prove2.me/submissions/69c469a7-6655-4294-9110-f4d6e52be5a6

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Theorems.hex_08.hex_f9.Thm_GlobalTheory_KStabBridge_compFin_e_ne
import Theorems.hex_13.hex_0c.Thm_GlobalTheory_KStabBridge_e_mul_of_supp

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
theorem _root_.solution (v : Pl D) :
    (singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E)) * (singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E)) =
      singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E) :=
  e_mul_of_supp v _ fun _ hw => compFin_e_ne hw
end GlobalTheory.KStabBridge
