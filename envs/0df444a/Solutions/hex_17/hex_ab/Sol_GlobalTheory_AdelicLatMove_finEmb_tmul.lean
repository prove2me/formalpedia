-- Prove2me | solution 1 for GlobalTheory.AdelicLatMove.finEmb_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:36:33.994116+00:00
-- url     : https://prove2.me/submissions/faf5ec7b-9058-47fb-a383-63da26b91d98

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.AdelicLatMove
variable {D : D7}
namespace GlobalTheory.AdelicLatMove
theorem _root_.solution (e : D.host.E) (α : Af D.host.F) :
    finEmb D (e ⊗ₜ[D.host.F] α) = (pairA D.host.F 0 α) ⊗ₜ[D.host.F] e := rfl
end GlobalTheory.AdelicLatMove
