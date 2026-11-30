-- Prove2me | solution 1 for GlobalTheory.LKLoc.GLOneUnit.nv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:35:03.457648+00:00
-- url     : https://prove2.me/submissions/dff6e07b-e731-4a04-95c5-1c93e7dc1374

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NvEqOneOfIsCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
noncomputable section
open GlobalTheory GlobalTheory.LKLoc GlobalTheory.LKLoc.GLOneUnit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)
namespace GlobalTheory.LKLoc.GLOneUnit
theorem _root_.solution (g : GL (Fin 1) (Kn p K r)) :
    nv p K r g = ‖(((g : Matrix (Fin 1) (Fin 1) (Kn p K r)) 0 0 : Kn p K r) : PadicAlgCl p)‖ := by
  show ‖((((GeneralLinearGroup.det g : (Kn p K r)ˣ) : Kn p K r) : PadicAlgCl p))‖ = _
  rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
end GlobalTheory.LKLoc.GLOneUnit
