-- Prove2me | solution 1 for GlobalTheory.LKRes.Model.frobQ_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:33:01.717142+00:00
-- url     : https://prove2.me/submissions/3f2a8cf8-63a3-4104-a6b3-bad45160b937

import Mathlib
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Theorems.hex_e7.hex_09.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsFrob_isFrobOn
import Theorems.hex_3d.hex_c5.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isFrob_frobK
import Theorems.hex_1b.hex_1e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_residue_cardinality_base_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.Model
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace GlobalTheory.LKRes.Model
theorem _root_.solution (r : ℕ) (b : Qr p r) (hb : ‖(b : PadicAlgCl p)‖ ≤ 1) :
    ‖((frobQ p r b : Qr p r) : PadicAlgCl p) - (b : PadicAlgCl p) ^ p‖ < 1 := by
  have h := (isFrob_frobK (p := p) (K := Q0 p) inferInstance).isFrobOn r b b.2 hb
  rw [show qK p (Q0 p) = p from residue_cardinality_base_field] at h
  exact h
end GlobalTheory.LKRes.Model
