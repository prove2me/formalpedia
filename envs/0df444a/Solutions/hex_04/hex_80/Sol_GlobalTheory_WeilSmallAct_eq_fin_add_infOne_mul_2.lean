-- Prove2me | solution 2 for GlobalTheory.WeilSmallAct.eq_fin_add_infOne_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:14:09.716955+00:00
-- url     : https://prove2.me/submissions/8acc1e52-cfac-43ed-a650-e465e72073c4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnitaryPreservesSchwartzSupport
import Theorems.hex_97.hex_f0.Thm_GlobalTheory_WeilSmallAct_infOne_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
noncomputable section
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.WeilSmallAct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.WeilSmallAct
theorem _root_.solution (a : AF F) : a = finA F a.2 + infOne F * a := by
  rw [infOne_mul]
  change ((a.1, a.2) : Ainf F × Af F) = ((0 + a.1, a.2 + 0) : Ainf F × Af F)
  rw [zero_add, add_zero]
end GlobalTheory.WeilSmallAct
