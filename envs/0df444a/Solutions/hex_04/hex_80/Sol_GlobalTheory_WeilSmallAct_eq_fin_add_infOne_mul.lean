-- Prove2me | solution 1 for GlobalTheory.WeilSmallAct.eq_fin_add_infOne_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:08:25.614642+00:00
-- url     : https://prove2.me/submissions/97efdb1c-78f0-463b-893f-cb7a645c3116

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnitaryPreservesSchwartzSupport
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

theorem solution (a : AF F) : a = finA F a.2 + infOne F * a := by
  apply Prod.ext
  · show a.1 = 0 + (1 : Ainf F) * a.1; simp
  · show a.2 = a.2 + (0 : Af F) * a.2; simp
