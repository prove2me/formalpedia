-- Prove2me | solution 1 for GlobalTheory.IdeleTate.Count.absFin_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:15:22.964848+00:00
-- url     : https://prove2.me/submissions/b8ef4121-d7ba-4cc6-abee-514d0b924c65

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
import Theorems.hex_b8.hex_1e.Thm_GlobalTheory_IdeleTate_Count_absFin_mul
import Theorems.hex_64.hex_6e.Thm_GlobalTheory_IdeleTate_Count_absFin_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleTate GlobalTheory.IdeleTate.Count
open GlobalTheory.Doubling GlobalTheory.IdeleDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.IdeleTate.Count
theorem _root_.solution (a : (AE F E)ˣ) : 0 < absFin F E a := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have := absFin_mul a a⁻¹
  rw [mul_inv_cancel, absFin_one, h, zero_mul] at this
  exact one_ne_zero this
end GlobalTheory.IdeleTate.Count
