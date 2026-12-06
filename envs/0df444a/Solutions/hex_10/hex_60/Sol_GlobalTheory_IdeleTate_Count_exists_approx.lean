-- Prove2me | solution 1 for GlobalTheory.IdeleTate.Count.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:27:33.147599+00:00
-- url     : https://prove2.me/submissions/5e940bac-2575-4326-9706-a20c399ae230

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
import Theorems.hex_8b.hex_51.Thm_GlobalTheory_IdeleTate_Count_exists_sub_mem_latG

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
theorem _root_.solution (z : AE F E) (n : ℕ) (hn : 0 < n) :
    ∃ x : E, ∃ y ∈ latG F E, z = inclR (F := F) (AF F) x + n • y := by
  obtain ⟨x, hx⟩ := exists_sub_mem_latG (inclR (F := F) (AF F) (n : E)⁻¹ * z)
  refine ⟨n • x, _, hx, ?_⟩
  have : (n : AE F E) * inclR (F := F) (AF F) (n : E)⁻¹ = 1 := by
    rw [← map_natCast (inclR (F := F) (E := E) (AF F)), ← map_mul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), map_one]
  rw [map_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_sub, ← mul_assoc, this]
  ring
end GlobalTheory.IdeleTate.Count
