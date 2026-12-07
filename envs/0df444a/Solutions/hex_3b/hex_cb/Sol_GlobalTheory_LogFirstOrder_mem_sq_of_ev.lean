-- Prove2me | solution 1 for GlobalTheory.LogFirstOrder.mem_sq_of_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:33.682346+00:00
-- url     : https://prove2.me/submissions/eac88070-147e-4a0d-9a00-905bb1624260

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateLogNeZero
import Theorems.hex_cf.hex_48.Thm_GlobalTheory_LogFirstOrder_rhoC_ofA
import Theorems.hex_6a.hex_3a.Thm_GlobalTheory_LogFirstOrder_rhoB_toB
import Theorems.hex_e3.hex_5d.Thm_Reformulated_AutPerF_Acris_eq_zero_of_forall_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open scoped Formalism.Per
open GlobalTheory GlobalTheory.LogFirstOrder
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable (K)
variable {K}
namespace GlobalTheory.LogFirstOrder
theorem _root_.solution {L : PowerSeries ↥K.1} (h0 : PowerSeries.coeff 0 L = 0) (h1 : PowerSeries.coeff 1 L = 1)
    {x : AK K} (hx : thetaK K x = 0) (ev : Ev L x 0) : x ∈ RingHom.ker (thetaK K) ^ 2 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hx2 : rhoB K (toB K (ofA K x)) ^ 2 = 0 := by
    rw [rhoB_toB, rhoC_ofA, ← map_pow, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (RingHom.mem_ker.2 hx) 2), map_zero]
  refine eq_zero_of_forall_dvd fun r => ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, ∃ z : CK K,
      GlobalTheory.DiscEval.psum (inK K) L (toB K (ofA K x)) n - 0 = toB K ((l : CK K) ^ r * z) := ev r
  obtain ⟨z, hz⟩ := hN (N + 1 + 1) (by omega)
  have e := congrArg (rhoB K) hz
  rw [sub_zero, GlobalTheory.DiscEval.psum, Finset.sum_range_succ', Finset.sum_range_succ', h0, zero_add, h1, map_zero,
    zero_mul, add_zero, map_one, one_mul, pow_one, map_add, map_sum, Finset.sum_eq_zero, zero_add, rhoB_toB,
    rhoB_toB, rhoC_ofA, map_mul, map_pow, map_natCast] at e
  · exact ⟨_, quot_injective K e⟩
  · intro k _
    rw [map_mul, map_pow, add_assoc, pow_add, hx2, mul_zero, mul_zero]
end GlobalTheory.LogFirstOrder
