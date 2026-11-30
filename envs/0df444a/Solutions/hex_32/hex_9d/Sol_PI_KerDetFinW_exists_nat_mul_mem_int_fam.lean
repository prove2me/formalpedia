-- Prove2me | solution 1 for PI.KerDetFinW.exists_nat_mul_mem_int_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T09:54:50.463558+00:00
-- url     : https://prove2.me/submissions/5ff2982d-ab06-4e4f-b485-7298d5bafbf1

import Mathlib
import Definitions.hex_c3.hex_c2.Def_Formalism_PeriodIntegrals_KerIso
import Definitions.hex_06.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DeterminantKernelFiniteness_ExistsNatMulMemFracFam
import Theorems.hex_30.hex_6e.Thm_PI_KerDetFinW_natCast_mem_int
import Theorems.hex_35.hex_45.Thm_PI_KerDetFinW_exists_nat_mul_mem_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open PI PI.KerDetFinW
open PI.KerIso
namespace PI.KerDetFinW
theorem _root_.solution {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    (f : ι → K) : ∃ N : ℕ, 0 < N ∧ ∀ i, (N : K) * f i ∈ (algebraMap (𝓞 K) K).range := by
  choose d hd0 hd using fun i => exists_nat_mul_mem_int (f i)
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => hd0 i, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [hc, Nat.cast_mul, mul_comm (d i : K), mul_assoc]
  exact mul_mem (natCast_mem_int c) (hd i)
end PI.KerDetFinW
