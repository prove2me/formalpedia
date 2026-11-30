-- Prove2me | solution 1 for GlobalTheory.T.exists_eisensteinPow_smul_monodromy_mem_breuilKisin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:08:28.496329+00:00
-- url     : https://prove2.me/submissions/ceb1d9e5-8041-4456-9fb4-55ccc9d65b1a

import Mathlib
import Definitions.hex_b0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEisensteinPowSmulMonodromyMemBreuilKisin
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_83.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEisensteinPowSmulMonodromyMemBreuilKisinStatement
import Theorems.hex_4b.hex_51.Thm_GlobalTheory_BK_exists_pow_E_smul_EN_mem_Man


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] (P : PhiMod O K l e a ι), ∃ n : ℕ, ∀ m ∈ P.M, E K l e ^ n • P.EN m ∈ P.Man := by
  first | exact @GlobalTheory.BK.exists_pow_E_smul_EN_mem_Man | exact GlobalTheory.BK.exists_pow_E_smul_EN_mem_Man | (intros; apply GlobalTheory.BK.exists_pow_E_smul_EN_mem_Man <;> assumption)
end _root_.GlobalTheory.T
