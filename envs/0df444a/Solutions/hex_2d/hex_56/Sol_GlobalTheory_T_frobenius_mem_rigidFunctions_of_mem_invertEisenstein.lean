-- Prove2me | solution 1 for GlobalTheory.T.frobenius_mem_rigidFunctions_of_mem_invertEisenstein
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:47:53.955191+00:00
-- url     : https://prove2.me/submissions/fae0474b-bd2f-4ab6-8f2a-f8f7011ad34b

import Mathlib
import Definitions.hex_a4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMemRigidFunctionsOfMemInvertEisenstein
import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMemRigidFunctionsOfMemInvertEisensteinStatement
import Theorems.hex_24.hex_b7.Thm_GlobalTheory_BK_frob_mem_R_of_mem_invE_A


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] (k : ℝ), 1 / ((e : ℝ) * l) < k → ∀ f ∈ invE l e (A O K), frob K l f ∈ R O K l k := by
  first | exact @GlobalTheory.BK.frob_mem_R_of_mem_invE_A | exact GlobalTheory.BK.frob_mem_R_of_mem_invE_A | (intros; apply GlobalTheory.BK.frob_mem_R_of_mem_invE_A <;> assumption)
end _root_.GlobalTheory.T
