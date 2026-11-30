-- Prove2me | solution 1 for GlobalTheory.T.breuilKisin_section_trivialises_invertPrime_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:02:58.238793+00:00
-- url     : https://prove2.me/submissions/f68c6fa6-f69b-4a4a-b87c-218533a128f2

import Mathlib
import Definitions.hex_1b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensor
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensorStatement
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_10.hex_c5.Thm_GlobalTheory_BK_xi_trivialises_invL_S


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
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] (P : PhiMod O K l e a ι), (∀ k : ℝ, k < 1 / ((e : ℝ) * (l - 1)) → R O K l k ≤ invL l (S O K e)) ∧ ∀ w : Vec K a ι, P.xiExt w ∈ P.MMl ↔ w ∈ P.Mext (invL l (S O K e)) := by
  first | exact @GlobalTheory.BK.xi_trivialises_invL_S | exact GlobalTheory.BK.xi_trivialises_invL_S | (intros; apply GlobalTheory.BK.xi_trivialises_invL_S <;> assumption)
end _root_.GlobalTheory.T
