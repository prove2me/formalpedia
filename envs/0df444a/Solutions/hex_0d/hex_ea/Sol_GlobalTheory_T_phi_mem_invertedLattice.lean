-- Prove2me | solution 1 for GlobalTheory.T.phi_mem_invertedLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:11:13.85611+00:00
-- url     : https://prove2.me/submissions/17e33f89-92cd-4425-b8d0-3082a8b9ada5

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiMemInvertedLattice
import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_79.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiMemInvertedLatticeStatement
import Theorems.hex_c4.hex_01.Thm_GlobalTheory_BK_BKDat_phi_mem_MMl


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
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), ∀ v ∈ D.MMl, D.phi v ∈ D.MMl := by
  first | exact @GlobalTheory.BK.BKDat.phi_mem_MMl | exact GlobalTheory.BK.BKDat.phi_mem_MMl | (intros; apply GlobalTheory.BK.BKDat.phi_mem_MMl <;> assumption)
end _root_.GlobalTheory.T
