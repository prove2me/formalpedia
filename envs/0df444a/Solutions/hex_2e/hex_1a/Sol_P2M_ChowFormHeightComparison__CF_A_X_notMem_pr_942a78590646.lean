-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_X_notMem_pr_942a78590646
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:35:37.109121+00:00
-- url     : https://prove2.me/submissions/cbede9bc-57d7-4328-8b2e-41dd29bea995

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_3a.hex_71.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_homog_b150ce438c0c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution (hk : t k = 1) (q : Ideal A) [hq : q.IsPrime] : X k ∉ pr c t q := by
  rw [mem_pr_homog (isHomogeneous_X R k), eval₂Hom_X', hk]
  exact (Ideal.ne_top_iff_one q).1 hq.ne_top
end ChowFormHeightComparison₂.CF.A
