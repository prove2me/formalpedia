-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_mem_pr_homog_b150ce438c0c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:13:20.380646+00:00
-- url     : https://prove2.me/submissions/dcd90b3f-5468-4325-bd48-7c32fcda05b0

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_4f.hex_6b.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_3917f1320904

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
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution {q : Ideal A} {d : ℕ} {g : MvPolynomial (Fin m) R} (hg : g.IsHomogeneous d) :
    g ∈ pr c t q ↔ eval₂Hom c t g ∈ q := by
  rw [mem_pr]
  refine ⟨fun h => by simpa [homogeneousComponent_of_mem hg] using h d, fun h e => ?_⟩
  rw [homogeneousComponent_of_mem hg]
  split_ifs
  · exact h
  · simp
end ChowFormHeightComparison₂.CF.A
