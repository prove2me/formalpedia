-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_isConjInvariantH_constShift_71247cd1805f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:32:18.889319+00:00
-- url     : https://prove2.me/submissions/fd582e87-6860-4d14-b9d9-9c77609b2e2c

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
import Theorems.hex_ff.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_constShift_h_0be041660da2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {A : HermLine ι} (hA : IsConjInvariantH A) (η : ℝ) :
    IsConjInvariantH (HermLine.constShift A η) := by
  intro z
  rw [constShift_h, constShift_h, hA z]
end GroundTheory.Heights₂.Heights.HilbertSamuel
