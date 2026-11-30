-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_HeightEvaluation_N_mul_ubar_c1bd1cb6defd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:19:37.987452+00:00
-- url     : https://prove2.me/submissions/a9988b24-6df0-4d56-9adb-5213f0754892

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_1a.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShOfPower
import Definitions.hex_38.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotOfPower
import Definitions.hex_ff.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_TotSumLineF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace HeightEvaluation
theorem _root_.solution (d : IndexData) (u : Idx d → ℚ) (τ : Fin d.f) :
    (d.N : ℝ) * ubar d (uR d u) τ = ∑ i : Fin d.N, (u (τ, i) : ℝ) := by
  have hN : (d.N : ℝ) ≠ 0 := by
    have := d.two_le_N
    exact_mod_cast (show d.N ≠ 0 by omega)
  unfold ubar uR
  field_simp
end HeightEvaluation
end GroundTheory.Heights₂.Heights.TheoremB
