-- Prove2me | solution 1 for GlobalTheory.Proof.theta_zero_one_lower_vanish.inv_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:46.545083+00:00
-- url     : https://prove2.me/submissions/1fd98c7a-bf2e-4917-8fda-10da6894417e

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneLowerVanish

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.theta_zero_one_lower_vanish
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {n : ℕ}
namespace GlobalTheory.Proof.theta_zero_one_lower_vanish
theorem _root_.solution {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.BlockTriangular id) :
    T⁻¹.BlockTriangular id := by
  by_cases hu : IsUnit T.det
  · letI := invertibleOfIsUnitDet T hu
    exact blockTriangular_inv_of_blockTriangular hT
  · rw [nonsing_inv_apply_not_isUnit _ hu]
    exact fun _ _ _ => rfl
end GlobalTheory.Proof.theta_zero_one_lower_vanish
