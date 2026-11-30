-- Prove2me | solution 1 for GlobalTheory.T.chern_curvature_hermitian_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:09:49.854133+00:00
-- url     : https://prove2.me/submissions/ff2051db-c788-47a4-af23-40994676d0d2

import Mathlib
import Definitions.hex_df.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormula
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_b8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernCurvatureHermitianFormulaStatement
import Theorems.hex_42.hex_5e.Thm_GlobalTheory_CurvConstVec_form_curv_const_vec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {K : (ι → ℂ) → Matrix n n ℂ} {z : ι → ℂ}, MContDiffAt 2 K z → (∀ᶠ x in 𝓝 z, (K x).IsHermitian) → IsUnit (K z).det → ∀ (ξ : ι → ℂ) (v : n → ℂ), form (K z) (curv K z ξ ξ *ᵥ v) v = form (K z) (conn K z ξ *ᵥ v) (conn K z ξ *ᵥ v) - GlobalTheory.ddbar (fun x => form (K x) v v) z ξ ξ := by
  first | exact @GlobalTheory.CurvConstVec.form_curv_const_vec | exact GlobalTheory.CurvConstVec.form_curv_const_vec | (intros; apply GlobalTheory.CurvConstVec.form_curv_const_vec <;> assumption)
end _root_.GlobalTheory.T
