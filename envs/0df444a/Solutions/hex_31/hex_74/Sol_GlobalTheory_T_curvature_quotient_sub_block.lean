-- Prove2me | solution 1 for GlobalTheory.T.curvature_quotient_sub_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:02:32.57248+00:00
-- url     : https://prove2.me/submissions/8d2c7159-7c18-40aa-a416-695b43454a21

import Mathlib
import Definitions.hex_46.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureQuotientSubBlock
import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_6c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureQuotientSubBlockStatement
import Theorems.hex_8f.hex_00.Thm_GlobalTheory_blockQS_curv_eq_neg_dbarHol_extFormAdj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l] {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V} (h : IsHermFrame U H) (hs : ∀ x ∈ U, IsUnit (subGram (H x)).det) (hz : z ∈ U) (ξ η : V), blockQS (curv H z ξ η) = -dbarHol (extFormAdj H) z ξ η := by
  first | exact @GlobalTheory.blockQS_curv_eq_neg_dbarHol_extFormAdj | exact GlobalTheory.blockQS_curv_eq_neg_dbarHol_extFormAdj | (intros; apply GlobalTheory.blockQS_curv_eq_neg_dbarHol_extFormAdj <;> assumption)
end _root_.GlobalTheory.T
