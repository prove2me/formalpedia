-- Prove2me | solution 1 for GlobalTheory.SubQuotCurv.line_bundle_curvature_subquotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:03:03.41127+00:00
-- url     : https://prove2.me/submissions/cf7cf079-eeff-4c64-bab1-77798b159be6

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionBlocksHermitianFrameStatement
import Definitions.hex_16.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleCurvatureFormulaStatement
import Definitions.hex_73.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleCurvatureFormulaStatement
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingTorsionPointsStatement
import Definitions.hex_6c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureQuotientSubBlockStatement
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarExtensionFormZeroStatement
import Definitions.hex_17.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovDelHolExtensionZeroStatement
import Definitions.hex_69.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernFormsStatement
import Definitions.hex_99.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceNonnegOfPosFrameStatement
import Definitions.hex_34.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceWedgeSelfEqZeroStatement
import Definitions.hex_91.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubBundleCurvatureRankOneStatement
import Definitions.hex_ed.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTwoDdcExtTraceStatement
import Definitions.hex_69.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatement
import Theorems.hex_e8.hex_32.Thm_GlobalTheory_T_sub_bundle_curvature_rank_one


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
noncomputable section
open GlobalTheory GlobalTheory.SubQuotCurv
namespace GlobalTheory.SubQuotCurv
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l] {U : Set V} {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V} (h : IsPosFrame U H) (hz : z ∈ U) (hm : Fintype.card m = 1) (hl : Fintype.card l = 1) (hg : ∀ ξ η, curv (gramS H) z ξ η = blockSS (H z) (curv H z ξ η) + wedgeAntiHol (secondFormAdj H z) (secondForm H z) ξ η) (hc : ∀ ξ η, chernOne H z ξ η = chernOne (gramS H) z ξ η + chernOne (gramQ H) z ξ η) (u : m → ℂ) (hu : u ≠ 0) (ξ η : V), chernOne (gramS H) z ξ η = lineCurv H z (incl m l *ᵥ u) ξ η - extTrace H z ξ η ∧ chernOne (gramQ H) z ξ η = chernOne H z ξ η - lineCurv H z (incl m l *ᵥ u) ξ η + extTrace H z ξ η :=
  GlobalTheory.T.sub_bundle_curvature_rank_one
end GlobalTheory.SubQuotCurv
