-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.actA_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:51:05.686876+00:00
-- url     : https://prove2.me/submissions/d28c999d-f535-4714-9073-4a236a3fd07f

import Definitions.hex_45.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeCut
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_63.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGRawSmooth
import Definitions.hex_eb.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeVLem
import Theorems.hex_3e.hex_90.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_op_zero_apply
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism.FourierDecayAlt.P.CutMP.Gauge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
theorem _root_.solution (d : M.Ty P → (MA.DQ P).Pr) (f : M.Ty P → MA.SmQ P.r P.TT) :
    MA.actA P (Matrix.diagonal d) f = fun ρ => (d ρ).1 (f ρ) := by
  funext ρ
  show ∑ π', (Matrix.diagonal d ρ π').1 (f π') = (d ρ).1 (f ρ)
  refine (Finset.sum_eq_single ρ (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ ρ) h)).trans ?_
  · have h0 : Matrix.diagonal d ρ b = 0 := Matrix.diagonal_apply_ne _ (Ne.symm hb)
    exact (congrArg (fun w : (MA.DQ P).Pr => w.1 (f b)) h0).trans (op_zero_apply P (f b))
  · have h1 : Matrix.diagonal d ρ ρ = d ρ := Matrix.diagonal_apply_eq _ _
    exact congrArg (fun w : (MA.DQ P).Pr => w.1 (f ρ)) h1
end Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
