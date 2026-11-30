-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem.Lin_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:25:02.956993+00:00
-- url     : https://prove2.me/submissions/0bbf3ff8-32b7-45ef-b54f-122c2fad1bb0

import Definitions.hex_45.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeCut
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_63.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGRawSmooth
import Definitions.hex_eb.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeVLem
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner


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
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
theorem _root_.solution (v : PiLp 2 (fun _ : Fin (Module.finrank ℂ Wq) => Wp)) (A : Wq →L[ℂ] Wp) :
    Lin v A = inner ℂ v (B.hsVec A) := rfl
end Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
