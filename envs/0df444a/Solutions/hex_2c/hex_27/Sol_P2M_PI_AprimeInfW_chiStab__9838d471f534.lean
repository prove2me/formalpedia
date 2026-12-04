-- Prove2me | solution 1 for P2M_PI_AprimeInfW_chiStab__9838d471f534
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:04.297564+00:00
-- url     : https://prove2.me/submissions/f64cdb9f-2fe2-43ee-98e7-6bfb9a02f33c

import Mathlib
import Definitions.hex_77.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfStd
import Definitions.hex_2d.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpParts
import Theorems.hex_e5.hex_4e.Thm_PI_AprimeInfW_exp_block_col
import Theorems.hex_40.hex_a9.Thm_PI_AprimeInfW_expU_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Matrix Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution : ChiStab := by
  intro D X u' hb c S ι η _ _ L L₁ ctx y
  unfold chiOf
  refine (ctx.2.1.2 _).2 fun v i hi j => ?_
  show (((expU (X.B.I.ε v) (L₁ y v) : Formalism.REAL.UJ (X.B.I.ε v)) :
    (Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ)ˣ) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ) j i = _
  rw [expU_val _ _ (ctx.2.2.2.1 y v).1]
  exact exp_block_col (S v) _ (ctx.2.2.2.1 y v).2 i hi j
end PI.AprimeInfW
