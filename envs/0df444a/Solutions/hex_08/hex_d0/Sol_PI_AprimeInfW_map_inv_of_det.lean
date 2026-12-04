-- Prove2me | solution 1 for PI.AprimeInfW.map_inv_of_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:14:14.258002+00:00
-- url     : https://prove2.me/submissions/5b5e519c-fc8e-44d6-9843-24021a695c1f

import Mathlib
import Definitions.hex_14.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_LamCut
import Definitions.hex_8d.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarMapContDiffAtBase
import Definitions.hex_c9.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfWitt
import Definitions.hex_25.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MatNDHHolds
import Definitions.hex_3c.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_LamDer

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
open MeasureTheory Topology Filter Metric NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal Formalism.MainNotions.S Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix
namespace PI.AprimeInfW
theorem _root_.solution {K L : Type} [Field K] [Field L] (f : K →+* L) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : A.det ≠ 0) : (A⁻¹).map f = (A.map f)⁻¹ := by
  have h1 : A.map f * (A⁻¹).map f = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.map_one _ (map_zero _) (map_one _)]
  exact (Matrix.inv_eq_right_inv h1).symm
end PI.AprimeInfW
