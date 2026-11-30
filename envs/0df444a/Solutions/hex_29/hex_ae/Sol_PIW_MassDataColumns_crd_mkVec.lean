-- Prove2me | solution 1 for PIW.MassDataColumns.crd_mkVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:06:42.776167+00:00
-- url     : https://prove2.me/submissions/97885e64-d474-4b1f-b064-cb932542cbaa

import Definitions.hex_8e.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjWeightVectorZero
import Definitions.hex_e9.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_FirstProjMkVecEqMulVec
import Theorems.hex_79.hex_63.Thm_PIW_MassDataColumns_firstProj_mkVec_eq_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
variable (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (Idx D.R.rS D.R.k) (FpX X p))
namespace PIW.MassDataColumns
theorem _root_.solution (w : Idx D.R.rS D.R.k → FpX X p) : crd X p θ Q (mkVec X p θ Q w) = w := by
  unfold crd
  rw [firstProj_mkVec_eq_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
end PIW.MassDataColumns
