-- Prove2me | solution 1 for GlobalTheory.SmoothForms.Reduce.finHom_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:35:10.417838+00:00
-- url     : https://prove2.me/submissions/e34ad9c8-3f39-4044-8f1c-401e1a2d543c

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_2c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBound
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_SmoothForms_Reduce_eq_of_isometry_inv
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_88.hex_81.Thm_GlobalTheory_Member_finHom_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.Reduce
variable {D : D7}
namespace GlobalTheory.SmoothForms.Reduce
theorem _root_.solution (V : HSp D) (g : GA D V) :
    V.gram⁻¹.map (inclR (F := D.host.F) (Af D.host.F)) *
      Formalism.UG.cT (sigR (Af D.host.F) D.sp.cm.sig) (finHom V g⁻¹).1 *
        V.gram.map (inclR (F := D.host.F) (Af D.host.F)) = (finHom V g).1 := by
  refine eq_of_isometry_inv ?_ ?_ (GlobalTheory.Member.finHom_unitary V g⁻¹)
  · rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (gram_det_ne V).isUnit,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
end GlobalTheory.SmoothForms.Reduce
