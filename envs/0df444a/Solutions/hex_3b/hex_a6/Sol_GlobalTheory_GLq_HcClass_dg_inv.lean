-- Prove2me | solution 1 for GlobalTheory.GLq.HcClass.dg_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:56:49.254211+00:00
-- url     : https://prove2.me/submissions/af674c60-cb39-469a-adfb-5901f98d4033

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionRestrictionIsClassFunction
import Theorems.hex_1e.hex_43.Thm_GlobalTheory_GLq_HcClass_dg_mul
import Theorems.hex_42.hex_22.Thm_GlobalTheory_GLq_HcClass_dg_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial GlobalTheory.GLm.ParBasic
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HcClass
variable {g : ℕ} [Fact g.Prime]
variable {a b : ℕ}
namespace GlobalTheory.GLq.HcClass
theorem _root_.solution (u : Gn g a) (v : Gn g b) : (dg u v)⁻¹ = dg u⁻¹ v⁻¹ := by
  symm
  rw [eq_inv_iff_mul_eq_one, dg_mul, inv_mul_cancel, inv_mul_cancel, dg_one]
end GlobalTheory.GLq.HcClass
