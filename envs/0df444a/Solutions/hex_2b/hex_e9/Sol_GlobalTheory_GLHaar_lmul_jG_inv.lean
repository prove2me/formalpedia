-- Prove2me | solution 1 for GlobalTheory.GLHaar.lmul_jG_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:01:19.146385+00:00
-- url     : https://prove2.me/submissions/0f05ee30-7562-419e-9324-8f934ef854b5

import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarGLRealPointsDensityDetInv
import Theorems.hex_18.hex_19.Thm_GlobalTheory_GLHaar_lmul_lmul
import Theorems.hex_53.hex_4c.Thm_GlobalTheory_GLHaar_lmul_one
import Theorems.hex_38.hex_b7.Thm_GlobalTheory_GLHaar_jG_mul
import Theorems.hex_6e.hex_5e.Thm_GlobalTheory_GLHaar_jG_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.GLHaar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
open scoped ENNReal NNReal
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.GLHaar
theorem _root_.solution (g : glG E a) (x : Lie E a) : lmul (jG g) (lmul (jG g⁻¹) x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← lmul_lmul, ← jG_mul, mul_inv_cancel, jG_one, lmul_one]
  rfl
end GlobalTheory.GLHaar
