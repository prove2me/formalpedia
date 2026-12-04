-- Prove2me | solution 1 for Formalism.L2.Col.clL_ext_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:16:08.792106+00:00
-- url     : https://prove2.me/submissions/c9cccea7-ce4d-4796-b2f0-aef7e2fb3f57

import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainLawExt
import Theorems.hex_56.hex_40.Thm_Formalism_L2_Col_clL_ext_apply
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_bb.hex_31.Thm_Formalism_L2_Col_ciExtM_mul
import Theorems.hex_4d.hex_b4.Thm_Formalism_L2_Col_ciExtM_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} (c : ℕ) (κ : Sp E n ≃ₗ[E] Sp E n) : (clL_ext c κ).symm = clL_ext c κ.symm := by
  refine LinearEquiv.ext fun v => ?_
  rw [LinearEquiv.symm_apply_eq, clL_ext_apply, clL_ext_apply, Matrix.mulVec_mulVec, ← ciExtM_mul, clL_toMatrix_mul, ciExtM_one,
    Matrix.one_mulVec]
end Formalism.L2.Col
