-- Prove2me | solution 1 for Formalism.L2.DIV.du_gLat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:54:53.61641+00:00
-- url     : https://prove2.me/submissions/8f58e291-f817-4b0a-a332-deba279352a6

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_f5.hex_e4.Thm_Formalism_L2_DIV_du_mem_gLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (g h : GL (Fin n) K) (M : Submodule (𝓞 K) (Fin n → K)) :
    gLat g (gLat h M) = gLat (g * h) M := by
  ext x
  rw [du_mem_gLat, du_mem_gLat, du_mem_gLat, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_rev]
end Formalism.L2.DIV
