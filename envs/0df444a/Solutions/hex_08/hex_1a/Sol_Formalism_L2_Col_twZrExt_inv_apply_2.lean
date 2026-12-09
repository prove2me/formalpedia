-- Prove2me | solution 2 for Formalism.L2.Col.twZrExt_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:38:01.803099+00:00
-- url     : https://prove2.me/submissions/c0e4b4bc-3261-443d-aae9-1e72a3b67323

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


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
variable {k : Type} [Field k] {n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (g : (Fin n → k) ≃ₗ[k] (Fin n → k)) (v : Fin (n + c) → k) :
    (twZrExt (c := c) g)⁻¹ v = twZrMap g.symm.toLinearMap v := rfl
end Formalism.L2.Col
