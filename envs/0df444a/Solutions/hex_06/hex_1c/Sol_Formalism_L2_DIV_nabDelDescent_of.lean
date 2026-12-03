-- Prove2me | solution 1 for Formalism.L2.DIV.nabDelDescent_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:12:09.304448+00:00
-- url     : https://prove2.me/submissions/79ede5d7-63dc-4317-9d8b-d09d9a9e30dd

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_ae.hex_ae.Thm_Formalism_L2_DIV_bc_map_mem
import Theorems.hex_ba.hex_ee.Thm_Formalism_L2_DIV_baseChangeStandard_holds
import Theorems.hex_27.hex_74.Thm_Formalism_L2_DIV_bc_nabStd_fg
import Theorems.hex_1f.hex_38.Thm_Formalism_L2_DIV_bc_delStd_fg
import Theorems.hex_2c.hex_c5.Thm_Formalism_L2_DIV_bc_descent_transLat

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
namespace Formalism.L2.DIV
theorem _root_.solution (h : NabDelBaseChange) : NabDelDescent := by
  intro K K' _ _ _ _ j ι _ n lam M hM F
  obtain ⟨h1, h2⟩ := h K K' j ι n lam M hM
  obtain ⟨e1, e2⟩ := baseChangeStandard_holds K K' j ι n lam
  refine ⟨⟨fun hF => ?_, fun hF => ?_⟩, ⟨fun hF => ?_, fun hF => ?_⟩⟩
  · rw [← h1]; exact bc_map_mem j hF
  · unfold nabP at hF ⊢
    rw [← e1] at hF
    exact bc_descent_transLat j lam _ (bc_nabStd_fg K lam) M F hF
  · rw [← h2]; exact bc_map_mem j hF
  · unfold delP at hF ⊢
    rw [← e2] at hF
    exact bc_descent_transLat j lam _ (bc_delStd_fg K lam) M F hF
end Formalism.L2.DIV
