-- Prove2me | solution 1 for Formalism.L2.Col.control_phi_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:38:07.168672+00:00
-- url     : https://prove2.me/submissions/ea7e4d85-a26d-4bf5-9995-9afcb9aabca2

import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Definitions.hex_40.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiTop
import Theorems.hex_bc.hex_5f.Thm_Formalism_L2_Col_clPfT_lamGBS_symm
import Theorems.hex_95.hex_da.Thm_Formalism_L2_Col_clPfT_unitV_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_e1.hex_c6.Thm_Formalism_L2_Col_clPf_phiGSLaw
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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution : CtlPhiLaw := by
  intro E K _ _ _ _ P q ψ₀ χ k₀ rS t j n' n hq hu hj ht hn' hn γ κ hγ hκ x
  have hH : PhiGSLawHyp P q k₀ rS (k₀ + 2 * rS + 1) t j 0 n' 0 n :=
    ⟨hq, hu, hj, by omega, by omega, by omega, ht, by omega, by omega⟩
  have h := clPf_phiGSLaw hH ψ₀ χ γ.symm (Subgroup.inv_mem _ hγ) κ hκ x
  rw [h, clPfT_lamGBS_symm hq hu ψ₀ χ (k₀ := k₀) (rS := rS) (r := k₀ + 2 * rS + 1) (J := j) (n := n) (c := 0) (by omega) (by omega) (by omega) ht hγ,
    clPfT_unitV_symm (ciQ_ne_zero hu) (χ (j - 1)) (k₀ := k₀) (n := n) (c := 0) (by omega) hγ.1]
  ring
end Formalism.L2.Col
