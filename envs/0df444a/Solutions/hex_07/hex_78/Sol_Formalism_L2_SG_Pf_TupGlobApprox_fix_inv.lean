-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupGlobApprox.fix_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:08:37.941045+00:00
-- url     : https://prove2.me/submissions/efd91f75-a8e1-428e-8210-18722b97fe62

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_f5.hex_cb.Thm_Formalism_L2_SG_Pf_PCount_isLo_inv
import Theorems.hex_4d.hex_f6.Thm_Formalism_L2_SG_Pf_ProdEApprox_fix_pat
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_7e.hex_a9.Thm_P2M_Formalism_L2_SG_Pf_PCount_det_lo__b36284fb18a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount
variable {K : Type*} [CommRing K]
variable {n : ℕ}
namespace Formalism.L2.SG.Pf.TupGlobApprox
theorem _root_.solution {σ : Fin n → Fin n} (hσ : ∀ a, σ (σ a) = a) {ν : Fin n → K} (hν : ∀ a, IsUnit (ν a))
    {x w : Matrix (Fin n) (Fin n) K} (hx : IsLo x) (hw : IsUp w) (h : x * mono σ ν * w = mono σ ν) :
    IsLo x⁻¹ ∧ (∀ i j, σ j < σ i → x⁻¹ i j = 0) ∧ x * x⁻¹ = 1 := by
  have hdx : IsUnit x.det := by rw [det_lo' hx]; exact isUnit_one
  have e1 : x⁻¹ * mono σ ν = mono σ ν * w := by
    calc x⁻¹ * mono σ ν = x⁻¹ * (x * mono σ ν * w) := by rw [h]
      _ = mono σ ν * w := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdx, Matrix.one_mul]
  exact ⟨isLo_inv hx, fix_pat hσ ν hν (fun i j hij => hw.2 j i hij) e1, Matrix.mul_nonsing_inv _ hdx⟩
end Formalism.L2.SG.Pf.TupGlobApprox
