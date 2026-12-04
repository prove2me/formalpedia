-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKCRT.compl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:33:53.585349+00:00
-- url     : https://prove2.me/submissions/cdacbe1b-9050-4f59-a04f-ec027b714700

import Mathlib
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_61.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZGlueA
import Definitions.hex_54.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKCRT
import Theorems.hex_a8.hex_4a.Thm_Formalism_L2_SG_Pf_AllRowsKCRT_natc
import Theorems.hex_7b.hex_62.Thm_Formalism_L2_SG_Pf_AllRowsKCRT_comp_sub
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_19.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_comp_mul
import Theorems.hex_d4.hex_86.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_comp_one
import Theorems.hex_a4.hex_4c.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_eT_of_mem
import Theorems.hex_32.hex_42.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_eT_of_not
import Theorems.hex_c4.hex_57.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_mkI_apply
import Theorems.hex_e6.hex_51.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_mkI_mem
import Theorems.hex_36.hex_3c.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_ne0
import Theorems.hex_7f.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_LatDictZ_Z5_inv_mem__9e66ed3d663d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKCRT
open NumberField Matrix IsDedekindDomain Formalism.MainNotions.S Formalism.L2.SG.Pf.unitaryCongruence
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
open LatDictZ.Z5
open Classical
namespace Formalism.L2.SG.Pf.AllRowsKCRT
theorem _root_.solution (m : ℕ) : ∃ c ∈ Formalism.UG.intAd F, 1 - eT (Tm (F := F) m) = (m : Af F) * c := by
  refine ⟨mkI (fun v => if v ∈ Tm (F := F) m then 0 else (algebraMap (𝓞 F) (v.adicCompletion F) (m : 𝓞 F))⁻¹)
    (fun v => by split_ifs with h; exacts [zero_mem _, inv_mem' h]), mkI_mem _ _, ?_⟩
  refine FiniteAdeleRing.ext (K := F) fun v => ?_
  rw [comp_sub, LatDictZ.Z5.comp_one, comp_mul, natc, mkI_apply]
  by_cases hv : v ∈ Tm (F := F) m
  · rw [eT_of_mem hv, if_pos hv, sub_self, mul_zero]
  · rw [eT_of_not hv, if_neg hv, sub_zero, mul_inv_cancel₀ (ne0 hv)]
end Formalism.L2.SG.Pf.AllRowsKCRT
