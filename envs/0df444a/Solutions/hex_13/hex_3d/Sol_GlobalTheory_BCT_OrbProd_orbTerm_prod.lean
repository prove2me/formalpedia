-- Prove2me | solution 1 for GlobalTheory.BCT.OrbProd.orbTerm_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:40:35.50784+00:00
-- url     : https://prove2.me/submissions/a23c0e30-e1c0-4385-adb9-b0fac709f7e8

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConstStatement
import Definitions.hex_08.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageProdMulEqMulStatement
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Theorems.hex_ce.hex_37.Thm_GlobalTheory_BCT_OrbProd_relIndex_prod_prod
import Theorems.hex_4b.hex_a8.Thm_GlobalTheory_BCT_OrbProd_prod_inf_prod
import Theorems.hex_a0.hex_dc.Thm_GlobalTheory_BCT_OrbProd_twCent_prod
import Theorems.hex_4e.hex_2c.Thm_GlobalTheory_BCT_OrbProd_map_conj_prod
import Theorems.hex_fd.hex_e4.Thm_GlobalTheory_BCT_OrbProd_cptPart_prod
import Theorems.hex_83.hex_8b.Thm_GlobalTheory_BCT_OrbProd_avg_comp_equiv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_11.hex_db.Thm_GlobalTheory_T_subgroupAverage_prod_mul_eq_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.OrbProd
variable {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G']
namespace GlobalTheory.BCT.OrbProd
theorem _root_.solution (θ : G →* G) (θ' : G' →* G') (K : Subgroup G) (K' : Subgroup G') (δ : G) (δ' : G')
    (f : G → ℂ) (f' : G' → ℂ) (x : G) (x' : G')
    (hf : (rStab fun k : K => f ((x * k)⁻¹ * δ * θ (x * k))).index ≠ 0)
    (hf' : (rStab fun k : K' => f' ((x' * k)⁻¹ * δ' * θ' (x' * k))).index ≠ 0) :
    orbTerm (θ.prodMap θ') (K.prod K') (δ, δ') (fun y => f y.1 * f' y.2) (x, x') =
      orbTerm θ K δ f x * orbTerm θ' K' δ' f' x' := by
  unfold orbTerm
  rw [twCent_prod, map_conj_prod, prod_inf_prod, cptPart_prod, relIndex_prod_prod, Nat.cast_mul,
    mul_mul_mul_comm]
  congr 1
  have hA := GlobalTheory.T.subgroupAverage_prod_mul_eq_mul K K' (fun k : K => f ((x * k)⁻¹ * δ * θ (x * k)))
    (fun k : K' => f' ((x' * k)⁻¹ * δ' * θ' (x' * k))) hf hf'
  rw [← hA, ← avg_comp_equiv (Subgroup.prodEquiv K K')]
  rfl
end GlobalTheory.BCT.OrbProd
