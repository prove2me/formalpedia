-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.COU.bd_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:59:51.718479+00:00
-- url     : https://prove2.me/submissions/02f25dc8-fc86-49ea-a4e0-e0196a79316b

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_55.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnEqZeroOfDegreeZero
import Theorems.hex_54.hex_a1.Thm_GlobalTheory_CompanionTheory_PairMult_COU_bd_apply
import Theorems.hex_47.hex_9f.Thm_GlobalTheory_CompanionTheory_PairMult_COU_lift_mem
import Theorems.hex_d2.hex_e3.Thm_GlobalTheory_CompanionTheory_PairMult_COU_supp_iff
import Theorems.hex_78.hex_52.Thm_GlobalTheory_CompanionTheory_PairMult_COU_ann_supp
import Theorems.hex_9a.hex_44.Thm_GlobalTheory_CompanionTheory_PairMult_COU_ann_zero
import Theorems.hex_f8.hex_0c.Thm_GlobalTheory_CompanionTheory_PairMult_COU_cre_supp
import Theorems.hex_35.hex_89.Thm_CompanionTheory_D_LK_bd_apply
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9a.hex_14.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cp_jacobi
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_d_sq
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sum_cp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.COU
open GlobalTheory.CompanionTheory.PairMult
open GlobalTheory.CompanionTheory.RealMult (cp)
open GlobalTheory.CompanionTheory.RealMult.BdSqProof (d_sq sum_cp cp_jacobi)
open CompanionTheory.D.LK (Pos key)
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.PairMult.COU
theorem _root_.solution (E1 E2 : Fin n → Fin n → Module.End ℂ V) {S : Lt n → Prop}
    (hS : ∀ i j k, S i → S j → cq i j k ≠ 0 → S k) {x : Cq n V} (hx : SuppQ S x) :
    SuppQ S (bdq E1 E2 x) := by
  rw [bd_apply, supp_iff]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => lift_mem _ (ann_supp i hx)) ?_
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun k _ => ?_)
  by_cases hc : cq i j k = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  by_cases hi : S i
  · by_cases hj : S j
    · exact Submodule.smul_mem _ _ (cre_supp (hS i j k hi hj hc) (ann_supp j (ann_supp i hx)))
    · rw [ann_zero (ann_supp i hx) hj, map_zero, smul_zero]
      exact Submodule.zero_mem _
  · rw [ann_zero hx hi, map_zero, map_zero, smul_zero]
    exact Submodule.zero_mem _
end GlobalTheory.CompanionTheory.PairMult.COU
