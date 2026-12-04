-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.Core.rowAct_weyl_mem_span_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:47.529331+00:00
-- url     : https://prove2.me/submissions/f19e6d2a-ef87-44fd-84c2-62cd7a2f4779

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c2.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylEqSpanInt
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Theorems.hex_b5.hex_6d.Thm_Formalism_L2_G_RelativeIndexFlags_Core_int_comp
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_41.hex_2a.Thm_Formalism_GM_GammaExpansion_IsPD_add
import Theorems.hex_d1.hex_a5.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_add
import Theorems.hex_6c.hex_4d.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_zero
import Theorems.hex_84.hex_2e.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_add
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_3c.hex_3a.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_zero
import Theorems.hex_da.hex_ae.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_add
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5d.hex_27.Thm_Formalism_L2_G_RelativeIndexFlags_Core_weyl_eq_span_int
import Theorems.hex_9e.hex_cf.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_add
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_5d.hex_c3.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_add
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_f1.hex_2a.Thm_Formalism_MainNotions_LemmaBAlt_HomD_add
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
import Theorems.hex_4a.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_zero
import Theorems.hex_ee.hex_b8.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_add
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_61.hex_ce.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags
namespace Formalism.L2.G.RelativeIndexFlags.Core
theorem _root_.solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] (m : ℕ) (ν : Fin (m + 1) → ℕ)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (a : Kf) (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) O)
    (hf : f ∈ weyl O (m + 1) (m + 1) le_rfl ν) :
    a • rowAct Kf g (map (algebraMap O Kf) f) ∈ Submodule.span O
      ((fun f0 : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℤ => a • rowAct Kf g (map (Int.castRingHom Kf) f0)) ''
        (weyl ℤ (m + 1) (m + 1) le_rfl ν : Set (MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℤ))) := by
  rw [weyl_eq_span_int] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f0, hf0, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨f0, hf0, ?_⟩
    show _ = a • rowAct Kf g (map (algebraMap O Kf) (map (Int.castRingHom O) f0))
    rw [MvPolynomial.map_map, int_comp]
  | zero => rw [map_zero, map_zero, smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, map_add, smul_add]; exact add_mem hx hy
  | smul c x _ hx =>
    have e1 : map (algebraMap O Kf) (c • x) = algebraMap O Kf c • map (algebraMap O Kf) x := by
      rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
    rw [e1, map_smul, smul_comm, algebraMap_smul]
    exact Submodule.smul_mem _ c hx
end Formalism.L2.G.RelativeIndexFlags.Core
