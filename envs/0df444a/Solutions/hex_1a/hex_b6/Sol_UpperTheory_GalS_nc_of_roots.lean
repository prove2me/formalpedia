-- Prove2me | solution 1 for UpperTheory.GalS.nc_of_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:54:11.104354+00:00
-- url     : https://prove2.me/submissions/ca846ba9-96f1-4f46-a9c4-f2701ac0cc02

import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
import Definitions.hex_a4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleBranchingIffIsBranching
import Definitions.hex_80.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeLocalGlobal
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeParameterSquarefree
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_1e.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_CardRootsBar
import Theorems.hex_7d.hex_17.Thm_UpperTheory_GalS_om_gen_inj
import Theorems.hex_f0.hex_c2.Thm_UpperTheory_GalS_om_pow
import Theorems.hex_71.hex_b9.Thm_UpperTheory_GalS_card_rootsBar
import Theorems.hex_5c.hex_b7.Thm_DiscreteGroups_sglob_DzType_big_of_le_nV
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_77.hex_53.Thm_GlobalTheory_Compare_TeichmullerRoots_card_rootsBar
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_6b.hex_17.Thm_GlobalTheory_TameLabels_card_rootsBar
import Theorems.hex_f7.hex_32.Thm_GlobalTheory_TameLabels_normV_eq_of_split
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_45.hex_f3.Thm_UpperTheory_GalS_thr_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open UpperTheory UpperTheory.GalS
namespace UpperTheory.GalS
theorem _root_.solution {D : D7} (P : PairedCharacterCondition.Pend D) (k : Fin 2) (w : PlE D.host) (hw : w ∈ placesOver D.host.E (D.host.g k))
    (y : D.naut.LP w) (hm : D.naut.mono0 y) (hdeg : (D.naut.items₂ k w y).natDegree = D.naut.lpDim y)
    (hle : D.naut.lpDim y ≤ D.R.nV)
    (hnz : haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
      ∀ x ∈ Formalism.CyclotomicNorms.rootsBar (D.naut.items₂ k w y), x ≠ 0)
    (hrep : haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
      ∀ x, x ::ₘ {x} ≤ Formalism.CyclotomicNorms.rootsBar (D.naut.items₂ k w y) → x ^ (D.host.g k - 1) = 1) :
    Nc D.nd D.naut y := by
  classical
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  refine ⟨fun σ hσ hwild => ?_, hm, fun γ hγ z hz => ?_⟩
  · rw [P.inertiaCharpoly_eigenvalues k w hw _ hdeg σ hσ,
      Multiset.map_congr rfl (fun x hx => by rw [P.om_wild k w hw x (hnz x hx) σ hwild, C_1]),
      Multiset.map_const', Multiset.prod_replicate, card_rootsBar, hdeg]
  · rw [P.inertiaCharpoly_eigenvalues k w hw _ hdeg γ hγ.1, thr_split (D.host.g_prime k) hw (D.nd.g_split k) (DiscreteGroups.sglob.DzType.big_of_le_nV D k hle)] at hz
    set M := Formalism.CyclotomicNorms.rootsBar (D.naut.items₂ k w y) with hM
    have e : (M.map fun x => X - C (P.om k w x γ)).prod = ((M.map fun x => P.om k w x γ).map fun c => X - C c).prod := by
      rw [Multiset.map_map]; rfl
    rw [e, ← count_roots, roots_multiset_prod_X_sub_C] at hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 (Multiset.count_pos.1 (by omega : 0 < Multiset.count z (M.map fun x => P.om k w x γ)))
    rw [Multiset.count_map_eq_count _ _ (fun a ha b hb h => om_gen_inj P k w hw hγ (hnz a ha) (hnz b hb) h) x hx] at hz
    rw [GlobalTheory.TameLabels.normV_eq_of_split (D.host.g_prime k) (D.nd.g_split k) hw]
    exact om_pow P k w hγ.1 (hnz x hx) _ (hrep x (Multiset.le_count_iff_replicate_le.1 hz))
end UpperTheory.GalS
