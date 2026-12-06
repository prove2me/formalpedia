-- Prove2me | solution 1 for GlobalTheory.T.rowLattices_mean_eq_genus_mean
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:25:19.933674+00:00
-- url     : https://prove2.me/submissions/5c557eba-008e-4457-97fa-4080e41a8d2b

import Mathlib
import Definitions.hex_f4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMean
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_54.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMeanStatement
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_83.hex_16.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovol
import Theorems.hex_ac.hex_47.Thm_Formalism_HermitianLatticesTheory_dualBasic
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_cf.hex_9e.Thm_Formalism_HermitianLatticesTheory_genusBasic_gmap_mul
import Theorems.hex_2f.hex_c7.Thm_Formalism_HermitianLatticesTheory_genusBasic_hS
import Theorems.hex_b1.hex_c2.Thm_Formalism_HermitianLatticesTheory_genusBasic_lg
import Theorems.hex_4c.hex_9d.Thm_Formalism_HermitianLatticesTheory_isomAct
import Theorems.hex_b1.hex_68.Thm_Formalism_HermitianLatticesTheory_isomAct_lattice
import Theorems.hex_ac.hex_a5.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_dual
import Theorems.hex_4d.hex_6e.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_gmap
import Theorems.hex_73.hex_07.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_locS
import Theorems.hex_0c.hex_b2.Thm_Formalism_HermitianLatticesTheory_isomAct_smul
import Theorems.hex_f9.hex_55.Thm_Formalism_HermitianLatticesTheory_locBasic_le_locS
import Theorems.hex_17.hex_2b.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_idem
import Theorems.hex_42.hex_91.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_inf
import Theorems.hex_e3.hex_cd.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_mono
import Theorems.hex_7d.hex_06.Thm_Formalism_HermitianLatticesTheory_locBasic_mem_hcompl
import Theorems.hex_ea.hex_a3.Thm_Formalism_HermitianLatticesTheory_locBasic_mem_locS
import Theorems.hex_19.hex_f1.Thm_Formalism_HermitianLatticesTheory_locDual
import Theorems.hex_ca.hex_99.Thm_Formalism_L2_Pj_unramBridge_holds
import Theorems.hex_3d.hex_9e.Thm_Formalism_MainNotions_hT_swap_zero
import Theorems.hex_c9.hex_1f.Thm_GlobalTheory_GenusSelfDual_exists_inv_one_add
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_GenusSelfDual_exists_sub_mem_locOrder
import Theorems.hex_48.hex_c8.Thm_GlobalTheory_GenusSelfDual_finite_not_isUnit_one_add_smul
import Theorems.hex_13.hex_e4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DiscriminantKernelAutomorphisms_mem_orthModIsotropicLatticePerpNegative_iff
import Theorems.hex_0d.hex_90.Thm_GlobalTheory_LeastExponentCompare_conj_iff
import Theorems.hex_31.hex_05.Thm_GlobalTheory_LocalIsomAt_exists_unitary_congr_pi
import Theorems.hex_ec.hex_b0.Thm_GlobalTheory_LocalIsomAt_infinite_norm_one
import Theorems.hex_a7.hex_74.Thm_GlobalTheory_LoopC_GlueCount_exists_eq_glue
import Theorems.hex_1b.hex_53.Thm_GlobalTheory_LoopC_GlueCount_glue_eq_of_sub_mem
import Theorems.hex_f4.hex_8d.Thm_GlobalTheory_LoopC_GlueCount_glue_mem
import Theorems.hex_0c.hex_e7.Thm_GlobalTheory_LoopC_GlueCount_int_mul
import Theorems.hex_b2.hex_b5.Thm_GlobalTheory_LoopC_GlueCount_mem_Wb_iff
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LoopC_GlueCount_smul_mem_int
import Theorems.hex_c0.hex_89.Thm_GlobalTheory_LoopC_GlueCount_star_int_mul
import Theorems.hex_dd.hex_ef.Thm_GlobalTheory_LoopC_GlueCount_sub_mem_of_glue_eq
import Theorems.hex_4b.hex_25.Thm_GlobalTheory_LoopC_GluingNum_Lsub_gmap
import Theorems.hex_85.hex_d5.Thm_GlobalTheory_LoopC_GluingNum_comap_jz_inl
import Theorems.hex_d7.hex_57.Thm_GlobalTheory_LoopC_GluingNum_comap_sup_X
import Theorems.hex_a5.hex_45.Thm_GlobalTheory_LoopC_GluingNum_exists_jz
import Theorems.hex_2a.hex_7d.Thm_GlobalTheory_LoopC_GluingNum_le_Wb_of_mem
import Theorems.hex_f9.hex_43.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_isLattice
import Theorems.hex_f4.hex_4b.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mem_glue
import Theorems.hex_51.hex_ec.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mem_glue_of_mid
import Theorems.hex_18.hex_b6.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mid_mid
import Theorems.hex_a4.hex_82.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_pair_mid
import Theorems.hex_38.hex_29.Thm_GlobalTheory_LoopC_RowGlue_Mid_mid_eq
import Theorems.hex_bc.hex_de.Thm_GlobalTheory_LoopC_RowGlue_StarStable_inv
import Theorems.hex_5b.hex_13.Thm_GlobalTheory_LoopC_RowGlue_StarStable_mem_inv
import Theorems.hex_4e.hex_0a.Thm_GlobalTheory_LoopC_RowGlue_StarStable_pow
import Theorems.hex_42.hex_6a.Thm_GlobalTheory_LoopC_RowGlue_ddS_ne_zero
import Theorems.hex_2d.hex_d9.Thm_GlobalTheory_LoopC_RowGlue_ddS_stable
import Theorems.hex_e0.hex_f5.Thm_GlobalTheory_LoopC_RowGlue_forall_sumS
import Theorems.hex_ed.hex_16.Thm_GlobalTheory_LoopC_RowGlue_glue_Lsub
import Theorems.hex_a1.hex_70.Thm_GlobalTheory_LoopC_RowGlue_glue_XLam
import Theorems.hex_77.hex_30.Thm_GlobalTheory_LoopC_RowGlue_glue_eq
import Theorems.hex_87.hex_62.Thm_GlobalTheory_LoopC_RowGlue_glue_inf_Wb
import Theorems.hex_f3.hex_43.Thm_GlobalTheory_LoopC_RowGlue_hypFrame
import Theorems.hex_c9.hex_ef.Thm_GlobalTheory_LoopC_RowGlue_iXY_mem_Wb
import Theorems.hex_3d.hex_b0.Thm_GlobalTheory_LoopC_RowGlue_mem_Wb
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_LoopC_RowGlue_mem_of_mem_sup_X
import Theorems.hex_41.hex_de.Thm_GlobalTheory_LoopC_RowGlue_zmOf_mem_Wb
import Theorems.hex_f0.hex_7b.Thm_GlobalTheory_Mass_CyclicGenus_Cyc_localise
import Theorems.hex_a6.hex_76.Thm_GlobalTheory_Mass_CyclicGenus_Cyc_smul_mem
import Theorems.hex_62.hex_75.Thm_GlobalTheory_Mass_CyclicGenus_conj_conj
import Theorems.hex_67.hex_a1.Thm_GlobalTheory_Mass_CyclicGenus_conj_isMaximal
import Theorems.hex_7e.hex_46.Thm_GlobalTheory_Mass_CyclicGenus_conj_mono
import Theorems.hex_c5.hex_0e.Thm_GlobalTheory_Mass_CyclicGenus_conj_ne
import Theorems.hex_df.hex_3a.Thm_GlobalTheory_Mass_CyclicGenus_conj_prod
import Theorems.hex_db.hex_20.Thm_GlobalTheory_Mass_CyclicGenus_cyc_of_equiv
import Theorems.hex_e2.hex_6e.Thm_GlobalTheory_Mass_CyclicGenus_equiv_of_cyc
import Theorems.hex_06.hex_f1.Thm_GlobalTheory_Mass_CyclicGenus_exists_ann
import Theorems.hex_9d.hex_35.Thm_GlobalTheory_Mass_CyclicGenus_exists_inj
import Theorems.hex_3e.hex_7c.Thm_GlobalTheory_Mass_CyclicGenus_exists_primes
import Theorems.hex_fc.hex_e6.Thm_GlobalTheory_Mass_CyclicGenus_hcompl_conj
import Theorems.hex_49.hex_a4.Thm_GlobalTheory_Mass_CyclicGenus_mem_conj
import Theorems.hex_34.hex_9b.Thm_GlobalTheory_Mass_CyclicGenus_smul_loc
import Theorems.hex_01.hex_ea.Thm_GlobalTheory_Mass_CyclicGenus_transfer
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_Mass_Hyperplane_main
import Theorems.hex_e7.hex_35.Thm_GlobalTheory_Mass_RowPerp_exists_smul_mem
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_4e.hex_ca.Thm_GlobalTheory_Mass_RowPerp_swap_mem
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_Mass_UnimodLoc_exists_basis
import Theorems.hex_13.hex_d8.Thm_GlobalTheory_Mass_UnimodLoc_exists_factor
import Theorems.hex_8c.hex_43.Thm_GlobalTheory_Mass_UnimodLoc_form_eq
import Theorems.hex_52.hex_41.Thm_GlobalTheory_Mass_UnimodLoc_mem_dualAt
import Theorems.hex_21.hex_5d.Thm_GlobalTheory_Mass_UnimodLoc_mem_locR_iff
import Theorems.hex_f2.hex_a7.Thm_GlobalTheory_MeanGenus_Lsub_congr
import Theorems.hex_12.hex_40.Thm_GlobalTheory_MeanGenus_Lsub_eq_of_latL
import Theorems.hex_ed.hex_98.Thm_GlobalTheory_MeanGenus_X_le_orth
import Theorems.hex_9a.hex_54.Thm_GlobalTheory_MeanGenus_card_fibre_orbit
import Theorems.hex_c2.hex_d7.Thm_GlobalTheory_MeanGenus_iota_cpl
import Theorems.hex_fa.hex_99.Thm_GlobalTheory_MeanGenus_mem_Lsub
import Theorems.hex_ef.hex_c8.Thm_GlobalTheory_MeanGenus_mem_gmap
import Theorems.hex_d0.hex_98.Thm_GlobalTheory_MeanGenus_stab_X
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_NormOneSplit_card_norm_classes
import Theorems.hex_32.hex_82.Thm_GlobalTheory_Published_herm_col
import Theorems.hex_99.hex_a1.Thm_GlobalTheory_SelfDualGenus_cc_mem_semiLoc
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_SelfDualGenus_herm_eq_dotProduct
import Theorems.hex_25.hex_7b.Thm_GlobalTheory_SelfDualGenus_herm_mulVec
import Theorems.hex_8a.hex_28.Thm_GlobalTheory_SelfDualGenus_locConj_locConj
import Theorems.hex_c1.hex_23.Thm_GlobalTheory_SelfDualGenus_locConj_locEmb
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_SelfDualGenus_locEmb_mem_locOrder_iff
import Theorems.hex_35.hex_a4.Thm_GlobalTheory_T_exists_frameFixing_isometry_split_rowLattice
import Theorems.hex_3a.hex_68.Thm_GlobalTheory_T_row_lattices_same_middle_conjugate_unipotent
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Geometry
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
end Geometry
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
include he
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
include he
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
include hz
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
include he hz
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
include he hz hT
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
private lemma hT_decMap_eq_add_hT_cplMap (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
    (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (w w' : (D.sp.X 0).V)
    (q q' : (D.host.E × ((Fin D.R.rS → D.host.E) × (Fin D.R.rS → D.host.E)))) :
    (VS D).hT (decMap F0 (w, q)) (decMap F0 (w', q')) =
      (D.sp.X 0).hT w w' + (VS D).hT (cplMap F0 q) (cplMap F0 q') := by
  rw [decMap_apply, decMap_apply]
  simp only [map_add, LinearMap.add_apply, iota_isom, iota_cpl he hz, hT_swap (VS D) (iota_cpl he hz w' q),
    zero_add, add_zero]
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
include he hz hT
theorem exists_ext {g} (hg : g ∈ Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT) :
    ∃ γ ∈ stabF D F0, (∀ a, γ (F0.e a) = F0.e a) ∧ Induces F0 γ g := by
  have hg' : ∀ x y, (D.sp.X 0).hT (g x) (g y) = (D.sp.X 0).hT x y := hg
  let φ := LinearEquiv.ofBijective (decMap F0) (dec_bij he hz hT)
  let G : ((D.sp.X 0).V × (D.host.E × ((Fin D.R.rS → D.host.E) × (Fin D.R.rS → D.host.E)))) ≃ₗ[D.host.E] ((D.sp.X 0).V × (D.host.E × ((Fin D.R.rS → D.host.E) × (Fin D.R.rS → D.host.E)))) :=
    g.prodCongr (LinearEquiv.refl D.host.E (D.host.E × ((Fin D.R.rS → D.host.E) × (Fin D.R.rS → D.host.E))))
  let γ : (VS D).V ≃ₗ[D.host.E] (VS D).V := φ.symm.trans (G.trans φ)
  have hγ : ∀ u, γ (decMap F0 u) = decMap F0 (G u) := by
    intro u
    have h1 : decMap F0 u = φ u := rfl
    rw [h1]
    simp only [γ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  have hG0 : ∀ q, G (0, q) = (0, q) := by
    intro q
    simp [G]
  have he' : ∀ a, F0.e a = decMap F0 (0, 0, Pi.single a 1, 0) := by
    intro a
    rw [decMap_apply, cplMap_apply]
    simp [Pi.single_apply, ite_smul]
  have hz' : F0.z = decMap F0 (0, 1, 0, 0) := by
    rw [decMap_apply, cplMap_apply]
    simp
  have hsum : ∀ w c, sumMap D F0 (w, c) = decMap F0 (w, c, 0, 0) := by
    intro w c
    rw [sumMap_apply, decMap_apply, cplMap_apply]
    simp
  have hγe : ∀ a, γ (F0.e a) = F0.e a := by
    intro a
    rw [he' a, hγ, hG0]
  have hγz : γ F0.z = F0.z := by
    rw [hz', hγ, hG0]
  have hiso : ∀ x y, (VS D).hT (γ x) (γ y) = (VS D).hT x y := by
    intro x y
    obtain ⟨⟨w, q⟩, rfl⟩ := (dec_bij he hz hT).2 x
    obtain ⟨⟨w', q'⟩, rfl⟩ := (dec_bij he hz hT).2 y
    rw [hγ, hγ]
    have hGa : ∀ w q, G (w, q) = (g w, q) := fun _ _ => rfl
    rw [hGa, hGa, hT_decMap_eq_add_hT_cplMap D F0 he hz, hT_decMap_eq_add_hT_cplMap D F0 he hz, hg']
  have hXa : ∀ j, (F0.Xa j).map (γ : (VS D).V →ₗ[D.host.E] (VS D).V) = F0.Xa j := by
    intro j
    simp only [FlagG.Xa, Submodule.map_span, Set.image_image, LinearEquiv.coe_coe, hγe]
  refine ⟨γ, ⟨hiso, hXa, hγz⟩, hγe, ?_⟩
  intro p
  obtain ⟨w, c⟩ := p
  have hh : hat g (w, c) = (g w, c) := rfl
  rw [hh, hsum, hsum, hγ]
  have hGa : G (w, c, 0, 0) = (g w, c, 0, 0) := rfl
  rw [hGa, sub_self]
  exact F0.X.zero_mem
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Geometry
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end Geometry
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Geometry
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end Geometry
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
include he
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Geometry
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {D F0}
theorem stab_orth {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ stabF D F0) {x : (VS D).V} :
    γ x ∈ orth (hS D) F0.X ↔ x ∈ orth (hS D) F0.X := by
  have hiso : ∀ a b, (hS D).hT (γ a) (γ b) = (hS D).hT a b := hγ.1
  rw [mem_orth D, mem_orth D]
  constructor
  · intro h y hy
    rw [← hiso]
    exact h _ ((stab_X hγ).2 hy)
  · intro h y hy
    obtain ⟨y', rfl⟩ : ∃ y', γ y' = y := ⟨γ.symm y, by simp⟩
    rw [hiso]
    exact h _ ((stab_X hγ).1 hy)
end Geometry
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
private lemma hT_sub_of_mem_orth_of_mem (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
    {v v' x x' : (VS D).V} (hv : v ∈ orth (hS D) F0.X) (hv' : v' ∈ orth (hS D) F0.X)
    (hx : x ∈ F0.X) (hx' : x' ∈ F0.X) :
    (VS D).hT (v - x) (v' - x') = (VS D).hT v v' := by
  have h1 : (VS D).hT x v' = 0 := (mem_orth D).1 hv' x hx
  have h2 : (VS D).hT x' v = 0 := (mem_orth D).1 hv x' hx'
  have h3 : (VS D).hT x x' = 0 := (mem_orth D).1 (X_le_orth D F0 hx') x hx
  have h4 : (VS D).hT v x' = 0 := hT_swap (VS D) h2
  simp only [map_sub, LinearMap.sub_apply, h1, h3, h4, sub_zero]
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
include he hz hT
theorem exists_res {γ} (hγ : γ ∈ stabF D F0) : ∃ g ∈ Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT, Induces F0 γ g := by
  have hγi : ∀ x y, (VS D).hT (γ x) (γ y) = (VS D).hT x y := hγ.1
  have hγz : γ F0.z = F0.z := hγ.2.2
  let φ := LinearEquiv.ofBijective (decMap F0) (dec_bij he hz hT)
  let g₀ : (D.sp.X 0).V →ₗ[D.host.E] (D.sp.X 0).V :=
    (LinearMap.fst D.host.E (D.sp.X 0).V (D.host.E × ((Fin D.R.rS → D.host.E) × (Fin D.R.rS → D.host.E)))) ∘ₗ
      (φ.symm : (VS D).V →ₗ[D.host.E] ((D.sp.X 0).V × (D.host.E × ((Fin D.R.rS → D.host.E) × (Fin D.R.rS → D.host.E))))) ∘ₗ
      (γ : (VS D).V →ₗ[D.host.E] (VS D).V) ∘ₗ (D.sp.iXY 0)
  have horth : ∀ w, γ (D.sp.iXY 0 w) ∈ orth (hS D) F0.X := fun w => (stab_orth hγ).2 (iota_orth he w)
  have hK : ∀ w, γ (D.sp.iXY 0 w) - D.sp.iXY 0 (g₀ w) ∈ F0.X := by
    intro w
    have hu : decMap F0 (φ.symm (γ (D.sp.iXY 0 w))) = γ (D.sp.iXY 0 w) := φ.apply_symm_apply _
    have hg0 : g₀ w = (φ.symm (γ (D.sp.iXY 0 w))).1 := rfl
    rw [hg0]
    generalize φ.symm (γ (D.sp.iXY 0 w)) = u at hu ⊢
    obtain ⟨w', c, a, b⟩ := u
    have hb : b = 0 := by
      funext j
      have h1 := e_dec he j w' c a b
      rw [hu] at h1
      rw [← h1]
      exact (mem_orthX D F0).1 (horth w) j
    have hc : c = 0 := by
      have h1 := z_dec he hz w' c a b
      rw [hu] at h1
      have h2 : (VS D).hT F0.z (γ (D.sp.iXY 0 w)) = 0 := by
        rw [← hγz, hγi]
        exact hT_swap (VS D) (definiteInclusion_orthogonal_negativeVector hz w)
      rw [h2] at h1
      have h3 : c * T = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h3).resolve_right hT
    subst hb
    subst hc
    have hmem : (∑ i, a i • F0.e i) ∈ F0.X :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (s := Set.range F0.e) ⟨i, rfl⟩)
    rw [← hu, decMap_apply, cplMap_apply]
    convert hmem using 1
    simp
  have hiso0 : ∀ x y, (D.sp.X 0).hT (g₀ x) (g₀ y) = (D.sp.X 0).hT x y := by
    intro x y
    rw [← iota_isom, ← iota_isom]
    have hx' : D.sp.iXY 0 (g₀ x) = γ (D.sp.iXY 0 x) - (γ (D.sp.iXY 0 x) - D.sp.iXY 0 (g₀ x)) := by abel
    have hy' : D.sp.iXY 0 (g₀ y) = γ (D.sp.iXY 0 y) - (γ (D.sp.iXY 0 y) - D.sp.iXY 0 (g₀ y)) := by abel
    rw [hx', hy', hT_sub_of_mem_orth_of_mem D F0 (horth x) (horth y) (hK x) (hK y), hγi]
  have hinj : Function.Injective g₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply (D.sp.X 0).nondeg.1 w
    intro y
    rw [← hiso0, hw, map_zero, LinearMap.zero_apply]
  let g : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V :=
    LinearEquiv.ofBijective g₀ ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine ⟨g, hiso0, ?_⟩
  intro p
  obtain ⟨w, c⟩ := p
  have hh : hat g (w, c) = (g₀ w, c) := rfl
  rw [hh, sumMap_apply, sumMap_apply, map_add, map_smul, hγz]
  have h5 : γ (D.sp.iXY 0 w) + c • F0.z - (D.sp.iXY 0 (g₀ w) + c • F0.z) =
      γ (D.sp.iXY 0 w) - D.sp.iXY 0 (g₀ w) := by abel
  rw [h5]
  exact hK w
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Count
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
  (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
end Count
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Count
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
  (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
end Count
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
include he
end Standard
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Count
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
  (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
theorem induced_eq {γ g} (hγ : γ ∈ stabF D F0) (h : Induces F0 γ g) (x : perpS (VS D) F0.X)
    (hx : γ x.1 ∈ perpS (VS D) F0.X) :
    quotEquiv he hz hT (hat g ((quotEquiv he hz hT).symm (Submodule.Quotient.mk x))) =
      Submodule.Quotient.mk ⟨γ x.1, hx⟩ := by
  obtain ⟨p, hp⟩ : ∃ p, (quotEquiv he hz hT).symm (Submodule.Quotient.mk x) = p := ⟨_, rfl⟩
  have hp' : quotEquiv he hz hT p = Submodule.Quotient.mk x := by
    rw [← hp]
    exact Equiv.apply_symm_apply _ _
  rw [hp]
  have h1 : sumMap D F0 p - x.1 ∈ F0.X :=
    mk_eq_mk.1 (show (Submodule.Quotient.mk ⟨sumMap D F0 p, mem_perpS.2 (sumMap_orth he p)⟩ : WbQ D F0) =
      Submodule.Quotient.mk x from hp')
  show (Submodule.Quotient.mk ⟨sumMap D F0 (hat g p), mem_perpS.2 (sumMap_orth he (hat g p))⟩ : WbQ D F0) =
    Submodule.Quotient.mk ⟨γ x.1, hx⟩
  rw [mk_eq_mk]
  have h2 := h p
  have h3 : γ (sumMap D F0 p - x.1) ∈ F0.X := (stab_X hγ).2 h1
  have h4 : sumMap D F0 (hat g p) - γ x.1 =
      γ (sumMap D F0 p - x.1) - (γ (sumMap D F0 p) - sumMap D F0 (hat g p)) := by
    rw [map_sub]
    abel
  rw [h4]
  exact F0.X.sub_mem h3 h2
end Count
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Geometry
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {D F0}
theorem Lsub_gmap {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ stabF D F0) (Λ : LatV D) {v : (VS D).V} :
    γ v ∈ Lsub (Formalism.HermitianLatticesTheory.gmap γ Λ) (lf D F0) ↔ v ∈ Lsub Λ (lf D F0) := by
  rw [mem_Lsub, mem_Lsub, stab_orth hγ]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨l, hl, hlo, hvl⟩
    obtain ⟨l', rfl⟩ : ∃ l', γ l' = l := ⟨γ.symm l, by simp⟩
    refine ⟨l', (mem_gmap γ Λ l').1 hl, (stab_orth hγ).1 hlo, ?_⟩
    rw [← map_sub] at hvl
    exact (stab_X hγ).1 hvl
  · rintro ⟨l, hl, hlo, hvl⟩
    refine ⟨γ l, (mem_gmap γ Λ l).2 hl, (stab_orth hγ).2 hlo, ?_⟩
    rw [← map_sub]
    exact (stab_X hγ).2 hvl
end Geometry
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
theorem latL_gmap {γ g} (hγ : γ ∈ stabF D F0) (h : Induces F0 γ g) (Λ : LatV D) :
    latL D F0 (Formalism.HermitianLatticesTheory.gmap γ Λ) = Formalism.HermitianLatticesTheory.gmap (hat g) (latL D F0 Λ) := by
  ext p
  rw [Formalism.HermitianLatticesTheory.isomAct_mem_gmap]
  change sumMap D F0 p ∈ Lsub (Formalism.HermitianLatticesTheory.gmap γ Λ) (lf D F0) ↔
    sumMap D F0 ((hat g).symm p) ∈ Lsub Λ (lf D F0)
  obtain ⟨q, rfl⟩ : ∃ q, p = hat g q := ⟨(hat g).symm p, ((hat g).apply_symm_apply p).symm⟩
  rw [LinearEquiv.symm_apply_apply, ← Lsub_gmap hγ Λ]
  refine Lsub_congr D F0 ?_
  rw [← neg_sub]
  exact F0.X.neg_mem (h q)
end Standard
end GlobalTheory.MeanGenus
end
end
section
noncomputable section
open scoped Classical
namespace GlobalTheory.RowMassCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gmap
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Gmap
end GlobalTheory.RowMassCompare
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Geometry
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {D F0}
theorem rowLat_gmap {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ stabF D F0) (he : ∀ a, γ (F0.e a) = F0.e a)
    {Λ : LatV D} (hΛ : IsRowLat D F0 Λ) : IsRowLat D F0 (Formalism.HermitianLatticesTheory.gmap γ Λ) := by
  obtain ⟨hgen, ⟨hlat, hunim, ⟨hzΛ, hzt⟩, hloc, hprim⟩, hXS⟩ := hΛ
  have hz : γ F0.z = F0.z := hγ.2.2
  have hiso : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := hγ.1
  have hiso' : ∀ a b, (VS D).hT (γ a) (γ b) = (VS D).hT a b := hγ.1
  have hfixX : ∀ x ∈ F0.X, γ x = x := fun x hx =>
    LinearMap.eqOn_span (f := (γ : (VS D).V →ₗ[D.host.E] (VS D).V)) (g := LinearMap.id)
      (by rintro _ ⟨a, rfl⟩; simp [he a]) hx
  have hXL : XLam (Formalism.HermitianLatticesTheory.gmap γ Λ) (lf D F0) = XLam Λ (lf D F0) := by
    ext x
    show x ∈ Formalism.HermitianLatticesTheory.gmap γ Λ ∧ x ∈ F0.X ↔ x ∈ Λ ∧ x ∈ F0.X
    constructor
    · rintro ⟨hx, hxX⟩
      refine ⟨(mem_gmap γ Λ x).1 ?_, hxX⟩
      rwa [hfixX x hxX]
    · rintro ⟨hx, hxX⟩
      refine ⟨?_, hxX⟩
      rw [← hfixX x hxX]
      exact (mem_gmap γ Λ x).2 hx
  have hlocg : ∀ p : Ideal (𝓞 D.host.E), Formalism.HermitianLatticesTheory.loc (K := D.host.E) p (Formalism.HermitianLatticesTheory.gmap γ Λ) =
      Formalism.HermitianLatticesTheory.gmap γ (Formalism.HermitianLatticesTheory.loc (K := D.host.E) p Λ) := by
    intro p
    ext x
    simp only [Formalism.HermitianLatticesTheory.loc, Formalism.HermitianLatticesTheory.isomAct_mem_locS, Formalism.HermitianLatticesTheory.isomAct_mem_gmap,
      Formalism.HermitianLatticesTheory.isomAct_smul]
  have hdual : Formalism.HermitianLatticesTheory.dual (VS D).hT (Formalism.HermitianLatticesTheory.gmap γ Λ) =
      Formalism.HermitianLatticesTheory.gmap γ (Formalism.HermitianLatticesTheory.dual (VS D).hT Λ) := by
    ext x
    rw [Formalism.HermitianLatticesTheory.isomAct_mem_dual, Formalism.HermitianLatticesTheory.isomAct_mem_gmap, Formalism.HermitianLatticesTheory.isomAct_mem_dual]
    have key : ∀ y, (VS D).hT (γ y) x = (VS D).hT y (γ.symm x) := fun y => by
      rw [← hiso' y (γ.symm x), LinearEquiv.apply_symm_apply]
    constructor
    · intro H y hy
      have := H (γ y) ((mem_gmap γ Λ y).2 hy)
      rwa [key] at this
    · intro H y hy
      obtain ⟨y', rfl⟩ : ∃ y', γ y' = y := ⟨γ.symm y, by simp⟩
      rw [key]
      exact H y' ((mem_gmap γ Λ y').1 hy)
  refine ⟨⟨Formalism.HermitianLatticesTheory.isomAct_lattice γ Λ hgen.1, fun p hp => ?_⟩,
    ⟨Formalism.HermitianLatticesTheory.isomAct_lattice γ Λ hlat, ?_, ⟨?_, hzt⟩, ?_, ?_⟩, hXL.trans hXS⟩
  · obtain ⟨g, hg, hgl⟩ := hgen.2 p hp
    refine ⟨γ * g, mul_mem hiso hg, ?_⟩
    rw [gmap_mul', hgl, hlocg]
  · show Formalism.HermitianLatticesTheory.dual _ _ = _
    rw [hdual]
    exact congrArg (Formalism.HermitianLatticesTheory.gmap γ) hunim
  · show F0.z ∈ Formalism.HermitianLatticesTheory.gmap γ Λ
    have := (mem_gmap γ Λ F0.z).2 hzΛ
    rwa [hz] at this
  · intro P
    obtain ⟨c, hc0, hcg, hcl⟩ := hloc P
    exact ⟨c, hc0, hcg, by rw [hXL]; exact hcl⟩
  · intro c hc
    apply hprim c
    have h1 : γ (c • F0.z) = c • F0.z := by rw [map_smul, hz]
    apply (Lsub_gmap hγ Λ).1
    rw [h1]
    exact hc
end Geometry
end GlobalTheory.MeanGenus
end
end
section
noncomputable section
open scoped Classical
namespace GlobalTheory.RowMassCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Stab
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
end Stab
end GlobalTheory.RowMassCompare
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Count
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
  (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
include he hz hT
theorem card_autLz
    (hlift : ∀ Λ₁ Λ₂ : LatV D, IsRowLat D F0 Λ₁ → IsRowLat D F0 Λ₂ → Lsub Λ₁ (lf D F0) = Lsub Λ₂ (lf D F0) →
      ∃ n ∈ stabF D F0, (∀ x ∈ orth (hS D) F0.X, n x - x ∈ F0.X) ∧ Formalism.HermitianLatticesTheory.gmap n Λ₁ = Λ₂)
    {Λ : LatV D} (hΛ : IsRowLat D F0 Λ) :
    Nat.card (autLz D F0 Λ) =
      Nat.card {g : Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT // Formalism.HermitianLatticesTheory.gmap (hat g.1) (latL D F0 Λ) = latL D F0 Λ} := by
  have hPhi : ∀ g : Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT, Formalism.HermitianLatticesTheory.gmap (hat g.1) (latL D F0 Λ) = latL D F0 Λ →
      (fun y => quotEquiv he hz hT (hat g.1 ((quotEquiv he hz hT).symm y))) ∈ autLz D F0 Λ := by
    intro g hg
    obtain ⟨γ, hγ, hγe, hind⟩ := exists_ext he hz hT g.2
    have hrow : IsRowLat D F0 (Formalism.HermitianLatticesTheory.gmap γ Λ) := rowLat_gmap hγ hγe hΛ
    have hL : Lsub (Formalism.HermitianLatticesTheory.gmap γ Λ) (lf D F0) = Lsub Λ (lf D F0) := by
      apply Lsub_eq_of_latL he hz hT
      rw [latL_gmap hγ hind, hg]
    obtain ⟨n, hn, hnX, hnΛ⟩ := hlift _ _ hrow hΛ hL
    simp only [autLz, Set.mem_ofPred_eq]
    refine ⟨n * γ, GlobalTheory.RowMassCompare.mul_mem_stabF D F0 hn hγ, ?_, ?_⟩
    · rw [GlobalTheory.RowMassCompare.gmap_mul', hnΛ]
    · intro x hx
      have hx1 : γ x.1 ∈ perpS (VS D) F0.X := mem_perpS.2 ((stab_orth hγ).2 (mem_perpS.1 x.2))
      rw [induced_eq he hz hT hγ hind x hx1, mk_eq_mk]
      show γ x.1 - n (γ x.1) ∈ F0.X
      rw [← neg_sub]
      exact F0.X.neg_mem (hnX _ (mem_perpS.1 hx1))
  let Ψ : {g : Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT // Formalism.HermitianLatticesTheory.gmap (hat g.1) (latL D F0 Λ) = latL D F0 Λ} →
      autLz D F0 Λ := fun g => ⟨_, hPhi g.1 g.2⟩
  have hinj : Function.Injective Ψ := by
    intro g g' hgg
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    have h2 : quotEquiv he hz hT (hat g.1.1 ((quotEquiv he hz hT).symm (quotEquiv he hz hT (w, 0)))) =
        quotEquiv he hz hT (hat g'.1.1 ((quotEquiv he hz hT).symm (quotEquiv he hz hT (w, 0)))) :=
      congrFun (congrArg Subtype.val hgg) _
    rw [Equiv.symm_apply_apply] at h2
    exact congrArg Prod.fst ((quotEquiv he hz hT).injective h2)
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨φ, γ, hγ, hγΛ, hφ⟩
    obtain ⟨g, hg, hind⟩ := exists_res he hz hT hγ
    refine ⟨⟨⟨g, hg⟩, ?_⟩, ?_⟩
    · rw [← latL_gmap hγ hind, hγΛ]
    · apply Subtype.ext
      funext y
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hx1 : γ x.1 ∈ perpS (VS D) F0.X := mem_perpS.2 ((stab_orth hγ).2 (mem_perpS.1 x.2))
      show quotEquiv he hz hT (hat g ((quotEquiv he hz hT).symm (Submodule.Quotient.mk x))) =
        φ (Submodule.Quotient.mk x)
      rw [hφ x hx1, induced_eq he hz hT hγ hind x hx1]
  exact Nat.card_congr (Equiv.ofBijective Ψ ⟨hinj, hsurj⟩).symm
end Count
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Abstract
variable {G A B ι : Type} [Group G] [MulAction G A] [MulAction G B]
private lemma natCast_mul_ofReal_inv_eq_ofReal_inv_of_mul_eq (f s S : ℕ) (hf : f ≠ 0) (h : f * s = S) :
    (f : ℝ≥0∞) * ENNReal.ofReal ((S : ℝ))⁻¹ = ENNReal.ofReal ((s : ℝ))⁻¹ := by
  subst h
  rcases Nat.eq_zero_or_pos s with hs | hs
  · simp [hs]
  · have hf' : (f : ℝ) ≠ 0 := by exact_mod_cast hf
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hf', one_mul]
end Abstract
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Abstract
variable {G A B ι : Type} [Group G] [MulAction G A] [MulAction G B]
theorem sum_over_fibres (p : A → B) (hp : ∀ (g : G) a, p (g • a) = g • p a) (𝒜 : Set A)
    (h𝒜 : ∀ (g : G), ∀ a ∈ 𝒜, g • a ∈ 𝒜) (what₂ : Finset ι) (m : ι → A) (hm : ∀ i ∈ what₂, m i ∈ 𝒜)
    (hrow : ∀ a ∈ 𝒜, ∃! i, i ∈ what₂ ∧ ∃ g : G, g • m i = a) (reps : Finset B)
    (hreps : ∀ a ∈ 𝒜, ∃! M, M ∈ reps ∧ ∃ g : G, g • M = p a) (c : ℕ) (hc : c ≠ 0)
    (hcount : ∀ M ∈ reps, {a | a ∈ 𝒜 ∧ p a = M}.ncard = c) (N : B → ℝ≥0∞)
    (hN : ∀ (g : G) M, N (g • M) = N M) :
    ∑ i ∈ what₂, ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N (p (m i)) =
      c * ∑ M ∈ reps, ENNReal.ofReal ((Nat.card (MulAction.stabilizer G M) : ℝ))⁻¹ * N M := by
  classical
  by_cases hne : what₂.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hreps0 : reps = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨M, hM⟩
      obtain ⟨a, ha, -⟩ := Set.nonempty_of_ncard_ne_zero (s := {a | a ∈ 𝒜 ∧ p a = M}) (by rw [hcount M hM]; exact hc)
      obtain ⟨i, ⟨hi, -⟩, -⟩ := hrow a ha
      simp [hne] at hi
    simp [hne, hreps0]
  obtain ⟨i0, hi0⟩ := hne
  have : Nonempty B := ⟨p (m i0)⟩
  have : Nonempty ι := ⟨i0⟩
  choose! Mof hMof using fun i (hi : i ∈ what₂) => (hreps (m i) (hm i hi)).exists
  choose! r hr using fun a (ha : a ∈ 𝒜) => (hrow a ha).exists
  have hL : ∑ i ∈ what₂, ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N (p (m i)) =
      ∑ i ∈ what₂, ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N (Mof i) :=
    Finset.sum_congr rfl fun i hi => by
      obtain ⟨g, hg⟩ := (hMof i hi).2
      rw [← hg, hN]
  have hfib : ∑ i ∈ what₂, ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N (Mof i) =
      ∑ M ∈ reps, ∑ i ∈ what₂.filter (fun i => Mof i = M),
        ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N (Mof i) :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi => (hMof i hi).1) _).symm
  rw [hL, hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hN' : ∀ i ∈ what₂.filter (fun i => Mof i = M),
      ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N (Mof i) =
      ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N M := fun i hi => by
    rw [(Finset.mem_filter.1 hi).2]
  rw [Finset.sum_congr rfl hN', ← Finset.sum_mul, ← mul_assoc]
  congr 1
  have hFne : ({a | a ∈ 𝒜 ∧ p a = M} : Set A).ncard ≠ 0 := by rw [hcount M hM]; exact hc
  have hFfin := Set.finite_of_ncard_ne_zero hFne
  have hrow_fib : ∀ i ∈ what₂.filter (fun i => Mof i = M),
      ((Nat.card {a | a ∈ MulAction.orbit G (m i) ∧ p a = M} : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((Nat.card (MulAction.stabilizer G M) : ℝ))⁻¹ =
      ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ := by
    intro i hi
    obtain ⟨hi, hiM⟩ := Finset.mem_filter.1 hi
    obtain ⟨g, hg⟩ := (hMof i hi).2
    rw [hiM] at hg
    have hp0 : p (g⁻¹ • m i) = M := by rw [hp, ← hg, inv_smul_smul]
    have key := card_fibre_orbit p hp (g⁻¹ • m i)
    rw [MulAction.orbit_smul, hp0] at key
    have hs : Nat.card (MulAction.stabilizer G (g⁻¹ • m i)) = Nat.card (MulAction.stabilizer G (m i)) :=
      (Nat.card_congr (MulAction.stabilizerEquivStabilizer (g := g⁻¹) (a := m i) rfl).toEquiv).symm
    rw [hs] at key
    refine natCast_mul_ofReal_inv_eq_ofReal_inv_of_mul_eq _ _ _ ?_ key
    have hsub : ({a | a ∈ MulAction.orbit G (m i) ∧ p a = M} : Set A) ⊆ {a | a ∈ 𝒜 ∧ p a = M} := by
      rintro a ⟨⟨g', rfl⟩, hpa⟩
      exact ⟨h𝒜 g' _ (hm i hi), hpa⟩
    have hfin : ({a | a ∈ MulAction.orbit G (m i) ∧ p a = M} : Set A).Finite := hFfin.subset hsub
    have hmem : g⁻¹ • m i ∈ ({a | a ∈ MulAction.orbit G (m i) ∧ p a = M} : Set A) :=
      ⟨⟨g⁻¹, rfl⟩, hp0⟩
    haveI := hfin.to_subtype
    have : Nonempty ({a | a ∈ MulAction.orbit G (m i) ∧ p a = M} : Set A) := ⟨⟨_, hmem⟩⟩
    exact Nat.card_pos.ne'
  have hB : ∑ i ∈ what₂.filter (fun i => Mof i = M),
      Nat.card {a | a ∈ MulAction.orbit G (m i) ∧ p a = M} = c := by
    rw [← hcount M hM, Set.ncard_eq_toFinset_card _ hFfin,
      Finset.card_eq_sum_card_fiberwise (f := r) (t := what₂.filter (fun i => Mof i = M))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi, hiM⟩ := Finset.mem_filter.1 hi
      symm
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
      congr 1
      ext a
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨ha, hpa⟩, hra⟩
        obtain ⟨-, g, hg⟩ := hr a ha
        rw [hra] at hg
        exact ⟨⟨g, hg⟩, hpa⟩
      · rintro ⟨⟨g, rfl⟩, hpa⟩
        have ha : g • m i ∈ 𝒜 := h𝒜 g _ (hm i hi)
        exact ⟨⟨ha, hpa⟩, (hrow _ ha).unique (hr _ ha) ⟨hi, g, rfl⟩⟩
    · intro a ha
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at ha
      obtain ⟨ha, hpa⟩ := ha
      obtain ⟨hra, g, hg⟩ := hr a ha
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hra, ?_⟩
      have hma : m (r a) = g⁻¹ • a := eq_inv_smul_iff.2 hg
      exact (hreps (m (r a)) (hm _ hra)).unique (hMof _ hra) ⟨hM, g⁻¹, by rw [hma, hp, hpa]⟩
  rw [← Finset.sum_congr rfl hrow_fib, ← Finset.sum_mul]
  congr 1
  rw [← hB, Nat.cast_sum]
end Abstract
end GlobalTheory.MeanGenus
end
end
section
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopC.GlueCount
open Formalism.HermitianLatticesTheory GlobalTheory.Mass.RowPerp
section General
variable {K V W : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
  [IsScalarTower (𝓞 K) K W]
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h0 : W →ₗ⋆[K] W →ₗ[K] K} {ι : W →ₗ[K] V} {z : V} {T : ℕ}
  {B : Submodule K V} {L : Submodule (𝓞 K) W}
theorem ncard_glued [FiniteDimensional K W] (hs : h.IsSymm) (hι : ∀ x y, h (ι x) (ι y) = h0 x y)
    (hn0 : h0.Nondegenerate) (hT : T ≠ 0)
    (hz : h z z = -(T : K)) (hzι : ∀ w, h z (ι w) = 0) (hB : ∀ v, v ∈ B ↔ ∃ w, ∃ c : K, v = ι w + c • z)
    (hL : Submodule.IsLattice K L) (hI : IsIntegralLat h0 L)
    (hc : GlobalTheory.Mass.CyclicGenus.Cyc (dual h0 L) L (Ideal.span {(T : 𝓞 K)})) (n : ℕ)
    (hcount : ∀ c : 𝓞 K, star (c : K) = (c : K) → IsCoprime c (T : 𝓞 K) →
      Nat.card {a : 𝓞 K ⧸ Ideal.span {(T : 𝓞 K)} // ∃ x y : 𝓞 K, Ideal.Quotient.mk _ x = a ∧
        (y : K) = star (x : K) ∧ x * y - c ∈ Ideal.span {(T : 𝓞 K)}} = n) :
    (glued h ι z B L).Finite ∧ (glued h ι z B L).ncard = n := by
  have inj := IsFractionRing.injective (𝓞 K) K
  have hT' : (T : K) ≠ 0 := Nat.cast_ne_zero.2 hT
  have hs0 : h0.IsSymm := ⟨fun a b => by rw [← hι, ← hι]; exact hs.eq _ _⟩
  have hinj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun w hw =>
    hn0.1 w fun y => by rw [← hι, hw, map_zero, LinearMap.zero_apply]
  obtain ⟨x0, hx0, hgen, hann⟩ := hc
  replace hgen : ∀ y ∈ dual h0 L, ∃ a : 𝓞 K, y - (a : K) • x0 ∈ L := fun y hy => by
    obtain ⟨a, ha⟩ := hgen y hy
    exact ⟨a, by rwa [← algebraMap_smul K a] at ha⟩
  replace hann : ∀ r : 𝓞 K, (r : K) • x0 ∈ L ↔ r ∈ Ideal.span {(T : 𝓞 K)} := fun r => by
    rw [← hann, ← algebraMap_smul K r]
  have hx1 := (dualBasic_mem_dual h0 L x0).1 hx0
  have hx2 : ∀ l ∈ L, h0 x0 l ∈ (1 : Submodule (𝓞 K) K) := fun l hl => swap_mem hs0 (hx1 l hl)
  have hTx : (T : K) • x0 ∈ L := by simpa using (hann T).2 (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Submodule.mem_one.1 (hx2 _ hTx)
  rw [map_smul, smul_eq_mul] at hc
  have hcs : star (c : K) = c := by
    change star (algebraMap (𝓞 K) K c) = algebraMap (𝓞 K) K c
    rw [hc, star_mul', star_natCast]
    exact congrArg _ (hs0.eq x0 x0)
  have hx3 : h0 x0 x0 = (c : K) * (T : K)⁻¹ := by
    change _ = algebraMap (𝓞 K) K c * _
    rw [hc]; field_simp
  have hdiv : ∀ a : 𝓞 K, (a : K) * (T : K)⁻¹ ∈ (1 : Submodule (𝓞 K) K) ↔ a ∈ Ideal.span {(T : 𝓞 K)} := fun a => by
    rw [Submodule.mem_one, Ideal.mem_span_singleton']
    refine exists_congr fun o => ?_
    rw [eq_mul_inv_iff_mul_eq₀ hT', ← inj.eq_iff, map_mul, map_natCast]
  have hstarT : ∀ a a' : 𝓞 K, (a' : K) = star (a : K) → a ∈ Ideal.span {(T : 𝓞 K)} →
      a' ∈ Ideal.span {(T : 𝓞 K)} := fun a a' e ha => by
    rw [← hdiv] at ha ⊢
    obtain ⟨o, ho⟩ := Submodule.mem_one.1 ha
    have := star_int_mul o (Submodule.mem_one.2 ⟨1, rfl⟩)
    change star (algebraMap (𝓞 K) K o) * _ ∈ _ at this
    rwa [ho, map_one, mul_one, star_mul', star_inv₀, star_natCast, ← e] at this
  have : Finite (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)}) := Ideal.finiteQuotientOfFreeOfNeBot _ (by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hT)
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {(T : 𝓞 K)}) c) := by
    rw [isUnit_iff_mem_nonZeroDivisors_of_finite, mem_nonZeroDivisors_iff_right]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← hdiv] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨a', ha'⟩ := star_algebraMap_ringOfIntegers_mem_range a
    change (a' : K) = star (a : K) at ha'
    refine hstarT a' a (by rw [ha', star_star]) ((hann _).1 ?_)
    rw [← (dualLattice (𝓞 K) K W h0 hs0 hn0 star_algebraMap_ringOfIntegers_mem_range L hL).2.1, dualBasic_mem_dual]
    intro w hw
    obtain ⟨b, hb⟩ := hgen w hw
    refine swap_mem hs0 ?_
    convert Submodule.add_mem _ (int_mul b hq) (int_mul a (hx2 _ hb)) using 1
    simp only [map_sub, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply,
      RingHom.id_apply, hx3, ha', star_star, map_mul]
    ring
  obtain ⟨q, hq⟩ := hunit.exists_right_inv
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hq
  obtain ⟨d', hd'⟩ := star_algebraMap_ringOfIntegers_mem_range d
  change (d' : K) = star (d : K) at hd'
  have hq' : c * d' - 1 ∈ Ideal.span {(T : 𝓞 K)} := hstarT _ _ (by
    simp only [map_sub, map_mul, map_one, star_sub, star_mul', star_one, hcs, hd']) hq
  obtain ⟨k, hk⟩ : ∃ k, k * (T : 𝓞 K) = c * (c * d * d') - 1 := by
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hq
    obtain ⟨e', he'⟩ := Ideal.mem_span_singleton'.1 hq'
    exact ⟨e * (c * d') + e', by linear_combination (c * d') * he + he'⟩
  have hcnt := hcount (c * d * d') (by
    simp only [map_mul, star_mul', hcs, hd', star_star]; ring) ⟨c, -k, by linear_combination -hk⟩
  generalize c * d * d' = c' at hk hcnt
  have hnorm : ∀ a a' : 𝓞 K, (a' : K) = star (a : K) →
      (h0 ((a : K) • x0) ((a : K) • x0) - (T : K)⁻¹ ∈ (1 : Submodule (𝓞 K) K) ↔
        a * a' - c' ∈ Ideal.span {(T : 𝓞 K)}) := fun a a' e => by
    have : h0 ((a : K) • x0) ((a : K) • x0) - (T : K)⁻¹ = ((a * a' * c - 1 : 𝓞 K) : K) * (T : K)⁻¹ := by
      simp only [map_sub, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply,
        RingHom.id_apply, hx3, e, map_mul, map_one]
      ring
    rw [this, hdiv, Ideal.mem_span_singleton', Ideal.mem_span_singleton']
    constructor
    · rintro ⟨o, ho⟩
      exact ⟨o * c' - a * a' * k, by linear_combination c' * ho - a * a' * hk⟩
    · rintro ⟨o, ho⟩
      exact ⟨o * c + k, by linear_combination c * ho + hk⟩
  choose r hr using Ideal.Quotient.mk_surjective (I := Ideal.span {(T : 𝓞 K)})
  have hg : ∀ a : 𝓞 K, glue ι z T L ((r (Ideal.Quotient.mk _ a) : K) • x0) = glue ι z T L ((a : K) • x0) :=
    fun a => glue_eq_of_sub_mem (by
      have := (hann _).2 (Ideal.Quotient.eq.1 (hr (Ideal.Quotient.mk _ a)))
      simpa only [map_sub, sub_smul] using this)
  have hbij : Set.BijOn (fun q => glue ι z T L ((r q : K) • x0))
      {a : 𝓞 K ⧸ Ideal.span {(T : 𝓞 K)} | ∃ x y : 𝓞 K, Ideal.Quotient.mk _ x = a ∧
        (y : K) = star (x : K) ∧ x * y - c' ∈ Ideal.span {(T : 𝓞 K)}} (glued h ι z B L) := by
    refine ⟨?_, fun q _ q' _ e => ?_, fun M hM => ?_⟩
    · rintro _ ⟨a, a', rfl, e, ha⟩
      change glue ι z T L _ ∈ _
      rw [hg]
      refine glue_mem hs hι hinj hT hz hzι hB hL hI (smul_mem_int a hx0) ?_ ((hnorm a a' e).2 ha) fun w hw => ?_
      · rw [smul_comm]; exact smul_mem_int a hTx
      · obtain ⟨b, hb⟩ := hgen w hw
        obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.1 ha
        have h1 := (hann (b * a' * c * a - b)).2 (Ideal.mem_span_singleton'.2
          ⟨b * (o * c + k), by linear_combination b * c * ho + b * hk⟩)
        refine ⟨b * a' * c, ?_⟩
        convert L.sub_mem hb h1 using 1
        simp only [map_sub, map_mul]
        module
    · have := sub_mem_of_glue_eq hinj hT hz hzι e
      have h1 := (hann (r q - r q')).1 (by simpa only [map_sub, sub_smul] using this)
      rwa [← Ideal.Quotient.eq, hr, hr] at h1
    · obtain ⟨y, hy, hn, rfl⟩ := exists_eq_glue hs hι hT hz hzι hB hM
      obtain ⟨a, ha⟩ := hgen y hy
      obtain ⟨a', ha'⟩ := star_algebraMap_ringOfIntegers_mem_range a
      have hy1 := (dualBasic_mem_dual h0 L y).1 hy
      refine ⟨Ideal.Quotient.mk _ a, ⟨a, a', rfl, ha', (hnorm a a' ha').1 ?_⟩,
        (hg a).trans (glue_eq_of_sub_mem ha).symm⟩
      convert Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ hn (hy1 _ ha))
        (swap_mem hs0 (hy1 _ ha))) (hI _ ha _ ha) using 1
      generalize (a : K) • x0 = y'
      simp only [map_sub, LinearMap.sub_apply]
      ring
  exact ⟨(Set.toFinite _).of_surjOn _ hbij.surjOn, hbij.ncard_eq.symm.trans hcnt⟩
end General
end GlobalTheory.LoopC.GlueCount
end
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicGenus
section Lattices
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [NumberField K] [FiniteDimensional K V]
end Lattices
end GlobalTheory.Mass.CyclicGenus
end
section
open Matrix IsLocalRing
namespace GlobalTheory.UnramifiedHermitian
section Diagonal
variable {R : Type*} [CommRing R] (c : R →+* R) {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
end Diagonal
end GlobalTheory.UnramifiedHermitian
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
section Mat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
theorem exists_unitary [Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)]
    {A N A' N' : Matrix (Fin n) (Fin n) E} (hA : ∀ a b, cc (A a b) = A b a) (hA' : ∀ a b, cc (A' a b) = A' b a)
    (h1 : ∀ i j, A i j ∈ semiLoc v) (h2 : ∀ i j, N i j ∈ semiLoc v) (hAN : A * N = 1)
    (h1' : ∀ i j, A' i j ∈ semiLoc v) (h2' : ∀ i j, N' i j ∈ semiLoc v) (hAN' : A' * N' = 1)
    (T : GL (Fin n) E) (hT : A' = T.1ᵀ * A * T.1.map cc) :
    ∃ γ : Matrix (Fin n) (Fin n) E, γᵀ * A * γ.map cc = A ∧ ∀ i j, ((T⁻¹).1 * γ) i j ∈ semiLoc v := by
  obtain ⟨P, hP, hPi, hPA⟩ := exists_factor v hA h1 h2 hAN
  obtain ⟨Q, hQ, hQi, hQA⟩ := exists_factor v hA' h1' h2' hAN'
  have hd : A.det ≠ 0 := (Matrix.isUnit_det_of_right_inverse hAN).ne_zero
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℕ, 0 < p ∧ (p : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal :=
    ⟨Ideal.absNorm v.asIdeal, Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)), Ideal.absNorm_mem _⟩
  let T' : GL (Fin n) (LocAlg v) := Matrix.GeneralLinearGroup.map (locEmb v) T
  have hT' : T'.1ᵀ * A.map (locEmb v) * T'.1.map (locConj v) = Q.1ᵀ * 1 * Q.1.map (locConj v) := by
    rw [Matrix.mul_one, ← hQA, hT, Matrix.map_mul, Matrix.map_mul]
    rfl
  let u : GL (Fin n) (LocAlg v) := T' * Q⁻¹ * P
  have hu : u.1ᵀ * A.map (locEmb v) * u.1.map (locConj v) = A.map (locEmb v) := by
    have e : (T' * Q⁻¹).1ᵀ * A.map (locEmb v) * (T' * Q⁻¹).1.map (locConj v) = 1 := by
      rw [Units.val_mul, UnramifiedHermitian.congr_mul, hT', ← UnramifiedHermitian.congr_mul, Units.mul_inv]
      simp
    rw [Units.val_mul, UnramifiedHermitian.congr_mul, e, Matrix.mul_one, ← hPA]
  haveI : IsArtinianRing (LocAlg v) := IsArtinianRing.of_finite (v.adicCompletion (maximalRealSubfield E)) _
  obtain ⟨lam, hlam, hlu⟩ := (infinite_norm_one E).exists_notMem_finite
    (finite_not_isUnit_one_add_smul (locEmb v) u.1)
  obtain ⟨γ, hγ, hγX⟩ := exists_unitary_congr_pi (T := Unit) (A := fun _ => LocAlg v) (fun _ => locEmb v)
    (IsCMField.complexConj E : E →+* E) (fun _ => locConj v) (fun _ => locConj_locEmb v)
    (IsCMField.complexConj_apply_apply E) (fun _ => locConj_locConj v) A
    (Matrix.ext fun a b => hA b a) hd (fun _ => (locOrder v).toSubring) (fun _ z => locConj_mem v)
    (fun z => by
      obtain ⟨x, hx⟩ := exists_sub_mem_locOrder ({v} : Finset _)
        (fun w => (Finset.mem_singleton.1 w.2).symm ▸ z ())
      exact ⟨x, fun _ => hx ⟨v, Finset.mem_singleton_self v⟩⟩)
    (fun x => by
      obtain ⟨k, s, hk, hx⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2
        (Algebra.IsAlgebraic.isAlgebraic x)).exists_nsmul_eq (𝓞 E)
      exact ⟨k, Nat.pos_of_ne_zero hk, fun _ => by rw [← map_nsmul, hx]; exact locEmb_mem_locOrder v s⟩)
    p hp0 (fun _ => exists_inv_one_add v hp) (fun _ => u) (fun _ => T') (fun _ => hu) lam hlam
    (fun _ => not_not.1 hlu)
  refine ⟨γ, hγ, fun i j => (locEmb_mem_locOrder_iff v _).1 ?_⟩
  have h3 : (T'⁻¹).1 * (γ.map (locEmb v) * (u⁻¹).1) * T'.1 ∈ (locOrder v).toSubring.matrix := hγX ()
  have h4 := mul_mem (mul_mem h3 hQi) hP
  have e : (T'⁻¹).1 * (γ.map (locEmb v) * (u⁻¹).1) * T'.1 * (Q⁻¹).1 * P.1 = ((T⁻¹).1 * γ).map (locEmb v) := by
    have e1 : (u⁻¹).1 * (T'.1 * (Q⁻¹).1 * P.1) = 1 := Units.inv_mul u
    have e2 : (T'⁻¹).1 = (T⁻¹).1.map (locEmb v) := rfl
    rw [Matrix.map_mul, ← e2]
    calc _ = (T'⁻¹).1 * γ.map (locEmb v) * ((u⁻¹).1 * (T'.1 * (Q⁻¹).1 * P.1)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e1, Matrix.mul_one]
  rw [e] at h4
  exact h4 i j
end Mat
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
section Lat
variable {K V : Type} [Field K] [NumberField K] [IsCMField K] [StarRing K] (hst : ∀ x : K, star x = cc x)
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield K))) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
  (hPv : P.comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v.asIdeal)
include hst hP hPv
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [FiniteDimensional K V]
theorem gram (h : V →ₗ⋆[K] V →ₗ[K] K) (hn : h.Nondegenerate) {n : ℕ} (b : Module.Basis (Fin n) K V)
    (L : Submodule (𝓞 K) V) (hb : ∀ x, x ∈ loc (K := K) P L ↔ ∀ i, b.repr x i ∈ semiLoc v)
    (hu : IsUnimodularAt h P L) :
    (∀ i j, h (b j) (b i) ∈ semiLoc v) ∧ ∃ N : Matrix (Fin n) (Fin n) K, (∀ i j, N i j ∈ semiLoc v) ∧
      (Matrix.of fun i j => h (b j) (b i)) * N = 1 := by
  have hm : ∀ x, x ∈ loc (K := K) P L ↔ ∀ y ∈ loc (K := K) P L, h y x ∈ semiLoc v := fun x => by
    conv_lhs => rw [← hu, mem_dualAt]
    simp only [mem_locR_iff hst v hP hPv]
  have hbi : ∀ i, b i ∈ loc (K := K) P L := fun i => (hb _).2 fun j => by
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine ⟨fun i j => (hm _).1 (hbi i) _ (hbi j), ?_⟩
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => h (b j) (b i) with hA
  have hd : A.det ≠ 0 := fun h0 => by
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc0 (b.equivFun.symm.map_eq_zero_iff.1 (hn.2 _ fun y => ?_))
    rw [form_eq hst h b, ← hA, LinearEquiv.apply_symm_apply, herm_eq_dotProduct, hc, zero_dotProduct]
  refine ⟨A⁻¹, fun i j => ?_, Matrix.mul_nonsing_inv _ hd.isUnit⟩
  have := (hb _).1 ((hm (b.equivFun.symm (Pi.single i 1 ᵥ* A⁻¹))).2 fun y hy => by
    rw [form_eq hst h b, ← hA, LinearEquiv.apply_symm_apply, herm_eq_dotProduct, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ hd.isUnit, Matrix.vecMul_one, single_dotProduct, one_mul]
    exact cc_mem_semiLoc v ((hb y).1 hy i)) j
  rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
  simpa using this
end Lat
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
section Lat
variable {K V : Type} [Field K] [NumberField K] [IsCMField K] [StarRing K] (hst : ∀ x : K, star x = cc x)
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield K))) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
  (hPv : P.comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v.asIdeal)
include hst hP hPv
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem exists_isom [Algebra.Unramified (𝓞 (maximalRealSubfield K)) (𝓞 K)]
    (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) (hn : h.Nondegenerate) (L L' : Submodule (𝓞 K) V)
    (hL : Submodule.IsLattice K L) (hL' : Submodule.IsLattice K L')
    (hu : IsUnimodularAt h P L) (hu' : IsUnimodularAt h P L') :
    ∃ g ∈ isom h, gmap g (loc (K := K) P L) = loc (K := K) P L' := by
  obtain ⟨b, hb⟩ := exists_basis hst v hP hPv L hL
  obtain ⟨b', hb'⟩ := exists_basis hst v hP hPv L' hL'
  obtain ⟨h1, N, h2, hN⟩ := gram hst v hP hPv h hn b L hb hu
  obtain ⟨h1', N', h2', hN'⟩ := gram hst v hP hPv h hn b' L' hb' hu'
  let T : GL (Fin (Module.finrank K V)) K :=
    ⟨b.toMatrix b', b'.toMatrix b, b.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip b⟩
  obtain ⟨γ, hγ, hγT⟩ := exists_unitary v (A := Matrix.of fun i j => h (b j) (b i))
    (A' := Matrix.of fun i j => h (b' j) (b' i)) (fun i j => (hst _).symm.trans (hs.eq _ _))
    (fun i j => (hst _).symm.trans (hs.eq _ _)) h1 h2 hN h1' h2' hN' T (by
      ext i j
      rw [← Published.herm_col, Matrix.of_apply, form_eq hst h b]
      rfl)
  have hγd : γ.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hγ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at this
    exact (Matrix.isUnit_det_of_right_inverse hN).ne_zero this.symm
  let g : V ≃ₗ[K] V := (b.equivFun.trans
    (Matrix.toLinearEquiv' γ (Matrix.invertibleOfIsUnitDet γ hγd.isUnit))).trans b.equivFun.symm
  have hg : ∀ x, b.equivFun (g x) = γ *ᵥ b.equivFun x := fun x => b.equivFun.apply_symm_apply _
  have hgi : ∀ x y, h (g x) (g y) = h x y := fun x y => by
    rw [form_eq hst h b, form_eq hst h b y x, hg, hg, herm_mulVec, hγ]
  have hle : ∀ x ∈ loc (K := K) P L, g x ∈ loc (K := K) P L' := fun x hx => (hb' _).2 fun i => by
    have e : b'.repr (g x) i = ((b'.toMatrix b * γ) *ᵥ b.equivFun x) i := by
      rw [← Matrix.mulVec_mulVec, ← hg]
      exact (congrFun (b.toMatrix_mulVec_repr b' (g x)) i).symm
    rw [e, Matrix.mulVec, dotProduct]
    exact Subalgebra.sum_mem _ fun j _ => mul_mem (hγT i j) ((hb x).1 hx j)
  refine ⟨g, hgi, le_antisymm ?_ fun z hz => ⟨g.symm z, ?_, g.apply_symm_apply z⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hle x hx
  · rw [← hu, SetLike.mem_coe, mem_dualAt]
    intro y hy
    rw [← hgi, g.apply_symm_apply]
    rw [← hu', mem_dualAt] at hz
    exact hz _ (hle y hy)
end Lat
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
theorem exists_isom_of_isUnimodularAt : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → h.Nondegenerate → ∀ (L L' : Submodule (𝓞 K) V), Submodule.IsLattice K L → Submodule.IsLattice K L' → ∀ P : Ideal (𝓞 K), P.IsMaximal → IsUnimodularAt h P L → IsUnimodularAt h P L' → ∃ g ∈ isom h, gmap g (loc (K := K) P L) = loc (K := K) P L' := by
  intro K V _ _ _ _ _ _ _ _ h hc hs hn L L' hL hL' P hP hu hu'
  obtain ⟨_, hst⟩ := (GlobalTheory.LeastExponentCompare.conj_iff K star).1 ⟨hc.2.1, by
    obtain ⟨θ, t, e1, e2⟩ := hc.2.2 P hP
    refine ⟨algebraMap (𝓞 K) K θ, fun e => e2 ?_⟩
    rw [show t = θ from RingOfIntegers.ext (e1.trans e), sub_self]
    exact zero_mem _⟩
  have hst' : ∀ x : K, star x = cc x := congrFun hst
  haveI := Formalism.L2.Pj.unramBridge_holds K fun Q hQ => by
    obtain ⟨θ, t, e1, e2⟩ := hc.2.2 Q hQ
    refine ⟨θ, ?_⟩
    have : RingOfIntegers.mapRingEquiv (IsCMField.complexConj K : K ≃+* K) θ = t :=
      RingOfIntegers.ext (e1.trans (hst' _)).symm
    rwa [this]
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField K)⟩
  exact exists_isom hst' (w.under (𝓞 (maximalRealSubfield K))) hP.isPrime rfl h hs hn L L' hL hL' hu hu'
end GlobalTheory.Mass.UnimodLoc
end
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicGenus
section Lattices
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable (h : V →ₗ⋆[K] V →ₗ[K] K) (hK : IsCMUnram K) (hs : h.IsSymm) (hn : h.Nondegenerate)
include hK hs hn
theorem backward (s : Finset (Ideal (𝓞 K))) (hm : ∀ P ∈ s, P.IsMaximal)
    (hco : IsCoprime (∏ P ∈ s, P) (conjIdeal (K := K) (∏ P ∈ s, P)))
    (L N M M' : Submodule (𝓞 K) V) (hM : Submodule.IsLattice K M) (hM' : Submodule.IsLattice K M')
    (uM : IsUnimodular h M) (uM' : IsUnimodular h M') (hLM : L ≤ M) (hNM : N ≤ M')
    (cL : Cyc M L (∏ P ∈ s, P)) (cN : Cyc M' N (∏ P ∈ s, P)) : SameGenus h L N := by
  have ld := locDual (𝓞 K) K V h hs star_algebraMap_ringOfIntegers_mem_range
  have key : ∀ P ∈ s, ∃ g ∈ isom h, gmap g (loc (K := K) P L) = loc (K := K) P N := by
    intro P hPs
    have hP := hm P hPs
    have hP' := conj_isMaximal hP
    have u' := (ld M' hM'.fg).2.1 uM' P hP
    obtain ⟨g, hg, hgM⟩ := UnimodLoc.exists_isom_of_isUnimodularAt K V h hK hs hn M M' hM hM' P hP
      ((ld M hM.fg).2.1 uM P hP) u'
    have hle : ∀ Q ∈ s, ∏ P ∈ s, P ≤ Q := fun Q hQ => Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun P => P) hQ)
    have hIP := hle P hPs
    have hIc : ¬ ∏ P ∈ s, P ≤ conjIdeal (K := K) P := fun hle =>
      hP'.ne_top (top_le_iff.1 ((Ideal.isCoprime_iff_sup_eq.1 hco).ge.trans (sup_le hle (conj_mono hIP))))
    have hne : conjIdeal (K := K) P ≠ P := fun e => hIc (hIP.trans e.ge)
    obtain ⟨t, ht, htI⟩ : ∃ t ∈ hcompl (K := K) P, t ∈ ∏ Q ∈ s.erase P, Q := by
      have c1 : IsCoprime (∏ Q ∈ s.erase P, Q) P := IsCoprime.prod_left fun Q hQ =>
        Ideal.isCoprime_iff_sup_eq.2 ((hm Q (Finset.mem_of_mem_erase hQ)).coprime_of_ne hP
          (Finset.ne_of_mem_erase hQ))
      have c2 : IsCoprime (∏ Q ∈ s.erase P, Q) (conjIdeal (K := K) P) := IsCoprime.prod_left fun Q hQ =>
        Ideal.isCoprime_iff_sup_eq.2 ((hm Q (Finset.mem_of_mem_erase hQ)).coprime_of_ne hP' fun e =>
          hIc ((hle Q (Finset.mem_of_mem_erase hQ)).trans e.le))
      obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.1 (c1.mul_right c2)
      refine ⟨a, locBasic_mem_hcompl P a (fun h => hP.ne_top ?_) (fun h => hP'.ne_top ?_), ha⟩
      · rw [Ideal.eq_top_iff_one, ← hab]; exact P.add_mem h (Ideal.mul_le_inf hb).1
      · rw [Ideal.eq_top_iff_one, ← hab]; exact Ideal.add_mem _ h (Ideal.mul_le_inf hb).2
    have hPI : ∀ r ∈ P, ∃ t ∈ hcompl (K := K) P, t * r ∈ ∏ Q ∈ s, Q := fun r hr =>
      ⟨t, ht, by rw [← Finset.prod_erase_mul s _ hPs]; exact Ideal.mul_mem_mul htI hr⟩
    have a1 := (isomAct (𝓞 K) K V h g hg M).2.1 P
    have a2 := (isomAct (𝓞 K) K V h g hg L).2.1 P
    have d1 := (cL.gmap g).localise hP (hcompl (K := K) P) (genusBasic_hS P hP) hIP hPI (a1.trans hgM)
    have d2 := cN.localise hP (hcompl (K := K) P) (genusBasic_hS P hP) hIP hPI rfl
    obtain ⟨g', hg', -, hg2⟩ := GlobalTheory.Mass.Hyperplane.main K V h hK hs hn M' hM' P hP hne u' _ _ inf_le_left inf_le_left
      (equiv_of_cyc d1) (equiv_of_cyc d2)
    refine ⟨g' * g, (isom h).mul_mem hg' hg, ?_⟩
    have l1 : loc (K := K) P (gmap g L) ≤ loc (K := K) P M' := by
      rw [← hgM, ← a1]
      exact locBasic_locS_mono _ (Submodule.map_mono hLM)
    unfold loc at hg2 l1 a2 ⊢
    rw [locBasic_locS_inf, locBasic_locS_inf, locBasic_locS_idem, locBasic_locS_idem, inf_eq_right.2 l1,
      inf_eq_right.2 (locBasic_locS_mono _ hNM)] at hg2
    rw [genusBasic_gmap_mul, ← a2, hg2]
  intro P hP
  have hP' := conj_isMaximal hP
  have mem : ∀ Q : Ideal (𝓞 K), Q.IsMaximal → ∏ P ∈ s, P ≤ Q → Q ∈ s := fun Q hQ hle => by
    obtain ⟨Q', hQ', hle'⟩ := (hQ.isPrime.prod_le).1 hle
    rwa [← (hm Q' hQ').eq_of_le hQ.ne_top hle']
  by_cases h1 : ∏ P ∈ s, P ≤ P
  · exact key P (mem P hP h1)
  by_cases h2 : ∏ P ∈ s, P ≤ conjIdeal (K := K) P
  · have := key _ (mem _ hP' h2)
    unfold loc at this ⊢
    rwa [hcompl_conj] at this
  obtain ⟨t, ht, htI⟩ : ∃ t ∈ hcompl (K := K) P, t ∈ ∏ Q ∈ s, Q := by
    obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.1 h1
    obtain ⟨b, hb, hb'⟩ := SetLike.not_le_iff_exists.1 h2
    by_cases hac : a ∈ conjIdeal (K := K) P
    · by_cases hbp : b ∈ P
      · refine ⟨a + b, locBasic_mem_hcompl P _ (fun h => ha' ?_) (fun h => hb' ?_), Ideal.add_mem _ ha hb⟩
        · simpa using P.sub_mem h hbp
        · simpa using (conjIdeal (K := K) P).sub_mem h hac
      · exact ⟨b, locBasic_mem_hcompl P _ hbp hb', hb⟩
    · exact ⟨a, locBasic_mem_hcompl P _ ha' hac, ha⟩
  have eq : ∀ {A B : Submodule (𝓞 K) V}, B ≤ A → Cyc A B (∏ P ∈ s, P) →
      loc (K := K) P B = loc (K := K) P A := fun hle hc =>
    le_antisymm (locBasic_locS_mono _ hle)
      ((locBasic_locS_mono _ fun y hy => locBasic_mem_locS.2 ⟨t, ht, hc.smul_mem htI hy⟩).trans (locBasic_locS_idem _ _).le)
  rw [eq hLM cL, eq hNM cN]
  exact UnimodLoc.exists_isom_of_isUnimodularAt K V h hK hs hn M M' hM hM' P hP
    ((ld M hM.fg).2.1 uM P hP) ((ld M' hM'.fg).2.1 uM' P hP)
end Lattices
end GlobalTheory.Mass.CyclicGenus
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicGenus
section Primes
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem exists_half (hK : IsCMUnram K) {T : ℕ} (hT : T.Prime)
    (H : ∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) :
    ∃ s : Finset (Ideal (𝓞 K)), s.card = fDeg K ∧ (∀ P ∈ s, P.IsMaximal ∧ Ideal.absNorm P = T) ∧
      IsCoprime (∏ P ∈ s, P) (conjIdeal (K := K) (∏ P ∈ s, P)) ∧
      (∏ P ∈ s, P) * conjIdeal (K := K) (∏ P ∈ s, P) = Ideal.span {(T : 𝓞 K)} := by
  obtain ⟨S, hm, hp, hc⟩ := exists_primes hT H
  let e : Ideal (𝓞 K) ↪ Cardinal := embeddingToCardinal
  let s := S.filter fun P => e P < e (conjIdeal (K := K) P)
  have hS : ∀ P ∈ S, conjIdeal (K := K) P ∈ S := fun P hP =>
    (hm _).2 ⟨conj_isMaximal ((hm P).1 hP).1, mem_conj.2 (by rw [map_natCast]; exact ((hm P).1 hP).2)⟩
  have hinj : Function.Injective (conjIdeal (K := K) (R := 𝓞 K)) :=
    Function.Involutive.injective conj_conj
  have him : s.image (conjIdeal (K := K)) = S.filter fun P => ¬ e P < e (conjIdeal (K := K) P) := by
    ext P
    simp only [s, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨Q, ⟨hQ, hlt⟩, rfl⟩
      exact ⟨hS Q hQ, by rw [conj_conj]; exact hlt.not_gt⟩
    · rintro ⟨hP, hlt⟩
      refine ⟨_, ⟨hS P hP, ?_⟩, conj_conj P⟩
      rw [conj_conj]
      have h1 := (hm P).1 hP
      exact lt_of_le_of_ne (not_lt.1 hlt) fun h => conj_ne hK hT h1.1 (H P h1.1 h1.2).1 (e.injective h)
  have hsm : ∀ P ∈ s, P.IsMaximal := fun P hP => ((hm P).1 (Finset.mem_filter.1 hP).1).1
  refine ⟨s, ?_, fun P hP => ?_, ?_, ?_⟩
  · have h1 := Finset.card_filter_add_card_filter_not (s := S) fun P => e P < e (conjIdeal (K := K) P)
    rw [← him, Finset.card_image_of_injective _ hinj, hc] at h1
    have := hK.1
    have h2 := IsTotallyComplex.finrank (K := K)
    have h3 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    have h4 := IsTotallyComplex.nrRealPlaces_eq_zero (K := K)
    change s.card + s.card = _ at h1
    unfold fDeg
    omega
  · have h1 := (hm P).1 (Finset.mem_filter.1 hP).1
    exact ⟨h1.1, (H P h1.1 h1.2).1⟩
  · rw [conj_prod]
    refine IsCoprime.prod_left fun P hP => IsCoprime.prod_right fun Q hQ => ?_
    refine Ideal.isCoprime_iff_sup_eq.2 ((hsm P hP).coprime_of_ne (conj_isMaximal (hsm Q hQ)) ?_)
    rintro rfl
    have h1 := (Finset.mem_filter.1 hP).2
    rw [conj_conj] at h1
    exact h1.not_gt (Finset.mem_filter.1 hQ).2
  · rw [conj_prod, ← hp, ← Finset.prod_filter_mul_prod_filter_not S (fun P => e P < e (conjIdeal (K := K) P)),
      ← him, Finset.prod_image (fun _ _ _ _ h => hinj h)]
end Primes
end GlobalTheory.Mass.CyclicGenus
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicGenus
section Lattices
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable (h : V →ₗ⋆[K] V →ₗ[K] K) (hK : IsCMUnram K) (hs : h.IsSymm) (hn : h.Nondegenerate)
include hK hs hn
theorem forward (T : 𝓞 K) (S : Finset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, P.IsMaximal)
    (hp : ∏ P ∈ S, P = Ideal.span {T}) (L N : Submodule (𝓞 K) V) (hL : IsIntLat h L)
    (eL : (↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {T}))
    (hN : N ∈ genus h L) :
    IsIntLat h N ∧ Nonempty ((↥(dual h N) ⧸ N.comap (dual h N).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {T})) := by
  obtain ⟨h0, -, -, hg, -⟩ := DiscOrder.main K V h hK hs hn L hL
  obtain ⟨hNi, hd⟩ := hg N hN
  refine ⟨hNi, ?_⟩
  have ld := locDual (𝓞 K) K V h hs star_algebraMap_ringOfIntegers_mem_range
  have hc := cyc_of_equiv eL
  have hinf : ∀ r : 𝓞 K, (∀ P ∈ S, r ∈ P) ↔ r ∈ Ideal.span {T} := by
    intro r
    rw [← hp, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp
    · intro P hP Q hQ hne
      exact Ideal.isCoprime_iff_sup_eq.2 ((hS P hP).coprime_of_ne (hS Q hQ) hne)
  have tr : ∀ P : Ideal (𝓞 K), P.IsMaximal → ∀ r : 𝓞 K,
      (∀ y ∈ loc (K := K) P (dual h L), r • y ∈ loc (K := K) P L) ↔
        ∀ y ∈ loc (K := K) P (dual h N), r • y ∈ loc (K := K) P N := by
    intro P hP r
    obtain ⟨g, hg, hgL⟩ := hN.2 P hP
    refine transfer g ?_ hgL r
    obtain ⟨a1, a2, -, -, a5⟩ := isomAct (𝓞 K) K V h g hg L
    have b1 := (ld (gmap g L) (a5.2 hL.1).fg).1 P hP.isPrime
    have b2 := (ld N hN.1.fg).1 P hP.isPrime
    rw [b2.1, ← b2.2, ← hgL, ← a2 P, b1.2, ← b1.1, a1, (isomAct (𝓞 K) K V h g hg (dual h L)).2.1 P]
  obtain ⟨x, hx, hxa⟩ := exists_ann (A := dual h N) (B := N) S hS
    (fun r hr y hy => genusBasic_lg (K := K) N _ fun P hP =>
      (tr P hP r).1 (smul_loc _ fun z hz => hc.smul_mem ((hinf r).1 hr) hz) y (locBasic_le_locS _ _ hy))
    (fun P hP r hr => by
      by_contra hcon
      push Not at hcon
      obtain ⟨z, hz, -, hz2⟩ := hc
      obtain ⟨t, ht, htz⟩ := (tr P (hS P hP) r).2 (smul_loc _ hcon) z (locBasic_le_locS _ _ hz)
      rw [smul_smul, hz2, ← hinf] at htz
      exact ((hS P hP).isPrime.mem_or_mem (htz P hP)).elim (genusBasic_hS P (hS P hP) t ht) hr)
  obtain ⟨f, hf, -⟩ := exists_inj x hx (I := Ideal.span {T}) fun r => (hxa r).trans (hinf r)
  have c1 : Nat.card (↥(dual h N) ⧸ N.comap (dual h N).subtype) = Nat.card (𝓞 K ⧸ Ideal.span {T}) := by
    rw [← Nat.card_congr eL.toEquiv]
    exact hd
  have : Finite (↥(dual h N) ⧸ N.comap (dual h N).subtype) := Nat.finite_of_card_ne_zero (by
    change discN h N ≠ 0
    rwa [hd])
  exact ⟨(LinearEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨hf, c1.symm⟩)).symm⟩
end Lattices
end GlobalTheory.Mass.CyclicGenus
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicGenus
theorem main : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → h.Nondegenerate → ∀ T : ℕ, T.Prime → (∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) → (∃ s : Finset (Ideal (𝓞 K)), s.card = fDeg K ∧ (∀ P ∈ s, P.IsMaximal ∧ Ideal.absNorm P = T) ∧ IsCoprime (∏ P ∈ s, P) (conjIdeal (K := K) (∏ P ∈ s, P)) ∧ (∏ P ∈ s, P) * conjIdeal (K := K) (∏ P ∈ s, P) = Ideal.span {(T : 𝓞 K)}) ∧ ∀ L N : Submodule (𝓞 K) V, IsIntLat h L → Nonempty ((↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)})) → (N ∈ genus h L ↔ IsIntLat h N ∧ Nonempty ((↥(dual h N) ⧸ N.comap (dual h N).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)}))) := by
  intro K V _ _ _ _ _ _ _ _ h hK hs hn T hT H
  refine ⟨exists_half hK hT H, fun L N hL ⟨eL⟩ => ⟨fun hN => ?_, fun ⟨hN, eN⟩ => ⟨hN.1, ?_⟩⟩⟩
  · obtain ⟨S, hm, hp, -⟩ := exists_primes hT H
    exact forward h hK hs hn _ S (fun P hP => ((hm P).1 hP).1) hp L N hL eL hN
  · obtain ⟨s, -, hm, hco, hp⟩ := exists_half hK hT H
    have h0 : ∏ P ∈ s, P ≠ ⊥ := by
      intro e
      rw [e, Ideal.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at hp
      exact hT.ne_zero (by exact_mod_cast hp)
    have one := (GlobalTheory.Mass.SplitOver.main K V h hK hs hn _ h0 hco).1
    rw [hp] at one
    obtain ⟨M, ⟨hM, uM, hLM, ⟨cL⟩⟩, -⟩ := one L hL ⟨eL⟩
    obtain ⟨M', ⟨hM', uM', hNM, ⟨cN⟩⟩, -⟩ := one N hN eN
    exact backward h hK hs hn s (fun P hP => (hm P hP).1) hco L N M M' hM hM' uM uM' hLM hNM
      (cyc_of_equiv cL) (cyc_of_equiv cN)
end GlobalTheory.Mass.CyclicGenus
end
section
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopC.GlueCount
open Formalism.HermitianLatticesTheory GlobalTheory.Mass.RowPerp
variable (D : D7)
theorem main : ∀ (D : D7) (u : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), (Tu D u).Prime → 3 ≤ Tu D u → SplitsCompletely (E := D.host.E) (Tu D u) → IsBase D u F0 → IsRowLat D F0 Λ → ∀ L' ∈ Formalism.HermitianLatticesTheory.genus (D.sp.X 0).hT (L0X D Λ (lf D F0)), (glueSet D u L').Finite ∧ (glueSet D u L').ncard = (Tu D u - 1) ^ D.R.f := by
  intro D u F0 Λ hp _ hs ⟨he, hz⟩ hΛ L' hL'
  have h := (GlobalTheory.Mass.RowPerp.main D u F0 he hz).2 Λ hΛ
  obtain ⟨⟨h1, h2⟩, ⟨e⟩⟩ := ((GlobalTheory.Mass.CyclicGenus.main D.host.E (D.sp.X 0).V (D.sp.X 0).hT D.sp.cm.cmUnram
    (D.sp.X 0).herm (D.sp.X 0).nondeg (Tu D u) hp hs).2 _ _ h.1 h.2).1 hL'
  have hm : 0 < D.R.m := lt_of_lt_of_le (by norm_num) D.R.two_le_m
  refine ncard_glued (h := (hS D).hT) (ι := D.sp.iXY 0) (z := D.zmOf u) (B := Wb D) (hS D).herm
    (D.sp.iXY_isom 0 hm) (D.sp.X 0).nondeg hp.ne_zero (hz ▸ F0.z_norm) (fun w => ?_)
    (mem_Wb_iff D u F0 hp.ne_zero he hz) h1 h2 (GlobalTheory.Mass.CyclicGenus.cyc_of_equiv e) _ fun c h3 h4 => ?_
  · refine Formalism.MainNotions.hT_swap_zero ?_
    rw [D7.zmOf, map_smul, D.sp.zm_orth, smul_zero]
  · rw [← (GlobalTheory.real_places_facts D).2.2.1]
    exact GlobalTheory.NormOneSplit.card_norm_classes D.host.F D.host.E D.sp.cm _ hp hs c h3 h4
end GlobalTheory.LoopC.GlueCount
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.ncard_gluedMiddleLattices_eq_pow_prime_sub_one : ∀ (D : D7) (u : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), (Tu D u).Prime → 3 ≤ Tu D u → SplitsCompletely (E := D.host.E) (Tu D u) → IsBase D u F0 → IsRowLat D F0 Λ → ∀ L' ∈ Formalism.HermitianLatticesTheory.genus (D.sp.X 0).hT (L0X D Λ (lf D F0)), (glueSet D u L').Finite ∧ (glueSet D u L').ncard = (Tu D u - 1) ^ D.R.f := by
  first | exact @GlobalTheory.LoopC.GlueCount.main | exact GlobalTheory.LoopC.GlueCount.main | (intros; apply GlobalTheory.LoopC.GlueCount.main <;> assumption)
end
section
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
namespace GlobalTheory.LoopC.RowGlue
section Space
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {e f : Fin r → V}
variable {A B : Fin r → FractionalIdeal (𝓞 K)⁰ K} {L : Submodule (𝓞 K) V}
theorem IsHypFrame.mem_dual_glue (H : IsHypFrame h e f) (hL : ∀ w ∈ L, Mid h e f w) (h0 : ∀ a, B a ≠ 0)
    (hB : ∀ a, StarStable (B a)) (hA : ∀ a, A a = (B a)⁻¹) (v : V) :
    v ∈ dual h (sumS A e ⊔ L ⊔ sumS B f) ↔
      (∀ a, h (f a) v ∈ A a) ∧ (∀ a, h (e a) v ∈ B a) ∧ mid h e f v ∈ dual h L := by
  have hd := (dualBasic (𝓞 K) K V h H.symm star_algebraMap_ringOfIntegers_mem_range).2.2.1
  rw [hd, hd]
  simp only [Submodule.mem_inf, dualBasic_mem_dual, forall_sumS h]
  have k1 : ∀ a x, x ∈ A a ↔ ∀ y ∈ B a, star y * x ∈ (1 : Submodule (𝓞 K) K) := fun a x => by
    rw [hA, (hB a).mem_inv (h0 a)]
  have k2 : ∀ a x, x ∈ B a ↔ ∀ y ∈ A a, star y * x ∈ (1 : Submodule (𝓞 K) K) := fun a x => by
    rw [hA, ← ((hB a).inv (h0 a)).mem_inv (inv_ne_zero (h0 a)), inv_inv]
  have k3 : (∀ y ∈ L, h y (mid h e f v) ∈ (1 : Submodule (𝓞 K) K)) ↔ ∀ y ∈ L, h y v ∈ (1 : Submodule (𝓞 K) K) :=
    forall₂_congr fun y hy => by rw [H.pair_mid (hL y hy)]
  rw [k3, forall_congr' fun a => k1 a (h (f a) v), forall_congr' fun a => k2 a (h (e a) v)]
  tauto
end Space
end GlobalTheory.LoopC.RowGlue
end
end
section
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
namespace GlobalTheory.LoopC.RowGlue
section Space
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {r : ℕ}
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {e f : Fin r → V}
variable {A B : Fin r → FractionalIdeal (𝓞 K)⁰ K} {L : Submodule (𝓞 K) V}
theorem IsHypFrame.unimodular_iff (H : IsHypFrame h e f) (hL : ∀ w ∈ L, Mid h e f w) (h0 : ∀ a, B a ≠ 0)
    (hB : ∀ a, StarStable (B a)) (hA : ∀ a, A a = (B a)⁻¹) :
    IsUnimodular h (sumS A e ⊔ L ⊔ sumS B f) ↔ ∀ w, Mid h e f w → (w ∈ dual h L ↔ w ∈ L) := by
  constructor
  · intro hu w hw
    rw [← H.mem_glue_of_mid (A := A) (B := B) hL hw, ← hu, H.mem_dual_glue hL h0 hB hA, hw.mid_eq]
    exact ⟨fun a => ⟨fun b => by rw [(hw b).2]; exact (A b).zero_mem,
      fun b => by rw [(hw b).1]; exact (B b).zero_mem, a⟩, fun a => a.2.2⟩
  · intro hu
    ext v
    rw [H.mem_dual_glue hL h0 hB hA, H.mem_glue hL, hu _ (H.mid_mid v)]
end Space
end GlobalTheory.LoopC.RowGlue
end
end
section
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
namespace GlobalTheory.LoopC.RowGlue
section Ideals
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem StarStable.zpow {I : FractionalIdeal (𝓞 K)⁰ K} (h0 : I ≠ 0) (hI : StarStable I) (n : ℤ) :
    StarStable (I ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact hI.pow m
  · rw [zpow_neg, zpow_natCast]; exact (hI.pow m).inv (pow_ne_zero _ h0)
end Ideals
end GlobalTheory.LoopC.RowGlue
end
end
section
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
namespace GlobalTheory.LoopC.RowGlue
section Record
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {L : LatV D}
theorem glue_unimodular_iff (he : F0.e = D.sp.hypE) (hL : ∀ w ∈ L, w ∈ Wb D) :
    IsUnimodular (hS D).hT (XS D F0 ⊔ L ⊔ YS D) ↔ dual (hS D).hT L ⊓ toO (hS D) (Wb D) = L := by
  rw [glue_eq he, (hypFrame D).unimodular_iff (fun w hw => (mem_Wb D w).1 (hL w hw))
    (fun a => zpow_ne_zero _ (ddS_ne_zero D)) (fun a => (ddS_stable D).zpow (ddS_ne_zero D) _)
    (fun a => zpow_neg _ _)]
  refine ⟨fun H => Submodule.ext fun w => ⟨fun a => (H w ((mem_Wb D w).1 a.2)).1 a.1,
    fun a => ⟨(H w ((mem_Wb D w).1 (hL w a))).2 a, hL w a⟩⟩, fun H w hw => ⟨fun a => ?_, fun a => ?_⟩⟩
  · rw [← H]; exact ⟨a, (mem_Wb D w).2 hw⟩
  · rw [← H] at a; exact a.1
end Record
end GlobalTheory.LoopC.RowGlue
end
end
section
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
namespace GlobalTheory.LoopC.RowGlue
section Record
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {L : LatV D}
theorem mem_genus_of_unimodular {Λ : LatV D} (h1 : Submodule.IsLattice D.host.E Λ) (h2 : IsUnimodular (hS D).hT Λ) :
    Λ ∈ genus (hS D).hT (hS D).L0 := by
  refine ⟨h1, fun P hP => ?_⟩
  have k := fun (M : LatV D) (hM : M.FG) =>
    (locDual (𝓞 D.host.E) D.host.E (hS D).V (hS D).hT (hS D).herm star_algebraMap_ringOfIntegers_mem_range M hM).2.1
  exact GlobalTheory.Mass.UnimodLoc.exists_isom_of_isUnimodularAt _ _ _ D.sp.cm.cmUnram (hS D).herm (hS D).nondeg _ _
    (hS D).standardTuple_isLattice h1 P hP (k _ (hS D).standardTuple_isLattice.fg (hS D).baseLattice_isUnimodular P hP) (k _ h1.fg h2 P hP)
end Record
end GlobalTheory.LoopC.RowGlue
end
end
section
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
namespace GlobalTheory.LoopC.RowGlue
section Record
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {L : LatV D}
open scoped ENNReal
theorem main : ∀ (D : D7) (u : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), 1 ≤ Tu D u → IsBase D u F0 → IsRowLat D F0 Λ → (IsSplit D F0 Λ → Λ ⊓ toO (hS D) (Wb D) ∈ glueSet D u (L0X D Λ (lf D F0)) ∧ Lsub Λ (lf D F0) = (Λ ⊓ toO (hS D) (Wb D)) ⊔ toO (hS D) F0.X) ∧ (∀ L' : LatW D, ∀ L ∈ glueSet D u L', IsRowLat D F0 (XS D F0 ⊔ L ⊔ YS D) ∧ IsSplit D F0 (XS D F0 ⊔ L ⊔ YS D) ∧ (XS D F0 ⊔ L ⊔ YS D) ⊓ toO (hS D) (Wb D) = L) := by
  rintro D u F0 Λ - ⟨he, hz⟩ ⟨-, ⟨hlat, huni, hlift, hconv, hprim⟩, hX⟩
  refine ⟨fun hsp => ?_, ?_⟩
  · have hL : ∀ w ∈ Λ ⊓ toO (hS D) (Wb D), w ∈ Wb D := fun w hw => hw.2
    have hsub : Lsub Λ (lf D F0) = (Λ ⊓ toO (hS D) (Wb D)) ⊔ toO (hS D) F0.X := by
      rw [← glue_Lsub he hL, ← show Λ = _ from hsp]
    have hspan : spanE (hS D) (Λ ⊓ toO (hS D) (Wb D)) = Wb D := by
      refine le_antisymm (Submodule.span_le.2 hL) fun w hw => ?_
      obtain ⟨d, hd0, hd⟩ := GlobalTheory.Mass.RowPerp.exists_smul_mem hlat w
      have h1 : d • w ∈ Λ ⊓ toO (hS D) (Wb D) := ⟨hd, (toO (hS D) (Wb D)).smul_mem d hw⟩
      have h2 := Submodule.smul_mem _ (algebraMap (𝓞 D.host.E) D.host.E d)⁻¹ (Submodule.subset_span (R := D.host.E) h1)
      rwa [← algebraMap_smul D.host.E d w,
        inv_smul_smul₀ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 D.host.E) D.host.E)).mpr hd0)] at h2
    refine ⟨⟨hlat.fg.of_le inf_le_left, hspan, ?_, ⟨hz ▸ hlift.1, zmOf_mem_Wb u⟩, fun c hc => hprim c ?_, ?_⟩, hsub⟩
    · refine Eq.trans ?_ ((glue_unimodular_iff he hL).1 (by rwa [← show Λ = _ from hsp]))
      exact congrArg (fun U => dual (hS D).hT (Λ ⊓ toO (hS D) (Wb D)) ⊓ toO (hS D) U) hspan
    · rw [hsub]
      exact Submodule.mem_sup_left (hz ▸ hc)
    · ext w
      refine ⟨fun a => ⟨hsub.ge (Submodule.mem_sup_left a), ?_⟩, fun a => ?_⟩
      · change (hS D).hT F0.z (D.sp.iXY 0 w) = 0
        rw [hz]
        refine Formalism.MainNotions.hT_swap_zero ?_
        rw [D7.zmOf, map_smul, D.sp.zm_orth, smul_zero]
      · exact mem_of_mem_sup_X he hL (iXY_mem_Wb w) (hsub.le a.1)
  · rintro L' L ⟨hfg, hspan, hdual, hzL, hpr, -⟩
    have hL : ∀ w ∈ L, w ∈ Wb D := fun w hw => hspan.le (Submodule.subset_span hw)
    have h1 : Submodule.IsLattice D.host.E (XS D F0 ⊔ L ⊔ YS D) := by
      rw [glue_eq he]
      exact (hypFrame D).isLattice (fun a => zpow_ne_zero _ (ddS_ne_zero D)) (fun a => zpow_ne_zero _ (ddS_ne_zero D))
        hfg fun w hw => hspan.ge ((mem_Wb D w).2 hw)
    have h2 : IsUnimodular (hS D).hT (XS D F0 ⊔ L ⊔ YS D) := by
      refine (glue_unimodular_iff he hL).2 (Eq.trans ?_ hdual)
      exact congrArg (fun U => dual (hS D).hT L ⊓ toO (hS D) U) hspan.symm
    have h3 := glue_inf_Wb he hL
    refine ⟨⟨mem_genus_of_unimodular h1 h2, ⟨h1, h2, ⟨?_, rfl⟩, ?_, fun c hc => hpr c ?_⟩, glue_XLam he hL⟩, ?_, h3⟩
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hz ▸ hzL))
    · rw [glue_XLam he hL, ← hX]
      exact hconv
    · rw [glue_Lsub he hL] at hc
      exact mem_of_mem_sup_X he hL ((Wb D).smul_mem c (zmOf_mem_Wb u)) (hz ▸ hc)
    · rw [IsSplit, h3]
end Record
end GlobalTheory.LoopC.RowGlue
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.splitRowLattice_middle_iff_gluedLattice : ∀ (D : D7) (u : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), 1 ≤ Tu D u → IsBase D u F0 → IsRowLat D F0 Λ → (IsSplit D F0 Λ → Λ ⊓ toO (hS D) (Wb D) ∈ glueSet D u (L0X D Λ (lf D F0)) ∧ Lsub Λ (lf D F0) = (Λ ⊓ toO (hS D) (Wb D)) ⊔ toO (hS D) F0.X) ∧ (∀ L' : LatW D, ∀ L ∈ glueSet D u L', IsRowLat D F0 (XS D F0 ⊔ L ⊔ YS D) ∧ IsSplit D F0 (XS D F0 ⊔ L ⊔ YS D) ∧ (XS D F0 ⊔ L ⊔ YS D) ⊓ toO (hS D) (Wb D) = L) := by
  first | exact @GlobalTheory.LoopC.RowGlue.main | exact GlobalTheory.LoopC.RowGlue.main | (intros; apply GlobalTheory.LoopC.RowGlue.main <;> assumption)
end
section
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopC.GluingNum
variable (D : D7)
theorem gluingNum : ∀ (D : D7) (u : D.what₂.Word), (Tu D u).Prime → 3 ≤ Tu D u → SplitsCompletely (E := D.host.E) (Tu D u) → ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u → ∀ Λ : LatV D, IsRowLat D F0 Λ → ∀ M ∈ Formalism.HermitianLatticesTheory.genus (D.sp.X 0).hT (L0X D Λ (lf D F0)), {𝓛 : Submodule (𝓞 D.host.E) ((D.sp.X 0).V × D.host.E) | (∃ Λ', IsRowLat D F0 Λ' ∧ (Lsub Λ' (lf D F0)).comap (((D.sp.iXY 0).coprod (LinearMap.toSpanSingleton D.host.E (VS D).V F0.z)).restrictScalars (𝓞 D.host.E)) = 𝓛) ∧ 𝓛.comap ((LinearMap.inl D.host.E (D.sp.X 0).V D.host.E).restrictScalars (𝓞 D.host.E)) = M}.ncard = (Tu D u - 1) ^ D.R.f := by
  intro D u hp h3 hs F0 he hz Λ hΛ M hM
  have hB : IsBase D u F0 := ⟨he, hz⟩
  have h1 : 1 ≤ Tu D u := by omega
  rw [← (GlobalTheory.T.ncard_gluedMiddleLattices_eq_pow_prime_sub_one D u F0 Λ hp h3 hs hB hΛ M hM).2]
  have hinj : Set.InjOn (fun L : LatV D => L.comap (jz D (D.zmOf u))) (glueSet D u M) := by
    have aux : ∀ L₁ ∈ glueSet D u M, ∀ L₂ : LatV D,
        L₁.comap (jz D (D.zmOf u)) = L₂.comap (jz D (D.zmOf u)) → L₁ ≤ L₂ := by
      intro L₁ h₁ L₂ h x hx
      obtain ⟨p, rfl⟩ := exists_jz D u F0 hp.ne_zero he hz (le_Wb_of_mem D u h₁ hx)
      have : p ∈ L₁.comap (jz D (D.zmOf u)) := hx
      rw [h] at this
      exact this
    intro L₁ h₁ L₂ h₂ h
    exact le_antisymm (aux L₁ h₁ L₂ h) (aux L₂ h₂ L₁ h.symm)
  rw [← hinj.ncard_image]
  congr 1
  ext 𝓛
  rw [hz]
  constructor
  · rintro ⟨⟨Λ', hΛ', rfl⟩, hc⟩
    obtain ⟨n, hn, hsp, hrow⟩ := GlobalTheory.T.exists_frameFixing_isometry_split_rowLattice D u F0 Λ' hB hΛ' h1
    obtain ⟨hg, hL⟩ := (GlobalTheory.T.splitRowLattice_middle_iff_gluedLattice D u F0 _ h1 hB hrow).1 hsp
    have e : (Lsub Λ' (lf D F0)).comap (jz D (D.zmOf u)) =
        (Formalism.HermitianLatticesTheory.gmap n Λ' ⊓ toO (hS D) (Wb D)).comap (jz D (D.zmOf u)) := by
      rw [← Lsub_gmap D (lf D F0) Λ' n hn, hL, comap_sup_X D u F0 he _ inf_le_right]
    refine ⟨Formalism.HermitianLatticesTheory.gmap n Λ' ⊓ toO (hS D) (Wb D),
      ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, ?_⟩, e.symm⟩
    rw [← comap_jz_inl D (D.zmOf u), ← e]
    exact hc
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨hrow, hsp, hW⟩ := (GlobalTheory.T.splitRowLattice_middle_iff_gluedLattice D u F0 Λ h1 hB hΛ).2 M L hL
    have hL' := ((GlobalTheory.T.splitRowLattice_middle_iff_gluedLattice D u F0 _ h1 hB hrow).1 hsp).2
    refine ⟨⟨_, hrow, ?_⟩, ?_⟩
    · rw [hL', hW]
      exact comap_sup_X D u F0 he L (le_Wb_of_mem D u hL)
    · exact (comap_jz_inl D (D.zmOf u) L).trans hL.2.2.2.2.2
end GlobalTheory.LoopC.GluingNum
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.card_middleLattices_over_genus_lattice : ∀ (D : D7) (u : D.what₂.Word), (Tu D u).Prime → 3 ≤ Tu D u → SplitsCompletely (E := D.host.E) (Tu D u) → ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u → ∀ Λ : LatV D, IsRowLat D F0 Λ → ∀ M ∈ Formalism.HermitianLatticesTheory.genus (D.sp.X 0).hT (L0X D Λ (lf D F0)), {𝓛 : Submodule (𝓞 D.host.E) ((D.sp.X 0).V × D.host.E) | (∃ Λ', IsRowLat D F0 Λ' ∧ (Lsub Λ' (lf D F0)).comap (((D.sp.iXY 0).coprod (LinearMap.toSpanSingleton D.host.E (VS D).V F0.z)).restrictScalars (𝓞 D.host.E)) = 𝓛) ∧ 𝓛.comap ((LinearMap.inl D.host.E (D.sp.X 0).V D.host.E).restrictScalars (𝓞 D.host.E)) = M}.ncard = (Tu D u - 1) ^ D.R.f := by
  first | exact @GlobalTheory.LoopC.GluingNum.gluingNum | exact GlobalTheory.LoopC.GluingNum.gluingNum | (intros; apply GlobalTheory.LoopC.GluingNum.gluingNum <;> assumption)
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LoopC.RowsGenus
theorem main : ∀ (D : D7) (u : D.what₂.Word), (Tu D u).Prime → 3 ≤ Tu D u → SplitsCompletely (E := D.host.E) (Tu D u) → ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u → ∀ Λ : LatV D, IsRowLat D F0 Λ → ∀ Λ' : LatV D, IsRowLat D F0 Λ' → L0X D Λ' (lf D F0) ∈ Formalism.HermitianLatticesTheory.genus (D.sp.X 0).hT (L0X D Λ (lf D F0)) := by
  intro D u hp _ hs F0 he hz Λ hΛ Λ' hΛ'
  have h := (GlobalTheory.Mass.RowPerp.main D u F0 he hz).2
  exact ((GlobalTheory.Mass.CyclicGenus.main D.host.E (D.sp.X 0).V (D.sp.X 0).hT D.sp.cm.cmUnram (D.sp.X 0).herm
    (D.sp.X 0).nondeg (Tu D u) hp hs).2 _ _ (h Λ hΛ).1 (h Λ hΛ).2).2 (h Λ' hΛ')
end GlobalTheory.LoopC.RowsGenus
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.rowBaseLattices_mem_same_hermitianGenus : ∀ (D : D7) (u : D.what₂.Word), (Tu D u).Prime → 3 ≤ Tu D u → SplitsCompletely (E := D.host.E) (Tu D u) → ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u → ∀ Λ : LatV D, IsRowLat D F0 Λ → ∀ Λ' : LatV D, IsRowLat D F0 Λ' → L0X D Λ' (lf D F0) ∈ Formalism.HermitianLatticesTheory.genus (D.sp.X 0).hT (L0X D Λ (lf D F0)) := by
  first | exact @GlobalTheory.LoopC.RowsGenus.main | exact GlobalTheory.LoopC.RowsGenus.main | (intros; apply GlobalTheory.LoopC.RowsGenus.main <;> assumption)
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
theorem rows_sum (D : D7) (u : D.what₂.Word) (hp : (Tu D u).Prime) (h3 : 3 ≤ Tu D u)
    (hs : SplitsCompletely (E := D.host.E) (Tu D u)) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u) (what₂ : Finset (LatV D)) (hrows : IsRowReps D F0 what₂)
    (Λ₀ : LatV D) (hΛ₀ : IsRowLat D F0 Λ₀) (reps : Finset (LatW D))
    (hreps : Formalism.ThetaLiftIndependence.IsClassReps (D.sp.X 0).hT (L0X D Λ₀ (lf D F0)) reps) (N : LatW D → ℝ≥0∞)
    (hN : ∀ γ ∈ Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT, ∀ L, N (Formalism.HermitianLatticesTheory.gmap γ L) = N L) :
    ∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) * N (L0X D Λ (lf D F0)) =
      (((Tu D u - 1) ^ D.R.f : ℕ) : ℝ≥0∞) *
        ∑ L' ∈ reps, ENNReal.ofReal ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT L') : ℝ))⁻¹ * N L' := by
  classical
  letI iW : MulAction (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT) (LatW D) := actW D
  letI iWE : MulAction (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT)
      (Submodule (𝓞 D.host.E) ((D.sp.X 0).V × D.host.E)) := actWE D
  have hT0 : ((Tu D u : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hz' : F0.z = (D.cOf u)⁻¹ • D.sp.zm := hz.trans rfl
  have hlift := GlobalTheory.T.row_lattices_same_middle_conjugate_unipotent D u hp h3 hs F0 he hz
  let p : Submodule (𝓞 D.host.E) ((D.sp.X 0).V × D.host.E) → LatW D := fun 𝓛 =>
    𝓛.comap ((LinearMap.inl D.host.E (D.sp.X 0).V D.host.E).restrictScalars (𝓞 D.host.E))
  have hp_eq : ∀ (g : Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT) 𝓛, p (g • 𝓛) = g • p 𝓛 := by
    intro g 𝓛
    ext w
    show (w, (0 : D.host.E)) ∈ Formalism.HermitianLatticesTheory.gmap (hat g.1) 𝓛 ↔ w ∈ Formalism.HermitianLatticesTheory.gmap g.1 (p 𝓛)
    rw [Formalism.HermitianLatticesTheory.isomAct_mem_gmap, Formalism.HermitianLatticesTheory.isomAct_mem_gmap]
    rfl
  let 𝒜 : Set (Submodule (𝓞 D.host.E) ((D.sp.X 0).V × D.host.E)) :=
    {𝓛 | ∃ Λ', IsRowLat D F0 Λ' ∧ latL D F0 Λ' = 𝓛}
  have h𝒜 : ∀ (g : Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT), ∀ a ∈ 𝒜, g • a ∈ 𝒜 := by
    rintro g _ ⟨Λ', hΛ', rfl⟩
    obtain ⟨γ, hγ, hγe, hind⟩ := exists_ext he hz' hT0 g.2
    exact ⟨Formalism.HermitianLatticesTheory.gmap γ Λ', rowLat_gmap hγ hγe hΛ', latL_gmap hγ hind Λ'⟩
  have hrow : ∀ a ∈ 𝒜, ∃! Λ, Λ ∈ what₂ ∧
      ∃ g : Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT, g • latL D F0 Λ = a := by
    rintro _ ⟨Λ', hΛ', rfl⟩
    obtain ⟨Λ'', ⟨hΛ''s, γ, hγ, hγΛ⟩, huniq⟩ := hrows.2 Λ' hΛ'
    obtain ⟨g, hg, hind⟩ := exists_res he hz' hT0 hγ
    refine ⟨Λ'', ⟨hΛ''s, ⟨g, hg⟩, ?_⟩, ?_⟩
    · show Formalism.HermitianLatticesTheory.gmap (hat g) (latL D F0 Λ'') = latL D F0 Λ'
      rw [← hγΛ, latL_gmap hγ hind]
    · rintro Λ₁ ⟨hΛ₁s, g₁, hg₁⟩
      apply huniq
      refine ⟨hΛ₁s, ?_⟩
      obtain ⟨γ₁, hγ₁, hγ₁e, hind₁⟩ := exists_ext he hz' hT0 g₁.2
      have hrow₁ : IsRowLat D F0 Λ₁ := hrows.1 Λ₁ hΛ₁s
      have hL : latL D F0 (Formalism.HermitianLatticesTheory.gmap γ₁ Λ₁) = latL D F0 Λ' := by
        rw [latL_gmap hγ₁ hind₁]
        exact hg₁
      have hLs := Lsub_eq_of_latL he hz' hT0 hL
      obtain ⟨n, hn, -, hnΛ⟩ := hlift _ _ (rowLat_gmap hγ₁ hγ₁e hrow₁) hΛ' hLs
      exact ⟨n * γ₁, mul_mem_stabF D F0 hn hγ₁, by rw [GlobalTheory.RowMassCompare.gmap_mul', hnΛ]⟩
  have hpL : ∀ Λ, p (latL D F0 Λ) = L0X D Λ (lf D F0) := by
    intro Λ
    ext w
    exact (GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms.mem_orthModIsotropicLatticePerpNegative_iff D u F0 hz Λ w).symm
  have hreps' : ∀ a ∈ 𝒜, ∃! M, M ∈ reps ∧ ∃ g : Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT, g • M = p a := by
    rintro _ ⟨Λ', hΛ', rfl⟩
    rw [hpL]
    obtain ⟨M, ⟨hMs, g, hg, hgM⟩, huniq⟩ :=
      hreps.2 _ (GlobalTheory.T.rowBaseLattices_mem_same_hermitianGenus D u hp h3 hs F0 he hz Λ₀ hΛ₀ Λ' hΛ')
    refine ⟨M, ⟨hMs, ⟨g, hg⟩, hgM⟩, ?_⟩
    rintro M' ⟨hM's, g', hg'⟩
    exact huniq M' ⟨hM's, g'.1, g'.2, hg'⟩
  have hcount : ∀ M ∈ reps, {a | a ∈ 𝒜 ∧ p a = M}.ncard = (Tu D u - 1) ^ D.R.f := by
    intro M hM
    exact GlobalTheory.T.card_middleLattices_over_genus_lattice D u hp h3 hs F0 he hz Λ₀ hΛ₀ M (hreps.1 M hM)
  have hc : (Tu D u - 1) ^ D.R.f ≠ 0 := pow_ne_zero _ (by omega)
  have key := sum_over_fibres p hp_eq 𝒜 h𝒜 what₂ (latL D F0)
    (fun Λ hΛ => ⟨Λ, hrows.1 Λ hΛ, rfl⟩) hrow reps hreps' ((Tu D u - 1) ^ D.R.f) hc hcount N
    (fun g M => hN g.1 g.2 M)
  have hL : ∀ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) * N (L0X D Λ (lf D F0)) =
      ENNReal.ofReal ((Nat.card (MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT)
        (latL D F0 Λ)) : ℝ))⁻¹ * N (p (latL D F0 Λ)) := by
    intro Λ hΛ
    have hc' : Nat.card (autLz D F0 Λ) =
        Nat.card (MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT) (latL D F0 Λ)) := by
      rw [card_autLz he hz' hT0 hlift (hrows.1 Λ hΛ)]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun g => Iff.rfl))
    show ENNReal.ofReal ((Nat.card (autLz D F0 Λ) : ℝ))⁻¹ * _ = _
    rw [hc', hpL]
  have hR : ∀ M ∈ reps, ENNReal.ofReal ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT M) : ℝ))⁻¹ * N M =
      ENNReal.ofReal ((Nat.card (MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT) M) : ℝ))⁻¹ *
        N M := by
    intro M _
    have e : Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT M) =
        Nat.card (MulAction.stabilizer (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT) M) :=
      Nat.card_congr
        { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          invFun := fun y => ⟨y.1.1, show _ ∧ _ from ⟨y.1.2, y.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [e]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  exact key
end GlobalTheory.MeanGenus
end
end
section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
theorem mean_rows_eq_mean_genus : ∀ (D : D7) (u : D.what₂.Word), (Tu D u).Prime → 3 ≤ Tu D u → SplitsCompletely (E := D.host.E) (Tu D u) → ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u → ∀ what₂ : Finset (LatV D), IsRowReps D F0 what₂ → ∀ Λ₀ : LatV D, IsRowLat D F0 Λ₀ → ∀ reps : Finset (LatW D), Formalism.ThetaLiftIndependence.IsClassReps (D.sp.X 0).hT (L0X D Λ₀ (lf D F0)) reps → ∀ N : LatW D → ℕ∞, (∀ γ ∈ Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT, ∀ L, N (Formalism.HermitianLatticesTheory.gmap γ L) = N L) → (∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) * (N (L0X D Λ (lf D F0)) : ℝ≥0∞)) * ENNReal.ofReal (Formalism.HermitianLatticesTheory.mass (D.sp.X 0).hT (L0X D Λ₀ (lf D F0))) = (∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ)) * ∑ L' ∈ reps, ENNReal.ofReal ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT L') : ℝ))⁻¹ * (N L' : ℝ≥0∞) := by
  intro D u hp h3 hs F0 he hz what₂ hrows Λ₀ hΛ₀ reps hreps N hN
  classical
  have hex : ∃ s, Formalism.ThetaLiftIndependence.IsClassReps (D.sp.X 0).hT (L0X D Λ₀ (lf D F0)) s := ⟨reps, hreps⟩
  have h1 := rows_sum D u hp h3 hs F0 he hz what₂ hrows Λ₀ hΛ₀ reps hreps (fun L => (N L : ℝ≥0∞))
    (fun γ hγ L => by simp only [hN γ hγ L])
  have h2 := rows_sum D u hp h3 hs F0 he hz what₂ hrows Λ₀ hΛ₀ hex.choose hex.choose_spec
    (fun _ => 1) (fun _ _ _ => rfl)
  have hm : ENNReal.ofReal (Formalism.HermitianLatticesTheory.mass (D.sp.X 0).hT (L0X D Λ₀ (lf D F0))) =
      ∑ L' ∈ hex.choose, ENNReal.ofReal ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT L') : ℝ))⁻¹ := by
    rw [Formalism.HermitianLatticesTheory.mass, dif_pos hex, ENNReal.ofReal_sum_of_nonneg]
    intro L' _
    positivity
  beta_reduce at h1 h2
  simp only [mul_one] at h2
  rw [h1, hm, h2]
  ring
end GlobalTheory.MeanGenus
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (u : D.what₂.Word), (Tu D u).Prime → 3 ≤ Tu D u → SplitsCompletely (E := D.host.E) (Tu D u) → ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u → ∀ what₂ : Finset (LatV D), IsRowReps D F0 what₂ → ∀ Λ₀ : LatV D, IsRowLat D F0 Λ₀ → ∀ reps : Finset (LatW D), Formalism.ThetaLiftIndependence.IsClassReps (D.sp.X 0).hT (L0X D Λ₀ (lf D F0)) reps → ∀ N : LatW D → ℕ∞, (∀ γ ∈ Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT, ∀ L, N (Formalism.HermitianLatticesTheory.gmap γ L) = N L) → (∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ) * (N (L0X D Λ (lf D F0)) : ℝ≥0∞)) * ENNReal.ofReal (Formalism.HermitianLatticesTheory.mass (D.sp.X 0).hT (L0X D Λ₀ (lf D F0))) = (∑ Λ ∈ what₂, ENNReal.ofReal (wRow D F0 Λ)) * ∑ L' ∈ reps, ENNReal.ofReal ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT L') : ℝ))⁻¹ * (N L' : ℝ≥0∞) := by
  first | exact @GlobalTheory.MeanGenus.mean_rows_eq_mean_genus | exact GlobalTheory.MeanGenus.mean_rows_eq_mean_genus | (intros; apply GlobalTheory.MeanGenus.mean_rows_eq_mean_genus <;> assumption)
