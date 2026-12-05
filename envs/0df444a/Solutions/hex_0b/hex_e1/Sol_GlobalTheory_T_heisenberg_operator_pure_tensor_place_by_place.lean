-- Prove2me | solution 1 for GlobalTheory.T.heisenberg_operator_pure_tensor_place_by_place
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:28:16.117485+00:00
-- url     : https://prove2.me/submissions/a40b5bab-25a3-420d-8b25-12750ba1ae01

import Mathlib
import Definitions.hex_25.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorPureTensorPlaceByPlace
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_3e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorPureTensorPlaceByPlaceStatement
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_46.hex_2b.Thm_GlobalTheory_FinTranslate_continuous_symplOH
import Theorems.hex_d9.hex_26.Thm_GlobalTheory_FinTranslate_ker_mem_nhds
import Theorems.hex_4e.hex_b5.Thm_GlobalTheory_FinTranslate_symplOH_neg_right
import Theorems.hex_34.hex_72.Thm_GlobalTheory_FinTranslate_symplOH_smul_left
import Theorems.hex_c9.hex_e3.Thm_GlobalTheory_FinTranslate_symplOH_smul_right
import Theorems.hex_33.hex_a2.Thm_GlobalTheory_FockIndep_dRho_add
import Theorems.hex_91.hex_9b.Thm_GlobalTheory_FockIndep_dRho_comm
import Theorems.hex_7f.hex_29.Thm_GlobalTheory_FockIndep_dRho_smul
import Theorems.hex_d0.hex_5c.Thm_GlobalTheory_HeisThetaLaws_heis_theta_laws
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_ThetaFacts_std
import Theorems.hex_a6.hex_13.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_heisO_apply_zero
import Theorems.hex_5c.hex_31.Thm_GlobalTheory_Mem_ThetaNonzero_exists_thetaO_ne_zero
import Theorems.hex_d7.hex_b3.Thm_GlobalTheory_PlaceStable_dRho_heisO
import Theorems.hex_7e.hex_e4.Thm_GlobalTheory_PlaceStable_heisO_swap
import Theorems.hex_9c.hex_85.Thm_GlobalTheory_PlaceStable_isFockVacAt_heisO
import Theorems.hex_38.hex_c1.Thm_GlobalTheory_PlaceStable_isLatVac_map
import Theorems.hex_92.hex_2f.Thm_GlobalTheory_PlaceStable_latO_empty
import Theorems.hex_d5.hex_2d.Thm_GlobalTheory_PlaceStable_symplO_of_place
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_PlaceStable_wAt_wAt
import Theorems.hex_c5.hex_ce.Thm_GlobalTheory_PlaceStable_wAt_wAt_ne
import Theorems.hex_c0.hex_f7.Thm_GlobalTheory_PlaceTensor_base_inf
import Theorems.hex_92.hex_e6.Thm_GlobalTheory_PlaceTensor_base_std
import Theorems.hex_db.hex_65.Thm_GlobalTheory_PlaceTensor_base_theta
import Theorems.hex_f5.hex_53.Thm_GlobalTheory_PlaceTensor_base_vacAt
import Theorems.hex_7b.hex_2b.Thm_GlobalTheory_PlaceTensor_latO_mono
import Theorems.hex_87.hex_71.Thm_GlobalTheory_PlaceTensor_wAt_eq_smul
import Theorems.hex_68.hex_05.Thm_GlobalTheory_PlaceTensorHeis_cocycle_two
import Theorems.hex_4b.hex_37.Thm_GlobalTheory_PlaceTensorHeis_symplO_wAt
import Theorems.hex_a1.hex_21.Thm_GlobalTheory_PlaceTensorHeis_wAt_mem
import Theorems.hex_08.hex_7f.Thm_GlobalTheory_PlaceTensorHeis_wAt_off
import Theorems.hex_ad.hex_53.Thm_GlobalTheory_PlaceTensorHeis_wAt_on
import Theorems.hex_22.hex_f6.Thm_GlobalTheory_PlaceTensorHeis_wAt_two
import Theorems.hex_88.hex_7e.Thm_GlobalTheory_SplitScalar_heisL_apply
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_SplitScalar_symplOH_add_self
import Theorems.hex_6e.hex_ec.Thm_GlobalTheory_SplitScalar_symplO_skew
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_SplitScalar_symplO_zero_left
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SplitScalar_symplO_zero_right
import Theorems.hex_10.hex_93.Thm_GlobalTheory_T_cmAdeleIdempotentOfPlace_properties
import Theorems.hex_4b.hex_2c.Thm_GlobalTheory_T_exists_eq_sum_weilComponents_add_two_smul_lattice
import Theorems.hex_82.hex_ca.Thm_GlobalTheory_T_weilMatrixComponentAtPlace_mem_completedLattice
import Theorems.hex_5f.hex_20.Thm_GlobalTheory_ThetaAllChar_ae_zero_of_small
import Theorems.hex_6c.hex_32.Thm_GlobalTheory_ThetaAllChar_chi_add_left
import Theorems.hex_e5.hex_82.Thm_GlobalTheory_ThetaAllChar_chi_ker
import Theorems.hex_5a.hex_a5.Thm_GlobalTheory_ThetaAllChar_chi_rat
import Theorems.hex_56.hex_19.Thm_GlobalTheory_ThetaAllChar_chi_zero
import Theorems.hex_4b.hex_03.Thm_GlobalTheory_ThetaAllChar_chi_zero_left
import Theorems.hex_d6.hex_7f.Thm_GlobalTheory_ThetaAllChar_continuous_chi
import Theorems.hex_3a.hex_b7.Thm_GlobalTheory_ThetaAllChar_covolOneExists
import Theorems.hex_2f.hex_86.Thm_GlobalTheory_ThetaAllChar_dHeisWord_add
import Theorems.hex_d8.hex_21.Thm_GlobalTheory_ThetaAllChar_dHeisWord_concat
import Theorems.hex_96.hex_8b.Thm_GlobalTheory_ThetaAllChar_dHeisWord_smul
import Theorems.hex_17.hex_bd.Thm_GlobalTheory_ThetaAllChar_dHeis_one_mul
import Theorems.hex_fc.hex_6c.Thm_GlobalTheory_ThetaAllChar_exists_bound
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_ThetaAllChar_exists_std
import Theorems.hex_0c.hex_3b.Thm_GlobalTheory_ThetaAllChar_exists_zero_ne
import Theorems.hex_13.hex_ed.Thm_GlobalTheory_ThetaAllChar_hasDerivAt_and_isTheta
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_ThetaAllChar_heisO_one_apply
import Theorems.hex_24.hex_4c.Thm_GlobalTheory_ThetaAllChar_heisO_one_mul
import Theorems.hex_ae.hex_93.Thm_GlobalTheory_ThetaAllChar_heisO_rat
import Theorems.hex_be.hex_71.Thm_GlobalTheory_ThetaAllChar_isExpChar_of_isCharAF
import Theorems.hex_0f.hex_8e.Thm_GlobalTheory_ThetaAllChar_isExpChar_one
import Theorems.hex_a5.hex_ca.Thm_GlobalTheory_ThetaAllChar_isTheta_dHeisWord
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_ThetaAllChar_isTheta_heis
import Theorems.hex_f0.hex_50.Thm_GlobalTheory_ThetaAllChar_isTheta_mul
import Theorems.hex_86.hex_9a.Thm_GlobalTheory_ThetaAllChar_isTheta_one_mul
import Theorems.hex_4f.hex_94.Thm_GlobalTheory_ThetaAllChar_isTheta_sum
import Theorems.hex_67.hex_2c.Thm_GlobalTheory_ThetaAllChar_lintegral_sq_le
import Theorems.hex_da.hex_59.Thm_GlobalTheory_ThetaAllChar_norm_chi
import Theorems.hex_bd.hex_0a.Thm_GlobalTheory_ThetaAllChar_periodic_of_one
import Theorems.hex_ea.hex_ba.Thm_GlobalTheory_ThetaAllChar_smul_mem_ratL
import Theorems.hex_65.hex_28.Thm_GlobalTheory_ThetaClosed_isThetaFunO_heisO_all
import Theorems.hex_7a.hex_2e.Thm_GlobalTheory_ThetaPairingLaws_ipO_self
import Theorems.hex_31.hex_29.Thm_GlobalTheory_ThetaSquare_theta_square_integrable
import Theorems.hex_9f.hex_95.Thm_GlobalTheory_WeilVacMove_contDiff_additive
import Theorems.hex_d6.hex_3a.Thm_GlobalTheory_WeilVacMove_continuous_symplOH
import Theorems.hex_35.hex_21.Thm_GlobalTheory_WeilVacMove_eq_zero_of_ae_fundamentalDomain
import Theorems.hex_a7.hex_44.Thm_GlobalTheory_WeilVacMove_fst_symplOH
import Theorems.hex_37.hex_f8.Thm_GlobalTheory_WeilVacMove_isTheta_add
import Theorems.hex_6b.hex_fb.Thm_GlobalTheory_WeilVacMove_isTheta_dRho
import Theorems.hex_f7.hex_01.Thm_GlobalTheory_WeilVacMove_isTheta_smul
import Theorems.hex_9e.hex_0f.Thm_GlobalTheory_WeilVacMove_isTheta_sub
import Theorems.hex_55.hex_d8.Thm_GlobalTheory_WeilVacMove_snd_symplOH
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_WeilVacMove_symplOH_skew
import Theorems.hex_da.hex_03.Thm_GlobalTheory_exists_summation_kernel_periodic
import Theorems.hex_32.hex_3a.Thm_GlobalTheory_fourierCoeff_mul_char_conv_and_hasDerivAt
import Theorems.hex_e6.hex_e3.Thm_GlobalTheory_meanSquare_addFundamentalDomain_of_cocompact
import Theorems.hex_57.hex_e1.Thm_GlobalTheory_mean_periodic_indep_of_covolume_one
import Theorems.hex_6c.hex_7b.Thm_GlobalTheory_trigPoly_dense_periodic
import Theorems.hex_50.hex_9c.Thm_P2M_GlobalTheory_ThetaAllChar_continuous_smul__5eecef017cca
import Theorems.hex_55.hex_2a.Thm_P2M_GlobalTheory_ThetaAllChar_norm_periodic__663210bc16d5
import Theorems.hex_1c.hex_a3.Thm_P2M_GlobalTheory_ThetaAllChar_smul_fin__22ba720d4838
import Theorems.hex_5d.hex_9c.Thm_P2M_GlobalTheory_ThetaAllChar_smul_real__f47ca103ac32
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceTensorHeis
open GlobalTheory.SplitScalar GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
private theorem addChar_sum_eq_prod' (ψ : AddChar (AF D.host.F) ℂ) (s : Finset (Place D)) (g : Place D → AF D.host.F) :
    ψ (∑ p ∈ s, g p) = ∏ p ∈ s, ψ (g p) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, AddChar.map_zero_eq_one]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, AddChar.map_add_eq_mul, ih]
end GlobalTheory.PlaceTensorHeis
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LatVac
variable {D : D7}
end GlobalTheory.LatVac
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LatVac
variable {D : D7}
end GlobalTheory.LatVac
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LatVac
variable {D : D7}
end GlobalTheory.LatVac
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LatVac
variable {D : D7}
end GlobalTheory.LatVac
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceTensorHeis
open GlobalTheory.SplitScalar GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
theorem wAt_wAt (p : Place D) (w : WO S T) : wAt p (wAt p w) = wAt p w := by
  rw [wAt_eq_smul, wAt_eq_smul, smul_smul, (GlobalTheory.T.cmAdeleIdempotentOfPlace_properties D).1 p]
end GlobalTheory.PlaceTensorHeis
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceTensorHeis
open GlobalTheory.SplitScalar GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
private theorem symplO_sum_wAt_left (P : Finset (Place D)) (x y : WO S T) :
    symplO S T (∑ q ∈ P, wAt q x) y = ∑ q ∈ P, symplO S T (wAt q x) (wAt q y) := by
  induction P using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, GlobalTheory.SplitScalar.symplO_zero_left]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, GlobalTheory.LatVac.symplO_add_left, ih, ← symplO_wAt, wAt_wAt]
end GlobalTheory.PlaceTensorHeis
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceTensorHeis
open GlobalTheory.SplitScalar GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
private theorem wAt_add' (p : Place D) (x y : WO S T) : wAt p (x + y) = wAt p x + wAt p y := by
  rw [wAt_eq_smul, wAt_eq_smul, wAt_eq_smul, smul_add]
end GlobalTheory.PlaceTensorHeis
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceTensorHeis
open GlobalTheory.SplitScalar GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
theorem symplO_split {P : Finset (Place D)} {w r w' r' : WO S T} (h : w = ∑ q ∈ P, wAt q w + r)
    (h' : w' = ∑ q ∈ P, wAt q w' + r') :
    symplO S T w w' = ∑ q ∈ P, symplO S T (wAt q w) (wAt q w') + symplO S T r r' := by
  have hr : ∀ q ∈ P, wAt q r = 0 := fun q hq => wAt_on h hq
  have hr' : ∀ q ∈ P, wAt q r' = 0 := fun q hq => wAt_on h' hq
  have hB : ∀ q ∈ P, wAt q (∑ q' ∈ P, wAt q' w') = wAt q w' := by
    intro q hq
    have e : wAt q w' = wAt q (∑ q' ∈ P, wAt q' w' + r') := by rw [← h']
    rw [wAt_add', hr' q hq, add_zero] at e
    exact e.symm
  have s1 : ∑ q ∈ P, symplO S T (wAt q w) (wAt q (∑ q' ∈ P, wAt q' w')) =
      ∑ q ∈ P, symplO S T (wAt q w) (wAt q w') :=
    Finset.sum_congr rfl fun q hq => by rw [hB q hq]
  have s2 : ∑ q ∈ P, symplO S T (wAt q w) (wAt q r') = 0 :=
    Finset.sum_eq_zero fun q hq => by rw [hr' q hq, GlobalTheory.SplitScalar.symplO_zero_right]
  have s3 : ∑ q ∈ P, symplO S T (wAt q w') (wAt q r) = 0 :=
    Finset.sum_eq_zero fun q hq => by rw [hr q hq, GlobalTheory.SplitScalar.symplO_zero_right]
  conv_lhs => rw [h, h']
  rw [GlobalTheory.LatVac.symplO_add_left, GlobalTheory.LatVac.symplO_add_right, GlobalTheory.LatVac.symplO_add_right,
    symplO_sum_wAt_left, symplO_sum_wAt_left, GlobalTheory.SplitScalar.symplO_skew S T (∑ q ∈ P, wAt q w') r,
    symplO_sum_wAt_left, s1, s2, s3, add_zero, neg_zero, zero_add]
end GlobalTheory.PlaceTensorHeis
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceTensorHeis
open GlobalTheory.SplitScalar GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
private theorem eq_zero_of_add_self_eq_zero_AF {a : AF D.host.F} (h : a + a = 0) : a = 0 := by
  have h2 : IsUnit (2 : AF D.host.F) := by
    rw [← map_ofNat (algebraMap D.host.F (AF D.host.F)) 2]
    exact (IsUnit.mk0 (2 : D.host.F) two_ne_zero).map _
  rw [← two_mul] at h
  exact h2.mul_right_eq_zero.mp h
end GlobalTheory.PlaceTensorHeis
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceTensorHeis
open GlobalTheory.SplitScalar GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
private theorem symplOH_eq_sum_wAt_add_of_decomp {P : Finset (Place D)} {w r w' r' : WO S T} (h : w = ∑ q ∈ P, wAt q w + r)
    (h' : w' = ∑ q ∈ P, wAt q w' + r') :
    symplOH S T w w' = ∑ q ∈ P, symplOH S T (wAt q w) (wAt q w') + symplOH S T r r' := by
  apply sub_eq_zero.mp
  apply eq_zero_of_add_self_eq_zero_AF
  rw [sub_add_sub_comm, GlobalTheory.SplitScalar.symplOH_add_self, add_add_add_comm, ← Finset.sum_add_distrib]
  simp only [GlobalTheory.SplitScalar.symplOH_add_self]
  rw [symplO_split h h', sub_self]
end GlobalTheory.PlaceTensorHeis
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceTensorHeis
open GlobalTheory.SplitScalar GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem cocycle_prod (hψ : IsStdChar D ψ (-1)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) (w w' : WO S T) :
    ∃ P : Finset (Place D), (∀ p ∉ P, ψ (symplOH S T (wAt p w) (wAt p w')) = 1) ∧
      ψ (symplOH S T w w') = ∏ p ∈ P, ψ (symplOH S T (wAt p w) (wAt p w')) := by
  classical
  obtain ⟨P₀, hP₀⟩ := GlobalTheory.T.exists_eq_sum_weilComponents_add_two_smul_lattice D S T ΛS ΛT hS hT w
  obtain ⟨P₁, hP₁⟩ := GlobalTheory.T.exists_eq_sum_weilComponents_add_two_smul_lattice D S T ΛS ΛT hS hT w'
  obtain ⟨u, hu, hw⟩ := hP₀ (P₀ ∪ P₁) (fun _ hx => Finset.mem_union_left _ hx)
  obtain ⟨u', hu', hw'⟩ := hP₁ (P₀ ∪ P₁) (fun _ hx => Finset.mem_union_right _ hx)
  refine ⟨P₀ ∪ P₁, fun p hp => ?_, ?_⟩
  · rw [wAt_off hw hp, wAt_off hw' hp, wAt_two, wAt_two]
    exact cocycle_two hψ hS hT (wAt_mem hu p) (wAt_mem hu' p)
  · rw [symplOH_eq_sum_wAt_add_of_decomp hw hw', AddChar.map_add_eq_mul, cocycle_two hψ hS hT hu hu', mul_one,
      addChar_sum_eq_prod']
end GlobalTheory.PlaceTensorHeis
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceStable
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
theorem heis_stable : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsStdChar D ψ (-1) → IsInfFam θ → ∀ f : WO S T → ℂ, IsThetaFunO ψ S T f → (∀ (q : Place D) (w : WO S T), wAt q w = 0 → VacAt ψ θ S T sS sT ΛS ΛT q f → VacAt ψ θ S T sS sT ΛS ΛT q (heisO ψ S T w f)) ∧ ∀ (p : Place D), IsLocal ψ θ S T sS sT ΛS ΛT p f → (∀ w : WO S T, IsLocal ψ θ S T sS sT ΛS ΛT p (heisO ψ S T (wAt p w) f)) ∧ (∀ (c : ℂ) g, IsLocal ψ θ S T sS sT ΛS ΛT p g → IsLocal ψ θ S T sS sT ΛS ΛT p (c • f + g)) ∧ ∀ τ : D.what₂.Tau, p = .inr τ → ∀ z, IsLocal ψ θ S T sS sT ΛS ΛT p (Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z f) := by
  intro D ψ θ S T sS sT ΛS ΛT hψ hθ f hf
  refine ⟨fun q w hw hv => ?_, fun p hp => ⟨fun w => ⟨GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ hf _, ?_, fun τ hτ => ?_⟩,
    fun c g hg => ⟨GlobalTheory.WeilVacMove.isTheta_add (GlobalTheory.WeilVacMove.isTheta_smul c hf) hg.1, ?_, fun τ hτ z => ?_⟩,
    fun τ hτ z => ⟨GlobalTheory.WeilVacMove.isTheta_dRho hψ hθ τ z hf, ?_, fun τ' hτ' z' => ?_⟩⟩⟩
  · cases q with
    | inl v =>
      refine isLatVac_map (fun u hu => heisO_swap (symplO_of_place ?_ hw) f) hv
      have h := (GlobalTheory.T.weilMatrixComponentAtPlace_mem_completedLattice D S T ΛS ΛT _ u hu (.inl v)).2.1
      exact (sub_eq_zero.1 (latO_empty (fun v' h' => h'.2 (by rw [h'.1])) h)).symm
    | inr τ => exact isFockVacAt_heisO hθ hw hv
  · refine isLatVac_map (fun u hu => (heisO_swap (symplO_of_place (wAt_wAt p w) ?_) f).symm) hp.2.1
    exact (GlobalTheory.T.weilMatrixComponentAtPlace_mem_completedLattice D S T ΛS ΛT _ u hu p).2.2 fun _ h => h
  · exact isFockVacAt_heisO hθ (wAt_wAt_ne hτ w) (hp.2.2 τ hτ)
  · have key : ∀ u, heisO ψ S T u f = f → heisO ψ S T u g = g → heisO ψ S T u (c • f + g) = c • f + g := fun u h1 h2 => by
      rw [← GlobalTheory.SplitScalar.heisL_apply, map_add, map_smul, GlobalTheory.SplitScalar.heisL_apply, GlobalTheory.SplitScalar.heisL_apply, h1, h2]
    exact ⟨fun u hu => key _ (hp.2.1.1 u hu) (hg.2.1.1 u hu),
      fun e he u hu hh => key _ (hp.2.1.2 e he u hu hh) (hg.2.1.2 e he u hu hh)⟩
  · have h1 := hp.2.2 τ hτ z
    have h2 := hg.2.2 τ hτ z
    have hc := GlobalTheory.WeilVacMove.isTheta_smul c hf
    rw [annih] at h1 h2 ⊢
    rw [GlobalTheory.FockIndep.dRho_add hψ hθ _ _ hc hg.1, GlobalTheory.FockIndep.dRho_add hψ hθ _ _ hc hg.1,
      GlobalTheory.FockIndep.dRho_smul hψ hθ _ _ c hf, GlobalTheory.FockIndep.dRho_smul hψ hθ _ _ c hf, smul_add, smul_comm,
      add_add_add_comm, ← smul_add, h1, h2, smul_zero, add_zero]
  · refine isLatVac_map (fun u hu => (dRho_heisO hθ ?_ z f).symm) hp.2.1
    exact (GlobalTheory.T.weilMatrixComponentAtPlace_mem_completedLattice D S T ΛS ΛT _ u hu (.inr τ)).2.2 fun _ _ => Sum.inl_ne_inr
  · have hne : τ' ≠ τ := fun h => hτ' (by rw [h, hτ])
    have hc : ∀ y, Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ' y (Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z f) =
        Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z (Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ' y f) := fun y => by
      rw [GlobalTheory.FockIndep.dRho_comm hψ hθ τ' y τ z hf, GlobalTheory.FockIndep.omDir, if_neg hne, Complex.ofReal_zero, mul_zero,
        zero_smul, zero_add]
    have ht := fun y => GlobalTheory.WeilVacMove.isTheta_dRho hψ hθ τ' y hf
    have h1 := hp.2.2 τ' hτ' z'
    have h0 := GlobalTheory.FockIndep.dRho_smul hψ hθ τ z 0 hf
    rw [zero_smul, zero_smul] at h0
    rw [annih] at h1 ⊢
    rw [hc, hc, ← GlobalTheory.FockIndep.dRho_smul hψ hθ τ z _ (ht _),
      ← GlobalTheory.FockIndep.dRho_add hψ hθ τ z (ht _) (GlobalTheory.WeilVacMove.isTheta_smul _ (ht _)), h1, h0]
end GlobalTheory.PlaceStable
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.fockVacua_localFactors_stable_heisenberg_away : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsStdChar D ψ (-1) → IsInfFam θ → ∀ f : WO S T → ℂ, IsThetaFunO ψ S T f → (∀ (q : Place D) (w : WO S T), wAt q w = 0 → VacAt ψ θ S T sS sT ΛS ΛT q f → VacAt ψ θ S T sS sT ΛS ΛT q (heisO ψ S T w f)) ∧ ∀ (p : Place D), IsLocal ψ θ S T sS sT ΛS ΛT p f → (∀ w : WO S T, IsLocal ψ θ S T sS sT ΛS ΛT p (heisO ψ S T (wAt p w) f)) ∧ (∀ (c : ℂ) g, IsLocal ψ θ S T sS sT ΛS ΛT p g → IsLocal ψ θ S T sS sT ΛS ΛT p (c • f + g)) ∧ ∀ τ : D.what₂.Tau, p = .inr τ → ∀ z, IsLocal ψ θ S T sS sT ΛS ΛT p (Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z f) := by
  first | exact @GlobalTheory.PlaceStable.heis_stable | exact GlobalTheory.PlaceStable.heis_stable | (intros; apply GlobalTheory.PlaceStable.heis_stable <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7}
variable {ψ ψ' : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem isTheta_scale (b : D.host.F) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) :
    IsThetaFunO (ψ.mulShift (algebraMap D.host.F (AF D.host.F) (b * b))) S T
      fun w => f (algebraMap D.host.F (AF D.host.F) b • w) := by
  have key : ∀ x y : WO S T, symplOH S T (algebraMap D.host.F (AF D.host.F) b • x)
      (algebraMap D.host.F (AF D.host.F) b • y) = algebraMap D.host.F (AF D.host.F) (b * b) * symplOH S T x y := by
    intro x y
    rw [GlobalTheory.FinTranslate.symplOH_smul_left, GlobalTheory.FinTranslate.symplOH_smul_right, map_mul, mul_assoc]
  refine ⟨fun γ w => ?_, ?_, hf.cont.comp (continuous_smul' _), fun k L hL h0 w => ?_⟩
  · obtain ⟨γ', h'⟩ := smul_mem_ratL (S := S) (T := T) b (γ := ratW T S γ) ⟨γ, rfl⟩
    have h'' : ratW T S γ' = algebraMap D.host.F (AF D.host.F) b • ratW T S γ := h'
    have := hf.quasi γ' (algebraMap D.host.F (AF D.host.F) b • w)
    rw [h'', key] at this
    rw [smul_add, AddChar.mulShift_apply, mul_neg]
    exact this
  · obtain ⟨U, hU, h1⟩ := hf.level
    refine ⟨U.comap (DistribSMul.toAddMonoidHom (WO S T) (algebraMap D.host.F (AF D.host.F) b)),
      hU.preimage (continuous_smul' _), fun u hu h0 => ?_⟩
    funext w
    have := congrFun (h1 _ hu (smul_fin' _ h0)) (algebraMap D.host.F (AF D.host.F) b • w)
    rw [heisO] at this ⊢
    rw [smul_add, AddChar.mulShift_apply, ← key]
    exact this
  · have := hf.smooth k ((DistribSMul.toAddMonoidHom (WO S T) (algebraMap D.host.F (AF D.host.F) b)).comp L)
      ((continuous_smul' _).comp hL) (fun t => smul_real' _ (h0 t)) (algebraMap D.host.F (AF D.host.F) b • w)
    simp only [smul_add]
    exact this
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7}
variable {ψ ψ' : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem star_char (hn : ∀ x, ‖ψ x‖ = 1) (x : AF D.host.F) : star (ψ x) = ψ⁻¹ x := by
  have h1 : ψ⁻¹ x * ψ x = 1 := by
    rw [AddChar.inv_apply, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have h2 : star (ψ x) * ψ x = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  have h0 : ψ x ≠ 0 := fun h => by simpa [h] using hn x
  exact mul_right_cancel₀ h0 (h2.trans h1.symm)
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7}
variable {ψ ψ' : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem isTheta_star (hn : ∀ x, ‖ψ x‖ = 1) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) :
    IsThetaFunO ψ⁻¹ S T (star f) where
  quasi γ w := by rw [Pi.star_apply, Pi.star_apply, hf.quasi, star_mul', star_char hn]
  level := by
    obtain ⟨U, hU, h1⟩ := hf.level
    refine ⟨U, hU, fun u hu h0 => ?_⟩
    funext w
    rw [Pi.star_apply, ← congrFun (h1 u hu h0) w, heisO, heisO, star_mul', star_char hn, Pi.star_apply]
  cont := hf.cont.star
  smooth k L h1 h2 w := Complex.conjCLE.contDiff.comp (hf.smooth k L h1 h2 w)
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7}
variable {ψ ψ' : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem exists_theta_zero_ne (hψ : IsCharAF D.host.F ψ) (S T : HSp D) : ∃ g, IsThetaFunO ψ S T g ∧ g 0 ≠ 0 := by
  obtain ⟨ψ₀, h₀, a, -, ha⟩ := exists_std hψ
  obtain ⟨f₀, hf₀, hne⟩ := GlobalTheory.Mem.ThetaNonzero.exists_thetaO_ne_zero h₀ S T
  obtain ⟨f, hf, h0⟩ := exists_zero_ne (isExpChar_of_isCharAF h₀.1) hf₀ hne
  have h := isTheta_mul (isTheta_scale ((a + 1) / 2) hf)
    (isTheta_star (fun x => by rw [AddChar.mulShift_apply]; exact h₀.1.2.1 _) (isTheta_scale ((a - 1) / 2) hf))
  have e : ψ₀.mulShift (algebraMap D.host.F (AF D.host.F) ((a + 1) / 2 * ((a + 1) / 2))) *
      (ψ₀.mulShift (algebraMap D.host.F (AF D.host.F) ((a - 1) / 2 * ((a - 1) / 2))))⁻¹ = ψ := by
    ext x
    rw [AddChar.mul_apply, AddChar.inv_apply, AddChar.mulShift_apply, AddChar.mulShift_apply,
      ← AddChar.map_add_eq_mul, ha, mul_neg, ← sub_eq_add_neg, ← sub_mul, ← map_sub]
    congr 3
    ring
  rw [e] at h
  refine ⟨_, h, ?_⟩
  simp only [Pi.mul_apply, Pi.star_apply, smul_zero]
  exact mul_ne_zero h0 (star_ne_zero.2 h0)
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7}
variable {ψ ψ' : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem isTheta_mul_star (hn : ∀ x, ‖ψ x‖ = 1) {f h : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hh : IsThetaFunO ψ S T h) : IsThetaFunO 1 S T (f * star h) := by
  have := isTheta_mul hf (isTheta_star hn hh)
  rwa [mul_inv_cancel] at this
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem heisenbergLemma (hψ : IsCharAF D.host.F ψ) (S T : HSp D) : HeisenbergLemma ψ S T := by
  intro μ μ' 𝓕 𝓕' hc hc' f f' hf hf'
  obtain ⟨h1, h2, h3, h4, h5, K, hK, hcov⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  have := h1
  have := h2
  have := h3
  have := h4
  have := h5
  have : BorelSpace (WO S T) := ⟨rfl⟩
  have hn := (isExpChar_of_isCharAF hψ).2.1
  have hΦ := isTheta_mul_star hn hf hf'
  obtain ⟨hμ, h𝓕, hv⟩ := hc
  obtain ⟨hμ', h𝓕', hv'⟩ := hc'

  have key := GlobalTheory.mean_periodic_indep_of_covolume_one (WO S T) (ratL T S) K hK hcov μ μ' 𝓕 𝓕' hμ h𝓕 hv hμ' h𝓕'
    hv' (f * star f') hΦ.cont (periodic_of_one hΦ)
  have key' := GlobalTheory.mean_periodic_indep_of_covolume_one (WO S T) (ratL T S) K hK hcov μ' μ 𝓕' 𝓕 hμ' h𝓕' hv' hμ h𝓕
    hv (f * star f') hΦ.cont (periodic_of_one hΦ)
  simp only [heisO_apply_zero]
  exact ⟨key.1, key'.1, key.2⟩
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Topology
namespace GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {D : D7}
end GlobalTheory.WeilVacMove
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7}
variable {ψ ψ' : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem chi_add (γ x y : WO S T) : chi ψ S T γ (x + y) = chi ψ S T γ x * chi ψ S T γ y := by
  unfold chi
  rw [← AddChar.map_add_eq_mul, symplOH_add_left]
  exact congrArg ψ (add_add_add_comm _ _ _ _)
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem chiR_laws (hψ : IsCharAF D.host.F ψ) : (∀ a, Continuous (chiR ψ S T a)) ∧
    (∀ a x y, chiR ψ S T a (x + y) = chiR ψ S T a x * chiR ψ S T a y) ∧
    (∀ a b x, chiR ψ S T (a + b) x = chiR ψ S T a x * chiR ψ S T b x) ∧ (∀ x, chiR ψ S T 0 x = 1) ∧
    (∀ a x, ‖chiR ψ S T a x‖ = 1) ∧ ∀ x, (∀ a, chiR ψ S T a x = 1) ↔ x ∈ ratL T S := by
  refine ⟨fun a => continuous_chi hψ.1 _, fun a x y => chi_add _ _ _, fun a b x => ?_, fun x => ?_,
    fun a x => norm_chi hψ.2.1 _ _, fun x => chi_ker hψ x⟩
  · show chi ψ S T ((a + b : ratL T S) : WO S T) x = chi ψ S T a x * chi ψ S T b x
    rw [AddSubgroup.coe_add]
    exact chi_add_left _ _ _
  · show chi ψ S T ((0 : ratL T S) : WO S T) x = 1
    rw [ZeroMemClass.coe_zero]
    exact chi_zero_left x
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Topology
namespace GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {D : D7}
end GlobalTheory.WeilVacMove
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7}
variable {ψ ψ' : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem isTheta_chi (hψ : IsCharAF D.host.F ψ) {γ : WO S T} (h : γ ∈ ratL T S) : IsThetaFunO 1 S T (chi ψ S T γ) where
  quasi γ' w := by rw [chi_add, chi_rat hψ h (γ' := ratW T S γ') ⟨γ', rfl⟩, AddChar.one_apply]
  level := by
    haveI := (GlobalTheory.AdelicMatrixLattice.lattice D T S).1
    let K : AddSubgroup (WO S T) :=
      { carrier := {w | ψ (pairA D.host.F 0 (symplOH S T w γ).2) = 1}
        zero_mem' := by
          show ψ _ = 1
          rw [GlobalTheory.WeilVacMove.symplOH_zero_left]
          exact ψ.map_zero_eq_one
        add_mem' := fun {a b} ha hb => by
          have ha' : ψ _ = 1 := ha
          have hb' : ψ _ = 1 := hb
          show ψ _ = 1
          rw [← one_mul (1 : ℂ)]
          conv_rhs => rw [← ha']; arg 2; rw [ha', ← hb']
          rw [← AddChar.map_add_eq_mul, symplOH_add_left]
          congr 1
          exact Prod.ext (add_zero _).symm rfl
        neg_mem' := fun {a} ha => by
          have ha' : ψ _ = 1 := ha
          show ψ _ = 1
          have e : symplOH S T (-a) γ = -symplOH S T a γ := by
            rw [symplOH_skew, GlobalTheory.FinTranslate.symplOH_neg_right, neg_neg, symplOH_skew]
          have e2 : pairA D.host.F 0 (symplOH S T (-a) γ).2 = -pairA D.host.F 0 (symplOH S T a γ).2 := by
            rw [e]; exact Prod.ext neg_zero.symm rfl
          rw [e2, AddChar.map_neg_eq_inv, ha', inv_one] }
    have hK : IsOpen (K : Set (WO S T)) := by
      refine K.isOpen_of_mem_nhds (g := 0) ?_
      have h1 : Continuous fun w : WO S T => (symplOH S T w γ).2 :=
        continuous_snd.comp (GlobalTheory.FinTranslate.continuous_symplOH S T γ)
      exact h1.continuousAt.preimage_mem_nhds (x := 0) (t := {a | ψ (pairA D.host.F 0 a) = 1})
        (by rw [GlobalTheory.WeilVacMove.symplOH_zero_left]; exact GlobalTheory.FinTranslate.ker_mem_nhds hψ.1 hψ.2.1)
    refine ⟨K, hK, fun u hu h0 => ?_⟩
    funext w
    have h4 : symplOH S T u γ = pairA D.host.F 0 (symplOH S T u γ).2 :=
      Prod.ext (fst_symplOH S T u γ (Or.inl h0)) rfl
    have h5 : ψ (symplOH S T u γ) = 1 := by rw [h4]; exact hu
    rw [heisO_one_apply, chi_add, chi, chi, AddChar.map_add_eq_mul ψ (symplOH S T u γ), h5, mul_one, mul_one]
  cont := continuous_chi hψ.1 γ
  smooth k L hL h0 w := by
    obtain ⟨-, -, lam, hl, hlam⟩ := isExpChar_of_isCharAF hψ
    have e : (fun t => chi ψ S T γ (w + L t)) = fun t => chi ψ S T γ w *
        (Complex.exp (((phase lam S T γ).comp L) t) * Complex.exp (((phase lam S T γ).comp L) t)) := by
      funext t
      rw [chi_add]
      congr 1
      rw [chi, AddChar.map_add_eq_mul, hlam _ (snd_symplOH S T _ γ (Or.inl (h0 t)))]
      rfl
    have hs : ContDiff ℝ ∞ ((phase lam S T γ).comp L) :=
      contDiff_additive _ (hl.comp (continuous_symplOH S T hL continuous_const))
    rw [e]
    exact contDiff_const.mul (hs.cexp.mul hs.cexp)
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem schur (hψ : IsCharAF D.host.F ψ) (S T : HSp D) : Schur ψ S T := by
  intro μ 𝓕 hμ h𝓕 A hAθ hAc hAb
  obtain ⟨C, hC⟩ := hAb
  have hE := isExpChar_of_isCharAF hψ
  have hn := hE.2.1
  have : μ.IsAddHaarMeasure := hμ
  obtain ⟨h1, h2, h3, h4, h5, K, hK, hcov⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  have := h1
  have := h2
  have := h3
  have := h4
  have := h5
  have : BorelSpace (WO S T) := ⟨rfl⟩
  obtain ⟨hχc, hχadd, hχadd', hχ0, hχn, hχker⟩ := chiR_laws (S := S) (T := T) hψ
  have hfin : μ 𝓕 ≠ ⊤ := by
    obtain ⟨N, hN⟩ := (GlobalTheory.meanSquare_addFundamentalDomain_of_cocompact (WO S T) (ratL T S) K hK hcov).2
      (fun _ => (1 : ℂ)) continuous_const (fun _ _ _ => rfl)
    exact (hN μ 𝓕 hμ h𝓕).2.1

  have hmulχ : ∀ γ ∈ ratL T S, ∀ g, IsThetaFunO ψ S T g → A (chi ψ S T γ * g) = chi ψ S T γ * A g := by
    intro γ hγ g hg
    rw [← heisO_rat hγ hg, ← heisO_rat hγ (hAθ g hg)]
    exact hAc _ g hg
  have htp : ∀ (s : Finset (ratL T S)) (c : ratL T S → ℂ) g, IsThetaFunO ψ S T g →
      A ((∑ a ∈ s, c a • chiR ψ S T a) * g) = (∑ a ∈ s, c a • chiR ψ S T a) * A g := by
    intro s c g hg
    rw [Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, map_smul]
    congr 1
    exact hmulχ a a.2 g hg

  have hcomm : ∀ Φ, IsThetaFunO 1 S T Φ → ∀ g, IsThetaFunO ψ S T g → A (Φ * g) = Φ * A g := by
    intro Φ hΦ g hg
    have hAg := hAθ g hg
    obtain ⟨Bg, hBg0, hBg⟩ := exists_bound hn hg
    obtain ⟨Ba, hBa0, hBa⟩ := exists_bound hn hAg
    have hh : IsThetaFunO ψ S T (A (Φ * g) - Φ * A g) :=
      isTheta_sub (hAθ _ (isTheta_one_mul hΦ hg)) (isTheta_one_mul hΦ hAg)
    have hae : ∀ᵐ w ∂μ.restrict 𝓕, (A (Φ * g) - Φ * A g) w = 0 := by
      refine ae_zero_of_small (μ.restrict 𝓕) (M := (C : ℝ≥0∞) * (ENNReal.ofReal (Bg ^ 2) * μ 𝓕))
        (N := ENNReal.ofReal (Ba ^ 2) * μ 𝓕) hh.cont.measurable ?_ ?_ ?_
      · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
      intro ε hε
      obtain ⟨s, c, happ⟩ := GlobalTheory.trigPoly_dense_periodic (WO S T) (ratL T S) K hK hcov (ratL T S) (chiR ψ S T)
        hχc hχadd hχadd' hχ0 hχn hχker Φ hΦ.cont (periodic_of_one hΦ) ε hε
      obtain ⟨P, hPdef⟩ : ∃ P : WO S T → ℂ, P = ∑ a ∈ s, c a • chiR ψ S T a := ⟨_, rfl⟩
      have hPθ : IsThetaFunO 1 S T P := by
        rw [hPdef]
        exact isTheta_sum s _ fun a _ => isTheta_smul _ (isTheta_chi hψ a.2)
      have hPA : A (P * g) = P * A g := by
        rw [hPdef]
        exact htp s c g hg
      have hPapp : ∀ x, ‖(Φ - P) x‖ ≤ ε := by
        intro x
        rw [hPdef]
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using happ x
      have hDθ : IsThetaFunO 1 S T (Φ - P) := isTheta_sub hΦ hPθ
      refine ⟨A ((Φ - P) * g), (Φ - P) * A g, (hAθ _ (isTheta_one_mul hDθ hg)).cont.measurable, ?_, ?_, ?_⟩
      · rw [sub_mul, sub_mul, map_sub, hPA]
        abel
      · calc ∫⁻ w, ‖A ((Φ - P) * g) w‖ₑ ^ 2 ∂μ.restrict 𝓕
            ≤ (C : ℝ≥0∞) * ∫⁻ w, ‖((Φ - P) * g) w‖ₑ ^ 2 ∂μ.restrict 𝓕 := hC _ (isTheta_one_mul hDθ hg)
          _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (Bg ^ 2) * (μ.restrict 𝓕) Set.univ)) := by
              gcongr
              refine lintegral_sq_le _ fun w => ?_
              rw [Pi.mul_apply, norm_mul]
              exact mul_le_mul (hPapp w) (hBg w) (norm_nonneg _) hε.le
          _ = ENNReal.ofReal (ε ^ 2) * ((C : ℝ≥0∞) * (ENNReal.ofReal (Bg ^ 2) * μ 𝓕)) := by
              rw [Measure.restrict_apply_univ]
              ring
      · calc ∫⁻ w, ‖((Φ - P) * A g) w‖ₑ ^ 2 ∂μ.restrict 𝓕
            ≤ ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (Ba ^ 2) * (μ.restrict 𝓕) Set.univ) := by
              refine lintegral_sq_le _ fun w => ?_
              rw [Pi.mul_apply, norm_mul]
              exact mul_le_mul (hPapp w) (hBa w) (norm_nonneg _) hε.le
          _ = ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (Ba ^ 2) * μ 𝓕) := by
              rw [Measure.restrict_apply_univ]
    have hz := GlobalTheory.WeilVacMove.eq_zero_of_ae_fundamentalDomain (ratL T S) μ 𝓕 h𝓕 _ hh.cont
      (norm_periodic' hn hh) hae
    exact sub_eq_zero.1 hz

  obtain ⟨g, hg, hg0⟩ := exists_theta_zero_ne hψ S T
  have hpt : ∀ f, IsThetaFunO ψ S T f → A f 0 = A g 0 / g 0 * f 0 := by
    intro f hf
    have e1 := hcomm (f * star g) (isTheta_mul_star hn hf hg) g hg
    have e2 := hcomm (g * star g) (isTheta_mul_star hn hg hg) f hf
    have e3 : f * star g * g = g * star g * f := by ring
    rw [e3, e2] at e1
    have e0 := congrFun e1 0
    simp only [Pi.mul_apply, Pi.star_apply] at e0
    have hs : star (g 0) ≠ 0 := star_ne_zero.2 hg0
    rw [div_mul_eq_mul_div, eq_div_iff hg0]
    apply mul_right_cancel₀ hs
    linear_combination e0

  refine ⟨A g 0 / g 0, fun f hf => ?_⟩
  funext x
  have h1 := hpt (heisO ψ S T x f) (isTheta_heis hE hf x)
  rw [hAc x f hf, heisO_apply_zero, heisO_apply_zero] at h1
  rw [Pi.smul_apply, smul_eq_mul]
  exact h1
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem eq_mul_of_chi (hψ : IsCharAF D.host.F ψ) {m : (WO S T → ℂ) →ₗ[ℂ] ℂ} (hm : IsThetaCont 1 S T m) {κ : ℂ}
    (hκ : ∀ γ ∈ ratL T S, m (chi ψ S T γ) = κ) {Φ : WO S T → ℂ} (hΦ : IsThetaFunO 1 S T Φ) : m Φ = κ * Φ 0 := by
  obtain ⟨h1, h2, h3, h4, h5, K, hK, hcov⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  have := h1
  have := h2
  have := h3
  have := h4
  have := h5
  have : BorelSpace (WO S T) := ⟨rfl⟩
  obtain ⟨⟨μ, 𝓕, hμ, h𝓕, -⟩, -⟩ :=
    GlobalTheory.meanSquare_addFundamentalDomain_of_cocompact (WO S T) (ratL T S) K hK hcov
  obtain ⟨hχc, hχadd, hχadd', hχ0, hχn, hχker⟩ := chiR_laws (S := S) (T := T) hψ
  have hE1 : IsExpChar (1 : AddChar (AF D.host.F) ℂ) := isExpChar_one

  let cf : (WO S T → ℂ) → ratL T S → ℂ := fun Ψ a => ∫ y in 𝓕, Ψ y * starRingEnd ℂ (chiR ψ S T a y) ∂μ
  let tr : Finset (ratL T S) → (ratL T S → ℂ) → (WO S T → ℂ) → WO S T → ℂ :=
    fun s c Ψ => ∑ a ∈ s, (c a * cf Ψ a) • chiR ψ S T a
  have tr_apply : ∀ s c Ψ x, tr s c Ψ x = ∑ a ∈ s, c a * (cf Ψ a * chiR ψ S T a x) := by
    intro s c Ψ x
    simp only [tr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have tr_theta : ∀ s c Ψ, IsThetaFunO 1 S T (tr s c Ψ) := fun s c Ψ =>
    isTheta_sum s _ fun a _ => isTheta_smul _ (isTheta_chi hψ a.2)
  have hper : ∀ Ψ, IsThetaFunO 1 S T Ψ → Continuous Ψ ∧ ∀ γ ∈ ratL T S, ∀ x, Ψ (γ + x) = Ψ x :=
    fun Ψ hΨ => ⟨hΨ.cont, periodic_of_one hΨ⟩

  have claws := fun (a : ratL T S) (Ψ : WO S T → ℂ) (hΨ : IsThetaFunO 1 S T Ψ) =>
    GlobalTheory.fourierCoeff_mul_char_conv_and_hasDerivAt (WO S T) (ratL T S) K hK hcov μ 𝓕 hμ h𝓕
      (chiR ψ S T a) (hχc a) (hχadd a) (hχn a) (fun γ hγ => chi_rat hψ a.2 hγ) Ψ (hper Ψ hΨ).1 (hper Ψ hΨ).2

  have tr_dHeis : ∀ s c (L : ℝ →+ WO S T), IsRealDir L → ∀ Ψ, IsThetaFunO 1 S T Ψ →
      dHeis 1 S T L (tr s c Ψ) = tr s c (dHeis 1 S T L Ψ) := by
    intro s c L hL Ψ hΨ
    have hd := hasDerivAt_and_isTheta hE1 hL hΨ
    funext x
    have hline : ∀ w, HasDerivAt (fun t : ℝ => Ψ (w + L t)) (dHeis 1 S T L Ψ w) 0 := by
      intro w
      have hw := hd.1 w
      simp only [heisO_one_apply] at hw
      exact hw
    have hsum : HasDerivAt (fun t : ℝ => tr s c Ψ (x + L t)) (tr s c (dHeis 1 S T L Ψ) x) 0 := by
      have hterm : ∀ a ∈ s, HasDerivAt (fun t : ℝ => c a * (cf Ψ a * chiR ψ S T a (x + L t)))
          (c a * (cf (dHeis 1 S T L Ψ) a * chiR ψ S T a x)) 0 := fun a _ =>
        ((claws a Ψ hΨ).2 L _ (hper _ hd.2).1 (hper _ hd.2).2 hline x).const_mul (c a)
      simp only [tr_apply]
      have hs' := HasDerivAt.sum hterm
      rw [Finset.sum_fn] at hs'
      exact hs'
    have e : (fun t : ℝ => heisO 1 S T (L t) (tr s c Ψ) x) = fun t => tr s c Ψ (x + L t) := by
      funext t
      rw [heisO_one_apply]
    show deriv (fun t : ℝ => heisO 1 S T (L t) (tr s c Ψ) x) 0 = _
    rw [e]
    exact hsum.deriv
  obtain ⟨V, hV, hVΦ⟩ := hΦ.level
  have hfix : ∀ u ∈ V, u.map (infPart D) = 0 → ∀ y, Φ (u + y) = Φ y := by
    intro u hu hu0 y
    have hy := congrFun (hVΦ u hu hu0) y
    rw [heisO_one_apply, add_comm] at hy
    exact hy

  have tr_level : ∀ s c, HasLevel 1 S T V (tr s c Φ) := by
    intro s c u hu hu0
    funext w
    rw [heisO_one_apply, tr_apply, tr_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hconv := (claws a Φ hΦ).1 u
    simp only [hfix u hu hu0] at hconv
    have hconv' : cf Φ a * chiR ψ S T a u = cf Φ a := hconv
    rw [hχadd a w u]
    congr 1
    calc cf Φ a * (chiR ψ S T a w * chiR ψ S T a u) = chiR ψ S T a w * (cf Φ a * chiR ψ S T a u) := by ring
      _ = cf Φ a * chiR ψ S T a w := by rw [hconv']; ring
  obtain ⟨words, C, hw, hC⟩ := hm V hV
  have hbound : ∀ ε : ℝ, 0 < ε → ‖m Φ - κ * Φ 0‖ ≤ (C + ‖κ‖) * ε := by
    intro ε hε
    have hl : ∀ Ψ ∈ (Φ :: words.map fun M => dHeisWord 1 S T M Φ),
        Continuous Ψ ∧ ∀ γ ∈ ratL T S, ∀ x, Ψ (γ + x) = Ψ x := by
      intro Ψ hΨ
      rcases List.mem_cons.1 hΨ with rfl | hΨ
      · exact hper _ hΦ
      · obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hΨ
        exact hper _ (isTheta_dHeisWord hE1 (hw M hM) hΦ)
    obtain ⟨s, c, happ⟩ := GlobalTheory.exists_summation_kernel_periodic (WO S T) (ratL T S) K hK hcov (ratL T S)
      (chiR ψ S T) hχc hχadd hχadd' hχ0 hχn hχker μ 𝓕 hμ h𝓕 _ hl ε hε
    have tr_word : ∀ M : List (ℝ →+ WO S T), (∀ L ∈ M, IsRealDir L) → ∀ Ψ, IsThetaFunO 1 S T Ψ →
        dHeisWord 1 S T M (tr s c Ψ) = tr s c (dHeisWord 1 S T M Ψ) := by
      intro M
      induction M using List.reverseRecOn with
      | nil => intro _ Ψ _; rfl
      | append_singleton M L ih =>
        intro hML Ψ hΨ
        have hL : IsRealDir L := hML L (by simp)
        rw [dHeisWord_concat, dHeisWord_concat, tr_dHeis s c L hL Ψ hΨ,
          ih (fun L' h' => hML L' (by simp [h'])) _ (hasDerivAt_and_isTheta hE1 hL hΨ).2]
    have hRθ : IsThetaFunO 1 S T (Φ - tr s c Φ) := isTheta_sub hΦ (tr_theta s c Φ)
    have hRlev : HasLevel 1 S T V (Φ - tr s c Φ) := by
      intro u hu hu0
      funext w
      have a2 := congrFun (tr_level s c u hu hu0) w
      rw [heisO_one_apply] at a2
      rw [heisO_one_apply, Pi.sub_apply, Pi.sub_apply, a2, add_comm, hfix u hu hu0]
    have eR : Φ - tr s c Φ = Φ + (-1 : ℂ) • tr s c Φ := by
      rw [neg_one_smul, sub_eq_add_neg]
    have hRder : ∀ M ∈ words, ∀ w, ‖dHeisWord 1 S T M (Φ - tr s c Φ) w‖ ≤ ε := by
      intro M hM w
      have e : dHeisWord 1 S T M (Φ - tr s c Φ) = dHeisWord 1 S T M Φ - tr s c (dHeisWord 1 S T M Φ) := by
        rw [eR, dHeisWord_add hE1 (hw M hM) hΦ (isTheta_smul _ (tr_theta s c Φ)), dHeisWord_smul,
          tr_word M (hw M hM) Φ hΦ, neg_one_smul, ← sub_eq_add_neg]
      rw [e, Pi.sub_apply, tr_apply]
      exact happ _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨M, hM, rfl⟩)) w
    have hmR := hC _ hRθ hRlev ε hε.le hRder
    have h0 : ‖Φ 0 - tr s c Φ 0‖ ≤ ε := by
      rw [tr_apply]
      exact happ Φ List.mem_cons_self 0
    have hmT : m (tr s c Φ) = κ * tr s c Φ 0 := by
      rw [tr_apply]
      simp only [tr, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show chiR ψ S T a = chi ψ S T a from rfl, hκ _ a.2, chi_zero]
      ring
    have e2 : m Φ - κ * Φ 0 = m (Φ - tr s c Φ) - κ * (Φ 0 - tr s c Φ 0) := by
      rw [map_sub, hmT]
      ring
    rw [e2]
    calc ‖m (Φ - tr s c Φ) - κ * (Φ 0 - tr s c Φ 0)‖ ≤ ‖m (Φ - tr s c Φ)‖ + ‖κ‖ * ‖Φ 0 - tr s c Φ 0‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ C * ε + ‖κ‖ * ε := by gcongr
      _ = (C + ‖κ‖) * ε := by ring

  have hz : ‖m Φ - κ * Φ 0‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖m Φ - κ * Φ 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hKpos : 0 < |C| + ‖κ‖ + 1 := by positivity
    have hb := hbound (‖m Φ - κ * Φ 0‖ / (2 * (|C| + ‖κ‖ + 1))) (by positivity)
    have hCle : C + ‖κ‖ ≤ |C| + ‖κ‖ + 1 := by linarith [le_abs_self C]
    have hmono : (C + ‖κ‖) * (‖m Φ - κ * Φ 0‖ / (2 * (|C| + ‖κ‖ + 1))) ≤
        (|C| + ‖κ‖ + 1) * (‖m Φ - κ * Φ 0‖ / (2 * (|C| + ‖κ‖ + 1))) := by
      gcongr
    have e : (|C| + ‖κ‖ + 1) * (‖m Φ - κ * Φ 0‖ / (2 * (|C| + ‖κ‖ + 1))) = ‖m Φ - κ * Φ 0‖ / 2 := by
      field_simp
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 hz)
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem word_bound (hψ : IsExpChar ψ) (Ls : List (ℝ →+ WO S T)) (hL : ∀ L ∈ Ls, IsRealDir L) :
    ∀ g, IsThetaFunO ψ S T g → ∃ (Ms : List (List (ℝ →+ WO S T))) (C : ℝ), 0 ≤ C ∧ (∀ M ∈ Ms, ∀ L ∈ M, IsRealDir L) ∧
      ∀ Φ, IsThetaFunO 1 S T Φ → ∀ B : ℝ, 0 ≤ B → (∀ M ∈ Ms, ∀ w, ‖dHeisWord 1 S T M Φ w‖ ≤ B) →
        ∀ w, ‖dHeisWord ψ S T Ls (Φ * g) w‖ ≤ C * B := by
  induction Ls using List.reverseRecOn with
  | nil =>
    intro g hg
    obtain ⟨Bg, hBg0, hBg⟩ := exists_bound hψ.2.1 hg
    refine ⟨[[]], Bg, hBg0, by simp, ?_⟩
    intro Φ _ B hB hΦB w
    have h1 : ‖Φ w‖ ≤ B := hΦB [] (by simp) w
    show ‖Φ w * g w‖ ≤ Bg * B
    rw [norm_mul]
    calc ‖Φ w‖ * ‖g w‖ ≤ B * Bg := mul_le_mul h1 (hBg w) (norm_nonneg _) hB
      _ = Bg * B := mul_comm _ _
  | append_singleton Ls L ih =>
    intro g hg
    have hL' : IsRealDir L := hL L (by simp)
    have hLs : ∀ L ∈ Ls, IsRealDir L := fun L' h' => hL L' (by simp [h'])
    obtain ⟨Ms1, C1, hC1, hM1, h1⟩ := ih hLs g hg
    have hg' := (hasDerivAt_and_isTheta hψ hL' hg).2
    obtain ⟨Ms2, C2, hC2, hM2, h2⟩ := ih hLs _ hg'
    refine ⟨Ms1.map (· ++ [L]) ++ Ms2, C1 + C2, add_nonneg hC1 hC2, ?_, ?_⟩
    · intro M hM L'' hL''
      rcases List.mem_append.1 hM with hM | hM
      · obtain ⟨M', hM', rfl⟩ := List.mem_map.1 hM
        rcases List.mem_append.1 hL'' with h | h
        · exact hM1 M' hM' L'' h
        · rw [List.mem_singleton.1 h]
          exact hL'
      · exact hM2 M hM L'' hL''
    · intro Φ hΦ B hB hΦB w
      have hΦ' := (hasDerivAt_and_isTheta isExpChar_one hL' hΦ).2
      have e : dHeisWord ψ S T (Ls ++ [L]) (Φ * g) =
          dHeisWord ψ S T Ls (dHeis 1 S T L Φ * g) + dHeisWord ψ S T Ls (Φ * dHeis ψ S T L g) := by
        rw [dHeisWord_concat, dHeis_one_mul hψ hL' hΦ hg,
          dHeisWord_add hψ hLs (isTheta_one_mul hΦ' hg) (isTheta_one_mul hΦ hg')]
      have b1 := h1 (dHeis 1 S T L Φ) hΦ' B hB (fun M hM w => by
        rw [← dHeisWord_concat]
        exact hΦB _ (List.mem_append_left _ (List.mem_map.2 ⟨M, hM, rfl⟩)) w) w
      have b2 := h2 Φ hΦ B hB (fun M hM w => hΦB M (List.mem_append_right _ hM) w) w
      rw [e, Pi.add_apply]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ C1 * B + C2 * B := add_le_add b1 b2
        _ = (C1 + C2) * B := by ring
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem words_bound (hψ : IsExpChar ψ) {g : WO S T → ℂ} (hg : IsThetaFunO ψ S T g) (W : List (List (ℝ →+ WO S T)))
    (hW : ∀ Ls ∈ W, ∀ L ∈ Ls, IsRealDir L) :
    ∃ (Ms : List (List (ℝ →+ WO S T))) (C : ℝ), 0 ≤ C ∧ (∀ M ∈ Ms, ∀ L ∈ M, IsRealDir L) ∧
      ∀ Φ, IsThetaFunO 1 S T Φ → ∀ B : ℝ, 0 ≤ B → (∀ M ∈ Ms, ∀ w, ‖dHeisWord 1 S T M Φ w‖ ≤ B) →
        ∀ Ls ∈ W, ∀ w, ‖dHeisWord ψ S T Ls (Φ * g) w‖ ≤ C * B := by
  induction W with
  | nil => exact ⟨[], 0, le_rfl, by simp, fun _ _ _ _ _ _ hLs _ => by simp at hLs⟩
  | cons Ls W ih =>
    obtain ⟨Ms1, C1, hC1, hM1, h1⟩ := word_bound hψ Ls (hW Ls (by simp)) g hg
    obtain ⟨Ms2, C2, hC2, hM2, h2⟩ := ih (fun Ls' h' => hW Ls' (by simp [h']))
    refine ⟨Ms1 ++ Ms2, C1 + C2, add_nonneg hC1 hC2, ?_, ?_⟩
    · intro M hM
      rcases List.mem_append.1 hM with h | h
      exacts [hM1 M h, hM2 M h]
    · intro Φ hΦ B hB hΦB Ls' hLs' w
      rcases List.mem_cons.1 hLs' with rfl | h
      · calc _ ≤ C1 * B := h1 Φ hΦ B hB (fun M hM => hΦB M (List.mem_append_left _ hM)) w
          _ ≤ (C1 + C2) * B := by nlinarith
      · calc _ ≤ C2 * B := h2 Φ hΦ B hB (fun M hM => hΦB M (List.mem_append_right _ hM)) Ls' h w
          _ ≤ (C1 + C2) * B := by nlinarith
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem isThetaCont_mul (hψ : IsExpChar ψ) {ℓ : (WO S T → ℂ) →ₗ[ℂ] ℂ} (hℓ : IsThetaCont ψ S T ℓ) {g : WO S T → ℂ}
    (hg : IsThetaFunO ψ S T g) : IsThetaCont 1 S T (ℓ ∘ₗ LinearMap.mulRight ℂ g) := by
  intro U hU
  obtain ⟨V, hV, hVg⟩ := hg.level
  have hUV : IsOpen ((U ⊓ V : AddSubgroup (WO S T)) : Set (WO S T)) := by
    rw [AddSubgroup.coe_inf]
    exact hU.inter hV
  obtain ⟨words, C, hw, hC⟩ := hℓ (U ⊓ V) hUV
  obtain ⟨Ms, C', hC', hMs, hb⟩ := words_bound hψ hg words hw
  refine ⟨Ms, C * C', hMs, ?_⟩
  intro Φ hΦ hΦU B hB hΦB
  have hlev : HasLevel ψ S T (U ⊓ V) (Φ * g) := by
    intro u hu hu0
    rw [heisO_one_mul, hΦU u (AddSubgroup.mem_inf.1 hu).1 hu0, hVg u (AddSubgroup.mem_inf.1 hu).2 hu0]
  have := hC (Φ * g) (isTheta_one_mul hΦ hg) hlev (C' * B) (mul_nonneg hC' hB) (hb Φ hΦ B hB hΦB)
  simpa [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc] using this
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem thetaUnique (hψ : IsCharAF D.host.F ψ) (S T : HSp D) : ThetaUnique ψ S T := by
  intro ℓ hinv hℓ
  have hE := isExpChar_of_isCharAF hψ
  obtain ⟨g, hg, hg0⟩ := exists_theta_zero_ne hψ S T

  have hmul : ∀ h, IsThetaFunO ψ S T h → ∀ Φ, IsThetaFunO 1 S T Φ → ℓ (Φ * h) = ℓ h * Φ 0 := by
    intro h hh Φ hΦ
    have key := eq_mul_of_chi (m := ℓ ∘ₗ LinearMap.mulRight ℂ h) (κ := ℓ h) hψ (isThetaCont_mul hE hℓ hh) ?_ hΦ
    · simpa using key
    intro γ hγ
    obtain ⟨γ', rfl⟩ := hγ
    change ℓ (chi ψ S T _ * h) = ℓ h
    rw [← heisO_rat ⟨γ', rfl⟩ hh]
    exact hinv γ' h hh
  refine ⟨ℓ g / g 0, fun f hf => ?_⟩

  have e1 := hmul g hg (f * star g) (isTheta_mul_star hE.2.1 hf hg)
  have e2 := hmul f hf (g * star g) (isTheta_mul_star hE.2.1 hg hg)
  have e3 : f * star g * g = g * star g * f := by ring
  rw [e3, e2] at e1
  simp only [Pi.mul_apply, Pi.star_apply] at e1
  have hs : star (g 0) ≠ 0 := star_ne_zero.2 hg0
  have e4 : ℓ f * g 0 = ℓ g * f 0 := by
    apply mul_right_cancel₀ hs
    linear_combination e1
  rw [div_mul_eq_mul_div, eq_div_iff hg0]
  exact e4
end GlobalTheory.ThetaAllChar
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem thetaFacts (D : D7) : ThetaFacts D := by
  intro ψ hψ S T
  refine ⟨schur hψ S T, thetaUnique hψ S T, ⟨covolOneExists S T, heisenbergLemma hψ S T⟩, ?_⟩
  obtain ⟨g, hg, h0⟩ := exists_theta_zero_ne hψ S T
  exact ⟨g, hg, fun h => h0 (by simp [h])⟩
end GlobalTheory.ThetaAllChar
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ThetaPairingLaws
private theorem countable_ratL' {D : D7} (S T : HSp D) : Countable ↥(ratL T S) := by
  haveI : Countable D.host.E := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := D.host.E)
  haveI : Countable (Matrix (Fin T.rank) (Fin S.rank) D.host.E) :=
    inferInstanceAs (Countable (Fin T.rank → Fin S.rank → D.host.E))
  have h : (ratL T S : Set (WO S T)).Countable := by
    rw [ratL, AddMonoidHom.coe_range]
    exact Set.countable_range _
  exact h.to_subtype
end GlobalTheory.ThetaPairingLaws
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ThetaPairingLaws
theorem ipO_laws : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsStdChar D ψ (-1) → IsCovolOne (ratL T S) μ 𝓕 → ∀ f g : WO S T → ℂ, IsThetaFunO ψ S T f → IsThetaFunO ψ S T g → IntegrableOn (fun w => f w * (starRingEnd ℂ) (g w)) 𝓕 μ ∧ ipO μ 𝓕 g f = (starRingEnd ℂ) (ipO μ 𝓕 f g) ∧ (∀ c : ℂ, ipO μ 𝓕 (c • f) g = c * ipO μ 𝓕 f g ∧ ipO μ 𝓕 f (c • g) = (starRingEnd ℂ) c * ipO μ 𝓕 f g) ∧ (∀ f', IsThetaFunO ψ S T f' → ipO μ 𝓕 (f + f') g = ipO μ 𝓕 f g + ipO μ 𝓕 f' g ∧ ipO μ 𝓕 g (f + f') = ipO μ 𝓕 g f + ipO μ 𝓕 g f') ∧ ipO μ 𝓕 f f = (nrm2 μ 𝓕 f : ℂ) ∧ (nrm2 μ 𝓕 f = 0 → f = 0) ∧ (∀ w, ipO μ 𝓕 (heisO ψ S T w f) (heisO ψ S T w g) = ipO μ 𝓕 f g ∧ ipO μ 𝓕 (heisO ψ S T w f) g = ipO μ 𝓕 f (heisO ψ S T (-w) g)) ∧ ∀ μ' 𝓕', IsCovolOne (ratL T S) μ' 𝓕' → ipO μ' 𝓕' f g = ipO μ 𝓕 f g := by
  intro D ψ S T μ 𝓕 hψ hμ f g hf hg
  have hμ₀ := hμ
  unfold IsCovolOne at hμ₀
  obtain ⟨hHaar, hFD, -⟩ := hμ₀
  haveI := hHaar
  obtain ⟨-, hL2⟩ := GlobalTheory.ThetaSquare.theta_square_integrable D S T
  obtain ⟨hSq, hHeis, -⟩ := hL2 ψ hψ
  obtain ⟨-, hInvol, hPres, hUnit, -⟩ := hHeis
  obtain ⟨-, -, ⟨-, hHL⟩, -⟩ := (GlobalTheory.ThetaAllChar.thetaFacts D).std hψ S T

  have hInt : ∀ a b : WO S T → ℂ, IsThetaFunO ψ S T a → IsThetaFunO ψ S T b →
      IntegrableOn (fun w => a w * (starRingEnd ℂ) (b w)) 𝓕 μ :=
    fun a b ha hb => (hHL μ μ 𝓕 𝓕 hμ hμ a b ha hb).2.1
  refine ⟨hInt f g hf hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    unfold ipO
    rw [← integral_conj]
    congr 1
    funext w
    rw [map_mul, Complex.conj_conj, mul_comm]
  · intro c
    constructor
    · unfold ipO
      rw [← integral_const_mul]
      congr 1
      funext w
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · unfold ipO
      rw [← integral_const_mul]
      congr 1
      funext w
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      ring
  · intro f' hf'
    constructor
    · unfold ipO
      rw [← integral_add (hInt f g hf hg) (hInt f' g hf' hg)]
      congr 1
      funext w
      simp only [Pi.add_apply]
      ring
    · unfold ipO
      rw [← integral_add (hInt g f hg hf) (hInt g f' hg hf')]
      congr 1
      funext w
      simp only [Pi.add_apply, map_add]
      ring
  · exact ipO_self μ 𝓕 f
  ·

    intro h0
    haveI := countable_ratL' S T
    haveI : BorelSpace (WO S T) := ⟨rfl⟩
    haveI : MeasurableConstVAdd ↥(ratL T S) (WO S T) := ⟨fun γ => measurable_const_add (γ : WO S T)⟩
    haveI : VAddInvariantMeasure ↥(ratL T S) (WO S T) μ :=
      ⟨fun γ s _ => measure_preimage_add μ (γ : WO S T) s⟩
    unfold nrm2 at h0
    have hI : IntegrableOn (fun w => ‖f w‖ ^ 2) 𝓕 μ := by
      refine (hInt f f hf hf).norm.congr (Filter.Eventually.of_forall fun w => ?_)
      simp only [norm_mul, Complex.norm_conj, sq]
    have hae : (fun w => ‖f w‖ ^ 2) =ᵐ[μ.restrict 𝓕] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg ‖f w‖) hI).1 h0
    have hae' : ∀ᵐ w ∂μ.restrict 𝓕, f w = 0 :=
      hae.mono fun w hw => by simpa using hw
    have htopen : IsOpen {x : WO S T | f x ≠ 0} := isOpen_ne_fun hf.cont continuous_const
    have hts : μ ({x : WO S T | f x ≠ 0} ∩ 𝓕) = 0 := by
      rw [← Measure.restrict_apply₀' hFD.nullMeasurableSet]
      exact ae_iff.1 hae'
    have hzero : μ {x : WO S T | f x ≠ 0} = 0 := by
      refine hFD.measure_zero_of_invariant _ (fun γ => ?_) hts
      ext y
      rw [Set.mem_vadd_set_iff_neg_vadd_mem]
      change f ((↑(-γ) : WO S T) + y) ≠ 0 ↔ f y ≠ 0
      rw [← norm_ne_zero_iff, (hSq f hf).1 (↑(-γ)) (-γ).2 y, norm_ne_zero_iff]
    have hempty := (htopen.measure_eq_zero_iff μ).1 hzero
    funext x
    by_contra hx
    have hmem : x ∈ {x : WO S T | f x ≠ 0} := hx
    rw [hempty] at hmem
    exact hmem
  · intro w
    refine ⟨hUnit μ 𝓕 hHaar hFD w f g hf hg, ?_⟩
    have hg' : IsThetaFunO ψ S T (heisO ψ S T (-w) g) := hPres (-w) g hg
    have e := hInvol (-w) g
    rw [neg_neg] at e
    calc ipO μ 𝓕 (heisO ψ S T w f) g
        = ipO μ 𝓕 (heisO ψ S T w f) (heisO ψ S T w (heisO ψ S T (-w) g)) := by rw [e]
      _ = ipO μ 𝓕 f (heisO ψ S T (-w) g) := hUnit μ 𝓕 hHaar hFD w f _ hf hg'
  ·
    intro μ' 𝓕' h'
    have a := (hHL μ' μ 𝓕' 𝓕 h' hμ f g hf hg).2.2
    have b := (hHL μ μ 𝓕 𝓕 hμ hμ f g hf hg).2.2
    simp only [GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero.heisO_apply_zero] at a b
    unfold ipO
    rw [a, b]
end GlobalTheory.ThetaPairingLaws
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.theta_inner_product_hermitian : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsStdChar D ψ (-1) → IsCovolOne (ratL T S) μ 𝓕 → ∀ f g : WO S T → ℂ, IsThetaFunO ψ S T f → IsThetaFunO ψ S T g → IntegrableOn (fun w => f w * (starRingEnd ℂ) (g w)) 𝓕 μ ∧ ipO μ 𝓕 g f = (starRingEnd ℂ) (ipO μ 𝓕 f g) ∧ (∀ c : ℂ, ipO μ 𝓕 (c • f) g = c * ipO μ 𝓕 f g ∧ ipO μ 𝓕 f (c • g) = (starRingEnd ℂ) c * ipO μ 𝓕 f g) ∧ (∀ f', IsThetaFunO ψ S T f' → ipO μ 𝓕 (f + f') g = ipO μ 𝓕 f g + ipO μ 𝓕 f' g ∧ ipO μ 𝓕 g (f + f') = ipO μ 𝓕 g f + ipO μ 𝓕 g f') ∧ ipO μ 𝓕 f f = (nrm2 μ 𝓕 f : ℂ) ∧ (nrm2 μ 𝓕 f = 0 → f = 0) ∧ (∀ w, ipO μ 𝓕 (heisO ψ S T w f) (heisO ψ S T w g) = ipO μ 𝓕 f g ∧ ipO μ 𝓕 (heisO ψ S T w f) g = ipO μ 𝓕 f (heisO ψ S T (-w) g)) ∧ ∀ μ' 𝓕', IsCovolOne (ratL T S) μ' 𝓕' → ipO μ' 𝓕' f g = ipO μ 𝓕 f g := by
  first | exact @GlobalTheory.ThetaPairingLaws.ipO_laws | exact GlobalTheory.ThetaPairingLaws.ipO_laws | (intros; apply GlobalTheory.ThetaPairingLaws.ipO_laws <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceTensorHeis
open GlobalTheory.SplitScalar GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem isPure_heisO : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (f₀ : WO S T → ℂ) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsBase ψ θ S T sS sT ΛS ΛT f₀ → IsCovolOne (ratL T S) μ 𝓕 → ∀ (x : Place D → WO S T → ℂ) (f : WO S T → ℂ), IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x f → ∀ w : WO S T, IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ (fun p => heisO ψ S T (wAt p w) (x p)) (heisO ψ S T w f) := by
  intro D ψ θ S T sS sT ΛS ΛT f₀ μ 𝓕 hB hμ x f hx w
  classical
  have hψ := base_std hB
  have hθ := base_inf hB
  have hf₀ := base_theta hB
  have hB' := hB
  unfold IsBase at hB'
  have hS : IsSelfDualC S ΛS := hB'.2.2.1
  have hT : IsSelfDualC T ΛT := hB'.2.2.2.1
  have laws := GlobalTheory.HeisThetaLaws.heis_theta_laws D ψ hψ S T
  unfold IsPure IsRestricted at hx ⊢
  obtain ⟨⟨hloc, hfin⟩, hf, hprod⟩ := hx
  have hxθ : ∀ p, IsThetaFunO ψ S T (x p) := fun p => by
    have hl := hloc p
    unfold IsLocal at hl
    exact hl.1
  have hneg : ∀ (p : Place D) (a : WO S T), wAt p (-a) = -wAt p a := fun p a => by
    rw [wAt_eq_smul, wAt_eq_smul, smul_neg]
  have hadd : ∀ (p : Place D) (a b : WO S T), wAt p (a + b) = wAt p a + wAt p b := fun p a b => by
    rw [wAt_eq_smul, wAt_eq_smul, wAt_eq_smul, smul_add]

  obtain ⟨P₀, hP₀⟩ := GlobalTheory.T.exists_eq_sum_weilComponents_add_two_smul_lattice D S T ΛS ΛT hS hT w
  obtain ⟨u, hu, hwu⟩ := hP₀ P₀ (Finset.Subset.refl _)
  have hvac : ∀ p, p ∉ P₀ → (∀ τ, p ≠ .inr τ) → heisO ψ S T (wAt p w) f₀ = f₀ := by
    intro p hp hτ
    rcases p with v | τ
    · have hv : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun u => u = v) f₀ := base_vacAt hB (.inl v)
      rw [wAt_off hwu hp, wAt_two]
      refine hv.1 _ (latO_mono ?_ (GlobalTheory.T.weilMatrixComponentAtPlace_mem_completedLattice D S T ΛS ΛT _ u hu (.inl v)).1)
      rintro v' ⟨-, hv'⟩
      exact Sum.inl_injective hv'
    · exact absurd rfl (hτ τ)
  have hfinV : {p : Place D | heisO ψ S T (wAt p w) f₀ ≠ f₀}.Finite := by
    refine ((P₀.finite_toSet).union (Set.finite_range (Sum.inr : D.what₂.Tau → Place D))).subset ?_
    intro p hp
    by_contra hc
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_range, not_or, not_exists] at hc
    exact hp (hvac p hc.1 fun τ h => hc.2 τ h.symm)
  refine ⟨⟨fun p => ((GlobalTheory.T.fockVacua_localFactors_stable_heisenberg_away D ψ θ S T sS sT ΛS ΛT hψ hθ (x p) (hxθ p)).2 p (hloc p)).1 w, ?_⟩,
    laws.1 w f hf, fun w' => ?_⟩
  · refine (hfin.union hfinV).subset ?_
    intro p hp
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    apply hp
    show heisO ψ S T (wAt p w) (x p) = f₀
    rw [hc.1, hc.2]

  have hfac : ∀ p, ipO μ 𝓕 (heisO ψ S T (wAt p w) (x p)) (heisO ψ S T (wAt p w') f₀) =
      (starRingEnd ℂ) (ψ (symplOH S T (wAt p (-w)) (wAt p w'))) *
        ipO μ 𝓕 (x p) (heisO ψ S T (wAt p (-w + w')) f₀) := by
    intro p
    have I := GlobalTheory.T.theta_inner_product_hermitian D ψ S T μ 𝓕 hψ hμ (x p) (heisO ψ S T (wAt p (-w + w')) f₀) (hxθ p) (laws.1 _ f₀ hf₀)
    have J := GlobalTheory.T.theta_inner_product_hermitian D ψ S T μ 𝓕 hψ hμ (x p) (heisO ψ S T (wAt p w') f₀) (hxθ p) (laws.1 _ f₀ hf₀)
    rw [(J.2.2.2.2.2.2.1 (wAt p w)).2, laws.2.1, ← hneg, ← hadd, (I.2.2.1 _).2]
  obtain ⟨P, hP1, hP2⟩ := cocycle_prod hψ hS hT (-w) w'
  have hcfin : (Function.mulSupport fun p => (starRingEnd ℂ) (ψ (symplOH S T (wAt p (-w)) (wAt p w')))) ⊆ ↑P := by
    intro p hp
    by_contra hc
    simp only [Function.mem_mulSupport] at hp
    exact hp (by rw [hP1 p (fun h => hc (Finset.mem_coe.mpr h)), map_one])
  have hgfin := (hprod (-w + w')).1
  beta_reduce
  simp only [hfac]
  refine ⟨((P.finite_toSet.subset hcfin).union hgfin).subset (Function.mulSupport_mul _ _), ?_⟩
  have K0 := GlobalTheory.T.theta_inner_product_hermitian D ψ S T μ 𝓕 hψ hμ f (heisO ψ S T w' f₀) hf (laws.1 _ _ hf₀)
  have K1 := GlobalTheory.T.theta_inner_product_hermitian D ψ S T μ 𝓕 hψ hμ f (heisO ψ S T (-w + w') f₀) hf (laws.1 _ _ hf₀)
  rw [(K0.2.2.2.2.2.2.1 w).2, laws.2.1, (K1.2.2.1 _).2, (hprod (-w + w')).2, hP2, map_prod,
    finprod_mul_distrib (P.finite_toSet.subset hcfin) hgfin, finprod_eq_prod_of_mulSupport_subset _ hcfin]
end GlobalTheory.PlaceTensorHeis
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (f₀ : WO S T → ℂ) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsBase ψ θ S T sS sT ΛS ΛT f₀ → IsCovolOne (ratL T S) μ 𝓕 → ∀ (x : Place D → WO S T → ℂ) (f : WO S T → ℂ), IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ x f → ∀ w : WO S T, IsPure ψ θ S T sS sT ΛS ΛT μ 𝓕 f₀ (fun p => heisO ψ S T (wAt p w) (x p)) (heisO ψ S T w f) := by
  first | exact @GlobalTheory.PlaceTensorHeis.isPure_heisO | exact GlobalTheory.PlaceTensorHeis.isPure_heisO | (intros; apply GlobalTheory.PlaceTensorHeis.isPure_heisO <;> assumption)
