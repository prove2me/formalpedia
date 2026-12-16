-- Prove2me | solution 1 for GlobalTheory.VacScalar.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:26:00.831062+00:00
-- url     : https://prove2.me/submissions/69403c00-bb8b-48c9-a442-6767d4cced80

import Mathlib
import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_32.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumCombinationsDifferByScalar
import Theorems.hex_77.hex_a5.Thm_GlobalTheory_VacScalar_psi_ne
import Theorems.hex_99.hex_e1.Thm_GlobalTheory_VacScalar_psi_neg
import Theorems.hex_a0.hex_50.Thm_GlobalTheory_VacScalar_heisO_zero_fun
import Theorems.hex_f6.hex_2c.Thm_GlobalTheory_VacScalar_heisO_inv
import Theorems.hex_33.hex_d7.Thm_GlobalTheory_VacScalar_eig_ne
import Theorems.hex_36.hex_f9.Thm_GlobalTheory_VacScalar_heisO_eig
import Theorems.hex_ff.hex_ec.Thm_GlobalTheory_VacScalar_vac_eigen
import Theorems.hex_64.hex_a1.Thm_GlobalTheory_VacScalar_class_mem
import Theorems.hex_c8.hex_be.Thm_GlobalTheory_VacScalar_class_line
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_26.hex_f9.Thm_Formalism_FourierDecayAlt_P_Qx4_psi_ne
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_b5.hex_08.Thm_Formalism_G0_TopsWeightFunctionBounds_comb
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_18.hex_5f.Thm_GlobalTheory_FinPl_LatMem_latO_mxAt
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FinTranslate_heisO_heisO
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_e6.hex_1a.Thm_GlobalTheory_OrientedHeis_symplO_skew
import Theorems.hex_60.hex_d2.Thm_GlobalTheory_PlaceModel_symplO_skew
import Theorems.hex_04.hex_25.Thm_GlobalTheory_SelfDualAt_latO_ann_at
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_6e.hex_ec.Thm_GlobalTheory_SplitScalar_symplO_skew
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero
import Theorems.hex_a3.hex_3e.Thm_GlobalTheory_WeilVacMove_symplO_skew
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_39.hex_f1.Thm_PI_TwistedEisensteinNonvanishing_W_psi_ne
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.LocMod GlobalTheory.MiS ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Fam
open GlobalTheory GlobalTheory.VacScalar
open GlobalTheory.FinPl
namespace GlobalTheory.VacScalar
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (M N : GlobalTheory.FinPl.Lat S) (M' N' : GlobalTheory.FinPl.Lat T) (Q : Finset (GlobalTheory.FinPl.Pl D)) (o o' : WO S T →₀ ℂ) (g₀ : WO S T → ℂ), IsStdChar D ψ (-1) → IsSelfDualC S M → IsSelfDualC T M' → IsSelfDualC S N → IsSelfDualC T N' → GlobalTheory.FinPl.CombAt (· ∈ Q) o → GlobalTheory.FinPl.CombAt (· ∈ Q) o' → GlobalTheory.FinPl.Vac ψ S T M M' (· ∈ Q) g₀ → GlobalTheory.FinPl.Vac ψ S T N N' (· ∈ Q) (comb ψ S T o g₀) → GlobalTheory.FinPl.Vac ψ S T N N' (· ∈ Q) (comb ψ S T o' g₀) → comb ψ S T o' g₀ ≠ 0 → ∃ c : ℂ, comb ψ S T o g₀ = c • comb ψ S T o' g₀ := by
  intro D ψ S T M N M' N' Q o o' g₀ hψ hM hM' hN hN' ho ho' hg hF hF' hne
  classical
  let P : WO S T → Prop := GlobalTheory.FinPl.MxAt (· ∈ Q)
  have hPsub : ∀ x y, P x → P y → P (x - y) := fun x y hx hy i j => by
    rw [Matrix.sub_apply]; exact Submodule.sub_mem _ (hx i j) (hy i j)
  have hPadd : ∀ x y, P x → P y → P (x + y) := fun x y hx hy i j => by
    rw [Matrix.add_apply]; exact Submodule.add_mem _ (hx i j) (hy i j)
  have hPneg : ∀ x, P x → P (-x) := fun x hx i j => by
    rw [Matrix.neg_apply]; exact Submodule.neg_mem _ (hx i j)
  have hP0 : P 0 := fun i j => by rw [Matrix.zero_apply]; exact Submodule.zero_mem _
  have hann : ∀ (LS : GlobalTheory.FinPl.Lat S) (LT : GlobalTheory.FinPl.Lat T), IsSelfDualC S LS → IsSelfDualC T LT →
      (∀ m ∈ latO S T (LS : Set _) (LT : Set _) (· ∈ Q), ∀ m' ∈ latO S T (LS : Set _) (LT : Set _) (· ∈ Q),
        ψ (symplO S T m m') = 1) ∧
      (∀ x, P x → (∀ m ∈ latO S T (LS : Set _) (LT : Set _) (· ∈ Q), ψ (symplO S T m x) = 1) →
        x ∈ latO S T (LS : Set _) (LT : Set _) (· ∈ Q)) := by
    intro LS LT h1 h2
    have A := GlobalTheory.SelfDualAt.latO_ann_at D ψ hψ S T LS LT h1 h2 (· ∈ Q)
    refine ⟨fun m hm m' hm' => (A m (GlobalTheory.FinPl.LatMem.latO_mxAt hm)).1 hm m' hm',
      fun x hx h => (A x hx).2 fun u' hu' => ?_⟩
    rw [GlobalTheory.SplitScalar.symplO_skew S T u' x, psi_neg, h u' hu', inv_one]
  obtain ⟨qM, hqM⟩ := vac_eigen ψ hψ S T M M' hM hM' Q
  obtain ⟨qN, hqN⟩ := vac_eigen ψ hψ S T N N' hN hN' Q
  have hcomb : ∀ (c : WO S T →₀ ℂ) f, comb ψ S T c f = ∑ u ∈ c.support, c u • heisO ψ S T u f := fun _ _ => rfl
  have hg0 : g₀ ≠ 0 := by
    rintro rfl; apply hne; rw [hcomb]
    exact Finset.sum_eq_zero fun u _ => by rw [heisO_zero_fun, smul_zero]
  set F' := comb ψ S T o' g₀ with hF'def
  have hqM0 : ∀ m ∈ latO S T (M : Set _) (M' : Set _) (· ∈ Q), qM m ≠ 0 := fun m hm =>
    eig_ne ψ S T (hqM m hm g₀ hg) hg0
  have hqN0 : ∀ m ∈ latO S T (N : Set _) (N' : Set _) (· ∈ Q), qN m ≠ 0 := fun m hm =>
    eig_ne ψ S T (hqN m hm F' hF') hne
  let U : Submodule ℂ (WO S T → ℂ) := Submodule.span ℂ {x | ∃ y, P y ∧ x = heisO ψ S T y F'}
  have hU : ∀ m, P m → ∀ x ∈ U, heisO ψ S T m x ∈ U := by
    intro m hm x hx
    have hle : U ≤ U.comap (hL ψ S T m) := Submodule.span_le.2 (by
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change heisO ψ S T m (heisO ψ S T y F') ∈ U
      rw [GlobalTheory.SplitScalar.heisO_heisO]
      exact U.smul_mem _ (Submodule.subset_span ⟨m + y, hPadd _ _ hm hy, rfl⟩))
    exact hle hx
  have hF'U0 : F' ∈ U := Submodule.subset_span ⟨0, hP0, (GlobalTheory.LatVac.heisO_zero ψ F').symm⟩
  have hF'U : ∑ u ∈ o'.support, o' u • heisO ψ S T (id u) g₀ ∈ U := by
    rw [hF'def, hcomb] at hF'U0; exact hF'U0

  have tM1 : ∀ m ∈ latO S T (M : Set _) (M' : Set _) (· ∈ Q), ∀ m' ∈ latO S T (M : Set _) (M' : Set _) (· ∈ Q),
      ψ (symplO S T m m') = 1 := (hann M M' hM hM').1
  have tM2 : ∀ x, P x → (∀ m ∈ latO S T (M : Set _) (M' : Set _) (· ∈ Q), ψ (symplO S T m x) = 1) →
      x ∈ latO S T (M : Set _) (M' : Set _) (· ∈ Q) := (hann M M' hM hM').2
  have tM3 : ∀ m ∈ latO S T (M : Set _) (M' : Set _) (· ∈ Q), P m := fun m hm => GlobalTheory.FinPl.LatMem.latO_mxAt hm
  have tMq : ∀ m ∈ latO S T (M : Set _) (M' : Set _) (· ∈ Q), heisO ψ S T m g₀ = qM m • g₀ :=
    fun m hm => hqM m hm g₀ hg
  have hA := class_mem ψ S T _ P tM1 tM2 tM3 hPsub g₀ qM tMq hqM0 U (fun m hm => hU m (tM3 m hm)) o'.support id o' ho' hF'U
  obtain ⟨i, hi, hne'⟩ : ∃ i ∈ o'.support, (∑ j ∈ o'.support with
      (QuotientAddGroup.mk (id j) : WO S T ⧸ latO S T (M : Set _) (M' : Set _) (· ∈ Q)) = QuotientAddGroup.mk (id i),
      o' j • heisO ψ S T (id j) g₀) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hne
    show ∑ u ∈ o'.support, o' u • heisO ψ S T u g₀ = 0
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun j => (QuotientAddGroup.mk j : WO S T ⧸ latO S T (M : Set _) (M' : Set _) (· ∈ Q)))
      (t := o'.support.image (fun j => (QuotientAddGroup.mk j : WO S T ⧸ latO S T (M : Set _) (M' : Set _) (· ∈ Q))))
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    refine Finset.sum_eq_zero fun C hC => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hC
    exact hcon i hi
  obtain ⟨κ, hκ⟩ := Submodule.mem_span_singleton.1
    (class_line ψ S T _ g₀ qM tMq o'.support id o' i)
  have hκ0 : κ ≠ 0 := by rintro rfl; rw [zero_smul] at hκ; exact hne' hκ.symm
  have hyU : heisO ψ S T i g₀ ∈ U := by
    have := U.smul_mem κ⁻¹ (hA i hi)
    rwa [← hκ, smul_smul, inv_mul_cancel₀ hκ0, one_smul] at this
  have hg0U : g₀ ∈ U := by
    have := U.smul_mem (ψ (symplOH S T (-i) i))⁻¹ (hU (-i) (hPneg _ (ho' i hi)) _ hyU)
    rwa [heisO_inv, smul_smul, inv_mul_cancel₀ (psi_ne _ _), one_smul] at this

  have hFU : comb ψ S T o g₀ ∈ U := by
    rw [hcomb]
    exact U.sum_mem fun u hu => U.smul_mem _ (hU u (ho u hu) g₀ hg0U)
  by_cases hF0 : comb ψ S T o g₀ = 0
  · exact ⟨0, by rw [hF0, zero_smul]⟩
  obtain ⟨n, cf, gf, hgf⟩ := (Submodule.mem_span_set').1 hFU
  have hgf' : ∀ i, ∃ y, P y ∧ (gf i : WO S T → ℂ) = heisO ψ S T y F' := fun i => (gf i).2
  choose y hyP hyeq using hgf'
  have hFsum : ∑ i ∈ Finset.univ, cf i • heisO ψ S T (y i) F' = comb ψ S T o g₀ := by
    rw [← hgf]; exact Finset.sum_congr rfl fun i _ => by rw [hyeq i]
  set F := comb ψ S T o g₀ with hFdef
  have tN1 : ∀ m ∈ latO S T (N : Set _) (N' : Set _) (· ∈ Q), ∀ m' ∈ latO S T (N : Set _) (N' : Set _) (· ∈ Q),
      ψ (symplO S T m m') = 1 := (hann N N' hN hN').1
  have tN2 : ∀ x, P x → (∀ m ∈ latO S T (N : Set _) (N' : Set _) (· ∈ Q), ψ (symplO S T m x) = 1) →
      x ∈ latO S T (N : Set _) (N' : Set _) (· ∈ Q) := (hann N N' hN hN').2
  have tN3 : ∀ m ∈ latO S T (N : Set _) (N' : Set _) (· ∈ Q), P m := fun m hm => GlobalTheory.FinPl.LatMem.latO_mxAt hm
  have tNq : ∀ m ∈ latO S T (N : Set _) (N' : Set _) (· ∈ Q), heisO ψ S T m F' = qN m • F' :=
    fun m hm => hqN m hm F' hF'
  have hB := class_mem ψ S T _ P tN1 tN2 tN3 hPsub F' qN tNq hqN0 (ℂ ∙ F)
    (fun m hm x hx => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [GlobalTheory.LatVac.heisO_smul, hqN m hm F hF, smul_smul]
      exact Submodule.mem_span_singleton.2 ⟨a * qN m, rfl⟩)
    Finset.univ y cf (fun i _ => hyP i) (by rw [hFsum]; exact Submodule.mem_span_singleton_self F)
  obtain ⟨i, -, hne2⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), (∑ j ∈ Finset.univ with
      (QuotientAddGroup.mk (y j) : WO S T ⧸ latO S T (N : Set _) (N' : Set _) (· ∈ Q)) = QuotientAddGroup.mk (y i),
      cf j • heisO ψ S T (y j) F') ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hF0
    rw [← hFsum, ← Finset.sum_fiberwise_of_maps_to
      (g := fun j => (QuotientAddGroup.mk (y j) : WO S T ⧸ latO S T (N : Set _) (N' : Set _) (· ∈ Q)))
      (t := Finset.univ.image (fun j => (QuotientAddGroup.mk (y j) : WO S T ⧸ latO S T (N : Set _) (N' : Set _) (· ∈ Q))))
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    refine Finset.sum_eq_zero fun C hC => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hC
    exact hcon i hi
  obtain ⟨κ', hκ'⟩ := Submodule.mem_span_singleton.1
    (class_line ψ S T _ F' qN tNq Finset.univ y cf i)
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.1 (hB i (Finset.mem_univ _))
  have hκ'0 : κ' ≠ 0 := by rintro rfl; rw [zero_smul] at hκ'; exact hne2 hκ'.symm
  have hμ0 : μ ≠ 0 := by rintro rfl; rw [zero_smul] at hμ; exact hne2 hμ.symm
  have hX : heisO ψ S T (y i) F' = (κ'⁻¹ * μ) • F := by
    rw [mul_smul, hμ, ← hκ', smul_smul, inv_mul_cancel₀ hκ'0, one_smul]
  have hyN : y i ∈ latO S T (N : Set _) (N' : Set _) (· ∈ Q) := by
    refine tN2 _ (hyP i) fun m hm => ?_
    have e1 := heisO_eig ψ S T (y := y i) (hqN m hm F' hF')
    rw [hX, GlobalTheory.LatVac.heisO_smul, hqN m hm F hF, smul_smul, smul_smul] at e1
    have e2 := smul_left_injective ℂ hF0 e1
    have hk : κ'⁻¹ * μ ≠ 0 := mul_ne_zero (inv_ne_zero hκ'0) hμ0
    have e3 : (κ'⁻¹ * μ * qN m) * ψ (symplO S T m (y i)) = (κ'⁻¹ * μ * qN m) * 1 := by
      linear_combination -e2
    exact mul_left_cancel₀ (mul_ne_zero hk (hqN0 m hm)) e3
  refine ⟨μ⁻¹ * κ' * qN (y i), ?_⟩
  rw [mul_smul, ← hqN _ hyN F' hF', hX, smul_smul, show μ⁻¹ * κ' * (κ'⁻¹ * μ) = 1 by field_simp, one_smul]
end GlobalTheory.VacScalar
