-- Prove2me | solution 1 for GlobalTheory.FlipFixSum.flip_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:43:47.382487+00:00
-- url     : https://prove2.me/submissions/a2f97c77-f208-4c2f-8b75-d265bf78267a

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipIdxNeZero
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_4b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeZeroOfIsVacO
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInertTop
import Definitions.hex_49.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumTranslateSumFixedByFlippedLattice
import Theorems.hex_e2.hex_34.Thm_GlobalTheory_FlipFixSum_half_two
import Theorems.hex_22.hex_03.Thm_GlobalTheory_FlipFixSum_natCast_mul_inv
import Theorems.hex_fb.hex_82.Thm_GlobalTheory_FlipFixSum_sum_reindex
import Theorems.hex_4f.hex_46.Thm_GlobalTheory_FlipFixSum_flipElt_eq
import Theorems.hex_e8.hex_f7.Thm_GlobalTheory_FlipFixSum_cA_intPart
import Theorems.hex_6b.hex_b3.Thm_GlobalTheory_FlipFixSum_heisO_translate
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_61.hex_3c.Thm_GlobalTheory_HolHom_map_zero_eq_one
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_29.hex_54.Thm_GlobalTheory_LatVac_char_sympl_eq_one
import Theorems.hex_60.hex_0c.Thm_GlobalTheory_LogDR_Chart_HasImage_sub_mem
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PlaceModelSum_idem_smul_latO
import Theorems.hex_13.hex_30.Thm_GlobalTheory_PlaceModelSum_isOrthSum_of_isIdemSum
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_9d.hex_c1.Thm_GlobalTheory_PlaceModel_symplO_add_left
import Theorems.hex_f0.hex_4d.Thm_GlobalTheory_PlaceModel_symplO_add_right
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_87.hex_5e.Thm_GlobalTheory_PlaceModel_symplO_zero_right
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SplitScalar_symplO_zero_right
import Theorems.hex_7b.hex_f1.Thm_GlobalTheory_UniformLift_map_zero_eq_one
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.FlipFixSum
open GlobalTheory.PlaceModel GlobalTheory.PlaceModelSum GlobalTheory.LevelSeries
set_option maxHeartbeats 2000000
namespace GlobalTheory.FlipFixSum
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle) (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (sW : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ) (f₀ : WO V W → ℂ), VacPair ψ θ V W χV χW om ΛV ΛW sW f₀ → ∀ (T : Finset (Formalism.L2.DIV.Pl D.host.E)) (m : ℕ) (eT : AE D), IsIdemSum eT T → Odd m → Nat.Coprime m (GlobalTheory.Tow.badN D) → (∀ PP ∈ T, ((m : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) → ∀ Y : Finset (WO V W), (∀ y ∈ Y, IsHalf (cA D eT) y ∧ m • y ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True)) → (∀ y ∈ Y, ∀ y' ∈ Y, y - y' ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True) → y = y') → (∀ y : WO V W, IsHalf (cA D eT) y → m • y ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True) → ∃ y' ∈ Y, y - y' ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True)) → (∀ u ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True), heisO ψ V W (flipElt eT m • (2 • u)) (∑ y ∈ Y, heisO ψ V W y f₀) = ∑ y ∈ Y, heisO ψ V W y f₀) ∧ ∀ e : AE D, IsSplitIdem D e → ∀ u ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True), IsHalf e u → heisO ψ V W (flipElt eT m • u) (∑ y ∈ Y, heisO ψ V W y f₀) = ∑ y ∈ Y, heisO ψ V W y f₀ := by
  intro D ψ θ V W χV χW om ΛV ΛW sW f₀ hP T m eT hT hm _ _ Y hY hdist hcompl
  obtain ⟨-, -, -, -, hSV, hSW, -, -, hvac⟩ := hP
  obtain ⟨hψ, hv⟩ := hvac
  have hlat := hv.lat
  have hO := isOrthSum_of_isIdemSum hT
  have hec : eT * cA D eT = 0 := hT.2
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hmk := natCast_mul_inv (D := D) hm0
  have hcc : cA D eT * cA D eT = cA D eT := by rw [← map_mul, hO.idem]
  have hee : eT * eT = eT := hO.idem
  have hbu : ∀ u ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True),
      (eT * (m : AE D) + (1 - eT - cA D eT)) • u ∈
        latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True) := by
    intro u hu
    have e1 : (eT * (m : AE D) + (1 - eT - cA D eT)) • u = m • (eT • u) + (u - eT • u - cA D eT • u) := by
      rw [add_smul, sub_smul, sub_smul, one_smul, mul_comm, ← smul_smul, Nat.cast_smul_eq_nsmul]
    rw [e1]
    exact add_mem (nsmul_mem (idem_smul_latO hee hu) m)
      (sub_mem (sub_mem hu (idem_smul_latO hee hu)) (idem_smul_latO hcc hu))
  have gen : ∀ x ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True),
      heisO ψ V W ((eT * (m : AE D) + (1 - eT - cA D eT)) • x) f₀ = f₀ →
      ψ (symplOH V W x (cA D eT • x)) = 1 →
      heisO ψ V W (flipElt eT m • x) (∑ y ∈ Y, heisO ψ V W y f₀) = ∑ y ∈ Y, heisO ψ V W y f₀ := by
    intro x hx hw hxx
    rw [flipElt_eq]
    change heisL V W ψ _ (∑ y ∈ Y, heisO ψ V W y f₀) = _
    rw [map_sum]
    refine sum_reindex Y _ _ (fun y y' => y + (cA D eT * incA D ((m : D.host.E)⁻¹)) • x - y' ∈
        latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True))
      (fun y hy => ?_) (fun y₁ h₁ y₂ h₂ z _ r₁ r₂ => ?_)
    · have hyc : cA D eT • y = y := (mem_half V W).1 ((isHalf_iff V W).1 (hY y hy).1)
      have hhalf : IsHalf (cA D eT) (y + (cA D eT * incA D ((m : D.host.E)⁻¹)) • x) :=
        (isHalf_iff V W).2 ((mem_half V W).2 (by rw [smul_add, hyc, smul_smul, ← mul_assoc, hcc]))
      have hmq : m • (y + (cA D eT * incA D ((m : D.host.E)⁻¹)) • x) ∈
          latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) (fun _ => True) := by
        rw [nsmul_add]
        refine add_mem (hY y hy).2 ?_
        rw [← Nat.cast_smul_eq_nsmul (AE D), smul_smul,
          show (m : AE D) * (cA D eT * incA D ((m : D.host.E)⁻¹)) = cA D eT by
            linear_combination cA D eT * hmk]
        exact idem_smul_latO hcc hx
      obtain ⟨y', hy'Y, hd⟩ := hcompl _ hhalf hmq
      have hy'c : cA D eT • y' = y' := (mem_half V W).1 ((isHalf_iff V W).1 (hY y' hy'Y).1)
      have hwy : ψ (symplO V W (eT • x) ((m : AE D) • y)) = 1 := by
        rw [Nat.cast_smul_eq_nsmul]
        exact GlobalTheory.LatVac.char_sympl_eq_one hψ hSV hSW (idem_smul_latO hee hx) (hY y hy).2
      refine ⟨y', hy'Y, hd, ?_⟩
      exact heisO_translate hlat hO rfl hcc hec (cA_intPart eT m) hmk hw hyc hwy hxx hy'c hd
    · refine hdist y₁ h₁ y₂ h₂ ?_
      have := sub_mem r₁ r₂
      convert this using 1
      abel
  refine ⟨fun u hu => ?_, fun e he u hu hhu => ?_⟩
  · refine gen (2 • u) (nsmul_mem hu 2) ?_ ?_
    · rw [smul_comm]
      exact hlat.1 _ (hbu u hu)
    · have hS := GlobalTheory.LatVac.char_sympl_eq_one hψ hSV hSW hu (idem_smul_latO hcc hu)
      rw [two_nsmul, smul_add, symplOH, symplO_add_left, symplO_add_right]
      have e2 : algebraMap D.host.F (AF D.host.F) (1 / 2) *
          (symplO V W u (cA D eT • u) + symplO V W u (cA D eT • u) +
            (symplO V W u (cA D eT • u) + symplO V W u (cA D eT • u))) =
          symplO V W u (cA D eT • u) + symplO V W u (cA D eT • u) := by
        linear_combination (2 * symplO V W u (cA D eT • u)) * half_two (D := D)
      rw [e2, AddChar.map_add_eq_mul ψ (symplO V W u (cA D eT • u)) (symplO V W u (cA D eT • u)), hS, one_mul]
  · have hue : e • u = u := (mem_half V W).1 ((isHalf_iff V W).1 hhu)
    refine gen u hu ?_ ?_
    · have hb : e • ((eT * (m : AE D) + (1 - eT - cA D eT)) • u) = (eT * (m : AE D) + (1 - eT - cA D eT)) • u := by
        rw [smul_smul, mul_comm, ← smul_smul, hue]
      exact hlat.2 e he _ (hbu u hu) ((isHalf_iff V W).2 ((mem_half V W).2 hb))
    · have h0 : symplO V W u (cA D eT • u) = 0 := by
        have h' : symplO V W u (cA D eT • u) = symplO V W (e • u) (cA D eT • (e • u)) := by rw [hue]
        rw [h', symplO_smul, smul_smul, smul_smul, mul_right_comm (cA D e) (cA D eT) e, mul_comm (cA D e) e, he.2.1, zero_mul,
          zero_smul, symplO_zero_right]
      rw [symplOH, h0, mul_zero, AddChar.map_zero_eq_one]
end GlobalTheory.FlipFixSum
