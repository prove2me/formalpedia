-- Prove2me | solution 2 for GlobalTheory.SumHecke.om_eq_smul_sum_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:02:16.725542+00:00
-- url     : https://prove2.me/submissions/451e85f5-9f0b-430d-a132-90dd19aafe52

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentComponentOfGroupElement
import Definitions.hex_f9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilOperatorIdempotentSumVacuumNormalisedSum
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_SumHecke_IsoIdem_conj
import Theorems.hex_38.hex_cf.Thm_GlobalTheory_SumHecke_half_fin_iso
import Theorems.hex_a4.hex_2c.Thm_GlobalTheory_SumHecke_sum_reps_invariant_iso
import Theorems.hex_3b.hex_c1.Thm_GlobalTheory_SumHecke_exists_invariant_form_iso
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_14.hex_21.Thm_GlobalTheory_AdelicLatMove_actO_actO_inv
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_0c.hex_db.Thm_GlobalTheory_FinTranslate_isTheta_sum_heisO_fin
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_d0.hex_09.Thm_GlobalTheory_SplitHecke_actO_inv_actO
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_SplitHecke_isHalf_actO
import Theorems.hex_16.hex_d2.Thm_GlobalTheory_SplitHecke_symplO_actO
import Theorems.hex_88.hex_7e.Thm_GlobalTheory_SplitScalar_heisL_apply
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm
import Theorems.hex_31.hex_f6.Thm_GlobalTheory_SplitScalar_heisO_sum
import Theorems.hex_12.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_zero
import Theorems.hex_7b.hex_f3.Thm_GlobalTheory_WeilVacMove_actO_inv_actO
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_WeilVacMove_isHalf_actO
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SumHecke
open GlobalTheory.SplitScalar GlobalTheory.SplitHecke
open scoped ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.SumHecke
theorem _root_.solution {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (hW : IsWeilDatumO ψ S T χS χT om) {e : AE D} (he : IsoIdem e) {Λ : AddSubgroup (WO S T)}
    (hdd : ∀ u ∈ Λ, ∀ u' ∈ Λ, ψ (symplO S T u u') = 1)
    (hd : ∀ y, IsHalf e y → y ∉ Λ → ∃ l ∈ Λ, IsHalf (cA D e) l ∧ ψ (symplO S T l y) ≠ 1)
    (hd' : ∀ y, IsHalf (cA D e) y → y ∉ Λ → ∃ l ∈ Λ, IsHalf e l ∧ ψ (symplO S T l y) ≠ 1)
    {g : GA D S} {h : GA D T} {z : Circle} (hz : FormLaw ψ om e g h z) {R : Finset (WO S T)} (hR : ∀ u ∈ R, actO S T g⁻¹ h⁻¹ u ∈ Λ ∧ IsHalf e u)
    (hRu : ∀ w, actO S T g⁻¹ h⁻¹ w ∈ Λ → IsHalf e w → ∃! v, v ∈ R ∧ w - v ∈ Λ)
    (hle : ∀ w ∈ Λ, IsHalf e w → actO S T g⁻¹ h⁻¹ w ∈ Λ) :
    ∃ r : ℝ, 0 < r ∧ ∀ f, IsThetaFunO ψ S T f → (∀ u ∈ Λ, IsHalf e u → heisO ψ S T u f = f) →
      (∀ u ∈ Λ, IsHalf (cA D e) u → heisO ψ S T u f = f) →
      om (g, h) f = ((r : ℂ) * (z : ℂ)) • ∑ u ∈ R, heisO ψ S T u f := by
  have he' := he.conj
  have hψ := hW.std.1
  obtain ⟨r, hr, hrℓ⟩ := hz
  refine ⟨r, hr, fun f hf hf1 hf2 => ?_⟩
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : AddSubgroup (WO S T), ∀ w, w ∈ Λ' ↔ actO S T g⁻¹ h⁻¹ w ∈ Λ :=
    ⟨Λ.comap (actAdd S T g⁻¹ h⁻¹), fun _ => Iff.rfl⟩
  have hdd' : ∀ u ∈ Λ', ∀ u' ∈ Λ', ψ (symplO S T u u') = 1 := fun u hu u' hu' => by
    rw [← symplO_actO S T g⁻¹ h⁻¹]
    exact hdd _ ((hΛ' _).1 hu) _ ((hΛ' _).1 hu')
  have hG : ∀ w ∈ Λ', IsHalf e w ∨ IsHalf (cA D e) w → heisO ψ S T w (om (g, h) f) = om (g, h) f := by
    intro w hw hwh
    have h1 := hW.om_heis g h (actO S T g⁻¹ h⁻¹ w) f hf
    rw [GlobalTheory.AdelicLatMove.actO_actO_inv] at h1
    rw [← h1]
    rcases hwh with hwh | hwh
    · rw [hf1 _ ((hΛ' _).1 hw) (isHalf_actO _ _ hwh)]
    · rw [hf2 _ ((hΛ' _).1 hw) (isHalf_actO _ _ hwh)]
  have hF1 : ∀ w ∈ Λ', IsHalf e w → heisO ψ S T w (∑ u ∈ R, heisO ψ S T u f) = ∑ u ∈ R, heisO ψ S T u f :=
    fun w hw hwh => sum_reps_invariant_iso (Λ := Λ) (Λ' := Λ') he (fun u hu => ⟨(hΛ' _).2 (hR u hu).1, (hR u hu).2⟩)
      (fun u hu => hRu u ((hΛ' _).1 hu)) (fun d hd _ => hf1 d hd) hw hwh
  have hF2 : ∀ w ∈ Λ', IsHalf (cA D e) w →
      heisO ψ S T w (∑ u ∈ R, heisO ψ S T u f) = ∑ u ∈ R, heisO ψ S T u f := by
    intro w hw hwh
    have hwΛ : w ∈ Λ := by
      by_contra hn
      obtain ⟨l, hl, hlh, hne⟩ := hd' w hwh hn
      exact hne (hdd' _ ((hΛ' _).2 (hle l hl hlh)) _ hw)
    rw [heisO_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [heisO_comm, hdd' w hw u ((hΛ' _).2 (hR u hu).1), one_smul, hf2 w hwΛ hwh]
  rw [← sub_eq_zero]
  by_contra hne
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_invariant_form_iso (Λ := Λ') (ψ := ψ) he' (fun w hwh hw => by
      obtain ⟨l, hl, hlh, hne⟩ := hd' _ (isHalf_actO g⁻¹ h⁻¹ hwh) fun hh => hw ((hΛ' _).2 hh)
      refine ⟨actO S T g h l, (hΛ' _).2 (by rwa [actO_inv_actO]), ?_, ?_⟩
      · rw [GlobalTheory.DualPairCheck.cA_cA]
        exact isHalf_actO _ _ hlh
      · rwa [← symplO_actO S T g⁻¹ h⁻¹, actO_inv_actO]) hne
    (fun w hw hwh => by
      rw [← heisL_apply, map_sub, map_smul, heisL_apply, heisL_apply, hG w hw (Or.inr hwh), hF2 w hw hwh])
    (fun w hw hwh => by
      rw [GlobalTheory.DualPairCheck.cA_cA] at hwh
      rw [← heisL_apply, map_sub, map_smul, heisL_apply, heisL_apply, hG w hw (Or.inl hwh), hF1 w hw hwh])
  apply hℓ0
  have hval := hrℓ ℓ (fun u hu φ hφ => hℓ u hu φ hφ) f hf
  have h0 : actO S T g⁻¹ h⁻¹ 0 ∈ Λ := (hΛ' _).1 (zero_mem _)
  obtain ⟨v₀, ⟨hv₀, hv₀Λ⟩, hv₀u⟩ := hRu 0 h0 (isHalf_zero e)
  have hv₀' : v₀ ∈ Λ := by rwa [zero_sub, neg_mem_iff] at hv₀Λ
  have hsum : ℓ (∑ u ∈ R, heisO ψ S T u f) = ℓ f := by
    rw [map_sum, Finset.sum_eq_single_of_mem v₀ hv₀, hf1 v₀ hv₀' (hR _ hv₀).2]
    intro u hu hne
    have huΛ : u ∉ Λ := fun huΛ => hne (hv₀u u ⟨hu, by rwa [zero_sub, neg_mem_iff]⟩)
    obtain ⟨l, hl, hlh, hlne⟩ := hd u (hR u hu).2 huΛ
    have hth : IsThetaFunO ψ S T (heisO ψ S T u f) := by
      have := GlobalTheory.FinTranslate.isTheta_sum_heisO_fin D ψ S T hψ f hf Unit {()} (fun _ => u) (fun _ => 1)
        fun _ _ => half_fin_iso he (hR u hu).2
      rwa [Finset.sum_singleton, one_smul] at this
    have h2 := hℓ l hlh _ hth
    rw [heisO_comm, hf2 l hl hlh, map_smul, smul_eq_mul] at h2
    have h3 : (ψ (symplO S T l u) - 1) * ℓ (heisO ψ S T u f) = 0 := by rw [sub_mul, h2, one_mul, sub_self]
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hlne)
  rw [map_sub, map_smul, hval, hsum, smul_eq_mul, sub_self]
end GlobalTheory.SumHecke
