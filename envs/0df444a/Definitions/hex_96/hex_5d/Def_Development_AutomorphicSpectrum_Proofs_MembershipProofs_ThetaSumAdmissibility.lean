-- Prove2me | Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
-- name    : Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:34:10.771707+00:00
-- url     : https://prove2.me/theorems/965d869c-97c4-4c72-b4f1-e7ec54837325
-- title:
--   Theta Sum Admissibility
-- statement:
--   Definitions and structural lemmas for Theta Sum Admissibility, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaSumAdmissibility.lean

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Theorems.hex_cb.hex_14.Thm_GroundTheory_Automorphic_GJMatrix_embPi_zero
import Theorems.hex_c4.hex_9c.Thm_GroundTheory_Automorphic_GJMatrix_summable_norm_iff_and_tsum_eq_cosetPi
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_12.hex_c4.Thm_GroundTheory_Global_exists_eq_of_forall_mem_adicCompletionIntegers
import Theorems.hex_19.hex_46.Thm_GroundTheory_Global_exists_mul_mem_integralFiniteAdeles_of_isCompact
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct SchwartzMap nonZeroDivisors Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.ThetaAdm
theorem tempered_sum {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : X → E) (w : X → ℂ) (k : ℕ)
    (h : Summable fun x => ‖w x‖ * ((1 + ‖p x‖) ^ k)⁻¹) :
    (∀ f : 𝓢(E, ℂ), Summable fun x => ‖f (p x) * w x‖) ∧
      ∃ T : 𝓢(E, ℂ) →L[ℂ] ℂ, ∀ f : 𝓢(E, ℂ), T f = ∑' x, f (p x) * w x := by
  have hb : ∀ (f : 𝓢(E, ℂ)) (x : X), ‖f (p x) * w x‖ ≤
      (2 ^ k * (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ E ℂ) f) * (‖w x‖ * ((1 + ‖p x‖) ^ k)⁻¹) := by
    intro f x
    have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) (k := k) (n := 0) le_rfl le_rfl f (p x)
    rw [norm_iteratedFDeriv_zero] at h1
    have hp : 0 < (1 + ‖p x‖) ^ k := by positivity
    have h2 : ‖f (p x)‖ ≤ (2 ^ k * (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ E ℂ) f) *
        ((1 + ‖p x‖) ^ k)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
      exact h1
    rw [norm_mul]
    calc _ ≤ (2 ^ k * (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ E ℂ) f) * ((1 + ‖p x‖) ^ k)⁻¹ * ‖w x‖ := by
          gcongr
      _ = _ := by ring
  have hs : ∀ f : 𝓢(E, ℂ), Summable fun x => ‖f (p x) * w x‖ := fun f =>
    (h.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) (hb f)
  refine ⟨hs, SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ) (fun f => ∑' x, f (p x) * w x) ?_ ?_ ?_, fun f => rfl⟩
  · intro f g
    rw [← (hs f).of_norm.tsum_add (hs g).of_norm]
    simp [add_mul]
  · intro a f
    simp [← tsum_mul_left, mul_assoc]
  · refine ⟨Finset.Iic (k, 0), 2 ^ k * ∑' x, ‖w x‖ * ((1 + ‖p x‖) ^ k)⁻¹,
      mul_nonneg (by positivity) (tsum_nonneg fun x => by positivity), fun f => ?_⟩
    refine (tsum_of_norm_bounded (h.mul_left _).hasSum (hb f)).trans_eq ?_
    rw [tsum_mul_left]
    ring
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix in

theorem summable_weight {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ} (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) :
    ∃ k : ℕ, Summable fun x : κ → F => ‖g (fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (x i))‖ *
      ((1 + ‖(fun i => mixedEmbedding F (x i) : κ → mixedEmbedding.mixedSpace F)‖) ^ k)⁻¹ := by
  obtain ⟨hlc, hc⟩ := hg
  obtain ⟨C, hC⟩ := hlc.continuous.bounded_above_of_compact_support hc
  have hS : IsCompact (⋃ i : κ, (fun y : κ → FiniteAdeleRing (𝓞 F) F => y i) '' tsupport g) :=
    isCompact_iUnion fun i => hc.isCompact.image (continuous_apply i)
  obtain ⟨d, hd0, hd⟩ := exists_mul_mem_integralFiniteAdeles_of_isCompact hS
  have hdK : algebraMap (𝓞 F) F d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hd0
  let J : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F d)⁻¹)
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero hdK))
  let I : κ → (FractionalIdeal (𝓞 F)⁰ F)ˣ := fun _ => J
  set k := Module.finrank ℤ (idealLatticePi I) + 1
  refine ⟨k, ?_⟩
  have h1 : Summable fun α : idealLatticePi I => ((1 + ‖α‖) ^ k)⁻¹ := by
    have hs := ZLattice.summable_norm_pow_inv (L := idealLatticePi I) k (by omega)
    refine Summable.of_norm_bounded_eventually hs ?_
    filter_upwards [(Set.finite_singleton (0 : idealLatticePi I)).compl_mem_cofinite] with ℓ hℓ
    have hpos : 0 < ‖ℓ‖ := norm_pos_iff.mpr hℓ
    rw [Real.norm_of_nonneg (by positivity), inv_pow]
    gcongr
    linarith
  have h2 := (summable_norm_iff_and_tsum_eq_cosetPi I 0 (fun v => ((((1 + ‖v‖) ^ k)⁻¹ : ℝ) : ℂ))).1.mpr (by
    refine h1.congr fun α => ?_
    rw [embPi_zero, add_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rfl)
  refine (h2.mul_left C).of_nonneg_of_le (fun x => by positivity) fun x => ?_
  by_cases hx : g (fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (x i)) = 0
  · rw [hx, norm_zero, zero_mul]
    exact mul_nonneg ((norm_nonneg _).trans (hC 0)) (norm_nonneg _)
  · have hmem : x ∈ cosetPi F I 0 := by
      intro i
      have h3 := hd _ (Set.mem_iUnion.mpr ⟨i, _, subset_tsupport g hx, rfl⟩)
      rw [← map_mul] at h3
      obtain ⟨z, hz⟩ := exists_eq_of_forall_mem_adicCompletionIntegers F _ h3
      refine (FractionalIdeal.mem_spanSingleton _).mpr ⟨z, ?_⟩
      rw [Algebra.smul_def, show algebraMap (𝓞 F) F z = _ from hz]
      simp only [Pi.zero_apply, sub_zero]
      field_simp
    rw [Set.indicator_of_mem hmem, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
omit [Fintype κ] in

theorem pureA_rat (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) (g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (x : κ → F) :
    pureA F f g (fun i => algebraMap F (AdeleRing (𝓞 F) F) (x i)) =
      f (fun i => mixedEmbedding F (x i)) * g (fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (x i)) := by
  simp only [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  rfl
theorem summable_schA {Φ : (κ → AdeleRing (𝓞 F) F) → ℂ} (hΦ : Φ ∈ schA F κ) :
    Summable fun x : κ → F => ‖Φ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (x i))‖ := by
  induction hΦ using Submodule.span_induction with
  | mem Φ h =>
    obtain ⟨f, g, hg, rfl⟩ := h
    obtain ⟨k, hk⟩ := summable_weight F hg
    simpa only [pureA_rat] using (tempered_sum _ _ k hk).1 f
  | zero => simp
  | add Φ Ψ _ _ h1 h2 => exact (h1.add h2).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => norm_add_le _ _
  | smul a Φ _ h => simpa [norm_mul] using h.mul_left ‖a‖
def thetaLin : schA F κ →ₗ[ℂ] ℂ where
  toFun Φ := thetaSum F Φ.1
  map_add' Φ Ψ := (summable_schA F Φ.2).of_norm.tsum_add (summable_schA F Ψ.2).of_norm
  map_smul' a Φ := by simp [thetaSum, tsum_mul_left]
end GlobalTheory.CompanionTheory.ThetaAdm


