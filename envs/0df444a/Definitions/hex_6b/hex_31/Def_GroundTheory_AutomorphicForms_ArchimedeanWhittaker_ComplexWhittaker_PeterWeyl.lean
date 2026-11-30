-- Prove2me | Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
-- name    : GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:48:52.594852+00:00
-- url     : https://prove2.me/theorems/6b31540d-fef4-56b7-ae94-aa158b9f20dd
-- title:
--   Peter Weyl
-- statement:
--   Definitions and structural lemmas for Peter Weyl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Theorems.hex_cf.hex_e5.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lE
import Theorems.hex_5e.hex_59.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lEi
import Theorems.hex_82.hex_e3.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lF
import Theorems.hex_9e.hex_18.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lFi
import Theorems.hex_f1.hex_e0.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lH
import Theorems.hex_d3.hex_36.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lHi
import Theorems.hex_4b.hex_57.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lK0
import Theorems.hex_41.hex_81.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lK1
import Theorems.hex_2c.hex_02.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lZ
import Theorems.hex_84.hex_2f.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lZi
import Theorems.hex_57.hex_46.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_tC
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lE
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lEi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lF
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lFi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lH
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lHi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lK0
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lK1
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lZ
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lZi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_tC
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_smoothMap
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
namespace GroundTheory.Automorphic.ArchWhittakerC
namespace PW
open Matrix MeasureTheory Complex Finset Polynomial
noncomputable def ent (a b : Fin 2) (k : U2) : ℂ := (k : Matrix (Fin 2) (Fin 2) ℂ) a b
noncomputable def detU (k : U2) : ℂ := (k : Matrix (Fin 2) (Fin 2) ℂ).det
theorem continuous_ent (a b : Fin 2) : Continuous (ent a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
theorem continuous_detU : Continuous detU :=
  Continuous.matrix_det continuous_subtype_val
theorem detU_ne_zero (k : U2) : detU k ≠ 0 := det_ne_zero_of_U2 k
theorem continuous_detU_zpow (q : ℤ) : Continuous fun k => detU k ^ q :=
  continuous_detU.zpow₀ q fun k => Or.inl (detU_ne_zero k)
noncomputable def mono (α β γ δ : ℕ) (k : U2) : ℂ :=
  ent 0 0 k ^ α * ent 0 1 k ^ β * ent 1 0 k ^ γ * ent 1 1 k ^ δ
theorem continuous_mono (α β γ δ : ℕ) : Continuous (mono α β γ δ) :=
  ((((continuous_ent 0 0).pow α).mul ((continuous_ent 0 1).pow β)).mul
    ((continuous_ent 1 0).pow γ)).mul ((continuous_ent 1 1).pow δ)
variable (g : U2 → ℂ)
noncomputable def abelian₂ (q : ℤ) (f : U2 → ℂ) : ℂ := ∫ k, f k * detU k ^ q * g k ∂μK
variable {g}
noncomputable def coef (N m d : ℕ) (k : U2) : ℂ :=
  ∑ ij ∈ antidiagonal d, ((m.choose ij.1 * (N - m).choose ij.2 : ℕ) : ℂ) *
    mono (N - m - ij.2) ij.2 (m - ij.1) ij.1 k
noncomputable def rowU (p q : ℂ) (h : normSq p + normSq q = 1) : U2 :=
  ⟨!![p, q; -(starRingEnd ℂ) q, (starRingEnd ℂ) p], by
    rw [Matrix.mem_unitaryGroup_iff]
    have h' : p * (starRingEnd ℂ) p + q * (starRingEnd ℂ) q = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast h
    have h'' : (starRingEnd ℂ) q * q + (starRingEnd ℂ) p * p = 1 := by
      rw [← h']; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] <;>
      first | linear_combination h' | ring⟩
noncomputable def colU (p q : ℂ) (h : normSq p + normSq q = 1) : U2 :=
  ⟨!![p, -(starRingEnd ℂ) q; q, (starRingEnd ℂ) p], by
    rw [Matrix.mem_unitaryGroup_iff]
    have h' : p * (starRingEnd ℂ) p + q * (starRingEnd ℂ) q = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast h
    have h'' : (starRingEnd ℂ) q * q + (starRingEnd ℂ) p * p = 1 := by
      rw [← h']; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] <;>
      first | linear_combination h' | ring⟩
theorem normSq_unit (s : ℂ) :
    normSq ((Real.sqrt (1 + normSq s))⁻¹ : ℂ) + normSq (s * (Real.sqrt (1 + normSq s))⁻¹ : ℂ) = 1 := by
  have hpos : 0 < 1 + normSq s := by have := normSq_nonneg s; linarith
  have hsq : Real.sqrt (1 + normSq s) ^ 2 = 1 + normSq s := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (1 + normSq s) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [map_mul, ← Complex.ofReal_inv, Complex.normSq_ofReal]
  field_simp
  nlinarith [hsq]
theorem star_eq_adjugate (k : U2) :
    star (k : Matrix (Fin 2) (Fin 2) ℂ) = (detU k)⁻¹ • (k : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
  have h1 : star (k : Matrix (Fin 2) (Fin 2) ℂ) = (k : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ :=
    (Matrix.inv_eq_left_inv (Matrix.UnitaryGroup.star_mul_self k)).symm
  rw [h1, Matrix.inv_def, Ring.inverse_eq_inv']
  rfl
theorem conj_ent (k : U2) :
    (starRingEnd ℂ) (ent 0 0 k) = (detU k)⁻¹ * ent 1 1 k ∧
    (starRingEnd ℂ) (ent 0 1 k) = (detU k)⁻¹ * -ent 1 0 k ∧
    (starRingEnd ℂ) (ent 1 0 k) = (detU k)⁻¹ * -ent 0 1 k ∧
    (starRingEnd ℂ) (ent 1 1 k) = (detU k)⁻¹ * ent 0 0 k := by
  have h := star_eq_adjugate k
  have e : ∀ a b : Fin 2, (starRingEnd ℂ) (ent a b k) =
      ((detU k)⁻¹ • (k : Matrix (Fin 2) (Fin 2) ℂ).adjugate) b a := by
    intro a b
    rw [← h]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e] <;> simp [Matrix.adjugate_fin_two, ent]
theorem conj_detU (k : U2) : (starRingEnd ℂ) (detU k) = (detU k)⁻¹ := by
  have h : (star (k : Matrix (Fin 2) (Fin 2) ℂ)).det = (detU k)⁻¹ := by
    rw [star_eq_adjugate, Matrix.det_smul, Matrix.det_adjugate, Fintype.card_fin]
    have hd := detU_ne_zero k
    simp only [detU] at hd ⊢
    norm_num
    field_simp
  rw [← h, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]; rfl
noncomputable def monoDet (α β γ δ : ℕ) (q : ℤ) : C(U2, ℂ) :=
  ⟨fun k => mono α β γ δ k * detU k ^ q, (continuous_mono _ _ _ _).mul (continuous_detU_zpow q)⟩
@[simp] theorem monoDet_apply (α β γ δ : ℕ) (q : ℤ) (k : U2) :
    monoDet α β γ δ q k = mono α β γ δ k * detU k ^ q := rfl
def monoSet : Set C(U2, ℂ) := {f | ∃ (α β γ δ : ℕ) (q : ℤ), f = monoDet α β γ δ q}
theorem monoDet_mul (α β γ δ α' β' γ' δ' : ℕ) (q q' : ℤ) :
    monoDet α β γ δ q * monoDet α' β' γ' δ' q' =
      monoDet (α + α') (β + β') (γ + γ') (δ + δ') (q + q') := by
  ext k
  simp only [ContinuousMap.mul_apply, monoDet_apply, mono, pow_add,
    zpow_add₀ (detU_ne_zero k)]
  ring
theorem star_monoDet (α β γ δ : ℕ) (q : ℤ) :
    star (monoDet α β γ δ q) = ((-1 : ℂ) ^ (β + γ)) •
      monoDet δ γ β α (-((α + β + γ + δ : ℕ) : ℤ) - q) := by
  ext k
  obtain ⟨h00, h01, h10, h11⟩ := conj_ent k
  have hd := detU_ne_zero k
  have hz : detU k ^ (-((α + β + γ + δ : ℕ) : ℤ) - q) =
      (detU k)⁻¹ ^ (α + β + γ + δ) * (detU k)⁻¹ ^ q := by
    rw [zpow_sub₀ hd, _root_.zpow_neg, zpow_natCast, inv_pow, _root_.inv_zpow, div_eq_mul_inv]
  simp only [ContinuousMap.star_apply, monoDet_apply, ContinuousMap.smul_apply, smul_eq_mul, mono,
    star_mul', star_pow, Complex.star_def, h00, h01, h10, h11, map_zpow₀, conj_detU, hz]
  simp only [mul_pow]
  rw [neg_pow (ent 1 0 k), neg_pow (ent 0 1 k)]
  ring
set_option synthInstance.maxHeartbeats 400000 in

noncomputable def monoAlg : StarSubalgebra ℂ C(U2, ℂ) :=
  { (Submodule.span ℂ monoSet).toSubalgebra
      (Submodule.subset_span ⟨0, 0, 0, 0, 0, by ext k; simp [mono]⟩)
      (fun x y hx hy => by
        have hmul := Submodule.mul_mem_mul hx hy
        rw [Submodule.span_mul_span] at hmul
        refine (Submodule.span_le.2 ?_) hmul
        rintro _ ⟨f, ⟨α, β, γ, δ, q, rfl⟩, f', ⟨α', β', γ', δ', q', rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨_, _, _, _, _, monoDet_mul _ _ _ _ _ _ _ _ _ _⟩) with
    star_mem' := by
      intro x hx
      change x ∈ Submodule.span ℂ monoSet at hx
      change star x ∈ Submodule.span ℂ monoSet
      induction hx using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨α, β, γ, δ, q, rfl⟩ := hf
        rw [star_monoDet]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, _, _, _, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx }
end PW
end GroundTheory.Automorphic.ArchWhittakerC


