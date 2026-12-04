-- Prove2me | Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T14:22:06.537748+00:00
-- url     : https://prove2.me/theorems/b065fcda-362c-574c-8341-eb92071d95fc
-- title:
--   Theta CI
-- statement:
--   Definitions and structural lemmas for Theta CI, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCI.lean

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_32.hex_91.Thm_Formalism_L2_Fam_ThC_ae_ext
import Theorems.hex_15.hex_12.Thm_Formalism_L2_Fam_ThC_fst_pairE
import Theorems.hex_c7.hex_7a.Thm_Formalism_L2_Fam_ThC_snd_pairE
import Theorems.hex_bf.hex_d1.Thm_Formalism_L2_Theta_tauE_sqrtMinusD
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
namespace Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem emb_ext (f : F →+* ℂ) : ∃ φ : E →+* ℂ, φ.comp (algebraMap F E) = f := by
  let _ : Algebra F ℂ := f.toAlgebra
  let φ : E →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨φ.toRingHom, RingHom.ext fun x => φ.commutes x⟩
theorem tmul_dec (c : Ainf F) (a b : F) (δ : E) :
    c ⊗ₜ[F] (algebraMap F E a + algebraMap F E b * δ) = (a • c) ⊗ₜ[F] (1 : E) + (b • c) ⊗ₜ[F] δ := by
  rw [TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, mul_one]
end Gen
variable {D : D7}
theorem star_delta (D : D7) : star D.host.sqrtMinusD = -D.host.sqrtMinusD := by
  apply D.host.φ₀.injective
  have h : D.host.φ₀ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := D.host.φ₀_mem
  rw [emb_star, map_neg, h, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
theorem sqrt_d_pos (D : D7) : 0 < Real.sqrt D.host.d :=
  Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero D.host.hyp.2.1.ne_zero))
theorem delta_ne (D : D7) : D.host.sqrtMinusD ≠ 0 := by
  intro h0
  have h : D.host.φ₀ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := D.host.φ₀_mem
  rw [h0, map_zero] at h
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (sqrt_d_pos D).ne') h.symm
theorem decompE (x : D.host.E) : ∃ a b : D.host.F,
    x = algebraMap D.host.F D.host.E a + algebraMap D.host.F D.host.E b * D.host.sqrtMinusD := by
  have hd := delta_ne D
  obtain ⟨a, ha⟩ := (D.sp.cm.fixed ((x + star x) / 2)).1 (by
    rw [star_div₀, star_add, star_star, add_comm]; simp)
  obtain ⟨b, hb⟩ := (D.sp.cm.fixed ((x - star x) / (2 * D.host.sqrtMinusD))).1 (by
    rw [star_div₀, star_sub, star_star, star_mul', star_delta]
    have : star (2 : D.host.E) = 2 := by simp
    rw [this]
    field_simp
    ring)
  refine ⟨a, b, ?_⟩
  rw [ha, hb]
  field_simp
  ring
theorem tauE_inj {τ τ' : D.what₂.Tau} (h : tauE D τ = tauE D τ') : τ = τ' :=
  D.eTau.injective (Subtype.ext ((factEmb D.R D.host).1.1 h))
theorem tauE_surj (φ : D.host.E →+* ℂ) (h : φ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ)) :
    ∃ τ, tauE D τ = φ := by
  obtain ⟨g, rfl⟩ := (factEmb D.R D.host).1.2 φ
  exact ⟨D.eTau.symm ⟨g, ((factEmb D.R D.host).2 g).1 h⟩, by unfold tauE; rw [Equiv.apply_symm_apply]⟩
theorem tauE_or (φ : D.host.E →+* ℂ) : ∃ τ, tauE D τ = φ ∨ tauE D τ = ComplexEmbedding.conjugate φ := by
  have h0 : D.host.φ₀ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := D.host.φ₀_mem
  have hs : D.host.sqrtMinusD * D.host.sqrtMinusD = -(D.host.d : D.host.E) := by
    apply D.host.φ₀.injective
    rw [map_mul, h0, map_neg, map_natCast, mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have h1 : φ D.host.sqrtMinusD * φ D.host.sqrtMinusD =
      (Complex.I * (Real.sqrt D.host.d : ℂ)) * (Complex.I * (Real.sqrt D.host.d : ℂ)) := by
    rw [← map_mul, hs, ← h0, ← map_mul, hs, map_neg, map_neg, map_natCast, map_natCast]
  rcases mul_self_eq_mul_self_iff.1 h1 with h | h
  · obtain ⟨τ, e⟩ := tauE_surj φ h
    exact ⟨τ, Or.inl e⟩
  · obtain ⟨τ, e⟩ := tauE_surj (ComplexEmbedding.conjugate φ) (by
      rw [ComplexEmbedding.conjugate_coe_eq, h, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring)
    exact ⟨τ, Or.inr e⟩
theorem plF_bij (D : D7) : Function.Bijective fun τ : D.what₂.Tau => plF (F := D.host.F) (tauE D τ) := by
  have := D.sp.cm.totReal
  constructor
  · intro τ τ' h
    have e : (tauE D τ).comp (algebraMap D.host.F D.host.E) = (tauE D τ').comp (algebraMap D.host.F D.host.E) := by
      have h1 := congrArg InfinitePlace.embedding h
      simp only [plF] at h1
      rwa [InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _),
        InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)] at h1
    apply tauE_inj
    ext1 x
    obtain ⟨a, b, rfl⟩ := decompE x
    have ea := DFunLike.congr_fun e a
    have eb := DFunLike.congr_fun e b
    simp only [RingHom.comp_apply] at ea eb
    rw [map_add, map_add, map_mul, map_mul, ea, eb, tauE_sqrtMinusD, tauE_sqrtMinusD]
  · intro w
    obtain ⟨φ, hφ⟩ := emb_ext (E := D.host.E) w.embedding
    obtain ⟨τ, h | h⟩ := tauE_or φ
    · exact ⟨τ, by show plF _ = w; unfold plF; rw [h, hφ, InfinitePlace.mk_embedding]⟩
    · refine ⟨τ, ?_⟩
      show plF _ = w
      unfold plF
      have : (ComplexEmbedding.conjugate φ).comp (algebraMap D.host.F D.host.E) =
          ComplexEmbedding.conjugate w.embedding := by rw [← hφ]; rfl
      rw [h, this, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
theorem theta_tensor_apply (τ : D.what₂.Tau) (a : Ainf D.host.F) (x : D.host.E) :
    th0 D τ (a ⊗ₜ[D.host.F] x) = compF (F := D.host.F) (tauE D τ) a * tauE D τ x := rfl
theorem compF_real (τ : D.what₂.Tau) (a : Ainf D.host.F) :
    compF (F := D.host.F) (tauE D τ) a = ((InfinitePlace.Completion.extensionEmbeddingOfIsReal
      (haveI := D.sp.cm.totReal; IsTotallyReal.isReal (plF (F := D.host.F) (tauE D τ))) (a _) : ℝ) : ℂ) :=
  (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply _ _).symm
theorem decompInf (y : Ainf D.host.F ⊗[D.host.F] D.host.E) :
    ∃ a b : Ainf D.host.F, y = a ⊗ₜ[D.host.F] 1 + b ⊗ₜ[D.host.F] D.host.sqrtMinusD := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul c x =>
    obtain ⟨a, b, rfl⟩ := decompE x
    exact ⟨a • c, b • c, tmul_dec c a b _⟩
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by rw [TensorProduct.add_tmul, TensorProduct.add_tmul, add_add_add_comm]⟩
theorem inf_inj {y : Ainf D.host.F ⊗[D.host.F] D.host.E} (h : ∀ τ, th0 D τ y = 0) : y = 0 := by
  obtain ⟨a, b, rfl⟩ := decompInf y
  have key : ∀ w, a w = 0 ∧ b w = 0 := by
    intro w
    obtain ⟨τ, rfl⟩ := (plF_bij D).2 w
    have e := h τ
    rw [map_add, theta_tensor_apply, theta_tensor_apply, map_one, mul_one, tauE_sqrtMinusD, compF_real, compF_real] at e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add, Complex.zero_re,
      Complex.zero_im, sub_self] at e1 e2
    exact ⟨(map_eq_zero _).1 e1, (map_eq_zero _).1 ((mul_eq_zero.1 e2).resolve_right (sqrt_d_pos D).ne')⟩
  have ha : a = 0 := funext fun w => (key w).1
  have hb : b = 0 := funext fun w => (key w).2
  rw [ha, hb]
  simp
theorem real_surj (r : D.what₂.Tau → ℝ) : ∃ a : Ainf D.host.F, ∀ τ, compF (F := D.host.F) (tauE D τ) a = r τ := by
  have := D.sp.cm.totReal
  let e := Equiv.ofBijective _ (plF_bij D)
  choose s hs using fun w : InfinitePlace D.host.F =>
    InfinitePlace.Completion.surjective_extensionEmbeddingOfIsReal (IsTotallyReal.isReal w) (r (e.symm w))
  refine ⟨s, fun τ => ?_⟩
  refine (compF_real τ s).trans ?_
  rw [hs]
  exact congrArg (fun t => ((r t : ℝ) : ℂ)) (e.symm_apply_apply τ)
theorem inf_surj (z : D.what₂.Tau → ℂ) : ∃ y : Ainf D.host.F ⊗[D.host.F] D.host.E, ∀ τ, th0 D τ y = z τ := by
  obtain ⟨a, ha⟩ := real_surj fun τ => (z τ).re
  obtain ⟨b, hb⟩ := real_surj fun τ => (z τ).im / Real.sqrt D.host.d
  refine ⟨a ⊗ₜ[D.host.F] 1 + b ⊗ₜ[D.host.F] D.host.sqrtMinusD, fun τ => ?_⟩
  rw [map_add, theta_tensor_apply, theta_tensor_apply, map_one, mul_one, tauE_sqrtMinusD, ha, hb]
  have h2 : ((Real.sqrt D.host.d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sqrt_d_pos D).ne'
  conv_rhs => rw [← Complex.re_add_im (z τ)]
  push_cast
  field_simp
variable (D) in

def cmpAt (τ : D.what₂.Tau) : AE D →+* ℂ := (th0 D τ).comp (infPart D)
theorem ae_ext' {x y : AE D} (h1 : ∀ τ, cmpAt D τ x = cmpAt D τ y) (h2 : finPart D x = finPart D y) : x = y := by
  refine ae_ext (sub_eq_zero.1 (inf_inj fun τ => ?_)) h2
  rw [RingHom.map_sub, sub_eq_zero]
  exact h1 τ
def mkAE (z : D.what₂.Tau → ℂ) (b : Af D.host.F ⊗[D.host.F] D.host.E) : AE D := pairE (inf_surj z).choose b
theorem cmpAt_mkAE (z : D.what₂.Tau → ℂ) (b : Af D.host.F ⊗[D.host.F] D.host.E) (τ : D.what₂.Tau) :
    cmpAt D τ (mkAE z b) = z τ := by
  have e : infPart D (mkAE z b) = (inf_surj z).choose := fst_pairE _ _
  show th0 D τ (infPart D (mkAE z b)) = _
  rw [e]
  exact (inf_surj z).choose_spec τ
theorem finPart_mkAE (z : D.what₂.Tau → ℂ) (b : Af D.host.F ⊗[D.host.F] D.host.E) : finPart D (mkAE z b) = b :=
  snd_pairE _ _
def mkU (z : D.what₂.Tau → ℂ) (hz : ∀ τ, z τ ≠ 0) : (AE D)ˣ :=
  Units.mkOfMulEqOne (mkAE z 1) (mkAE (fun τ => (z τ)⁻¹) 1) (ae_ext' (fun τ => by
    rw [RingHom.map_mul, cmpAt_mkAE, cmpAt_mkAE, RingHom.map_one, mul_inv_cancel₀ (hz τ)]) (by
    rw [RingHom.map_mul, finPart_mkAE, finPart_mkAE, RingHom.map_one, mul_one]))
end Formalism.L2.Fam.ThC
end


