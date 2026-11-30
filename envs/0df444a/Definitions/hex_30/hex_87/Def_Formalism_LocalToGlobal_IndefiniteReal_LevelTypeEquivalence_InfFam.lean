-- Prove2me | Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:40:13.444121+00:00
-- url     : https://prove2.me/theorems/3087b2c6-638c-5838-8a6c-985c6239c6c1
-- title:
--   Inf Fam
-- statement:
--   Definitions and structural lemmas for Inf Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/InfFam.lean

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_a8.hex_c5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfEmbUnique
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField NumberField.InfinitePlace.Completion
open scoped TensorProduct
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end General
variable (D : D7)
def fEmb (τ : D.what₂.Tau) : D.host.F →+* ℂ := (tauE D τ).comp (algebraMap D.host.F D.host.E)
theorem star_algebraMapF (x : D.host.F) : star (algebraMap D.host.F D.host.E x) = algebraMap D.host.F D.host.E x :=
  (D.sp.cm.fixed _).mpr ⟨x, rfl⟩
theorem tauE_star (τ : D.what₂.Tau) (a : D.host.E) : tauE D τ (star a) = starRingEnd ℂ (tauE D τ a) :=
  D.sp.cm.cmUnram.2.1 _ a
theorem fEmb_isReal (τ : D.what₂.Tau) : ComplexEmbedding.IsReal (fEmb D τ) := by
  rw [ComplexEmbedding.isReal_iff]
  refine RingHom.ext fun x => ?_
  rw [ComplexEmbedding.conjugate_coe_eq]
  simp only [fEmb, RingHom.comp_apply]
  rw [← tauE_star, star_algebraMapF]
def plW (τ : D.what₂.Tau) : InfinitePlace D.host.F := InfinitePlace.mk (fEmb D τ)
theorem plW_embedding (τ : D.what₂.Tau) : (plW D τ).embedding = fEmb D τ :=
  InfinitePlace.embedding_mk_eq_of_isReal (fEmb_isReal D τ)
theorem isReal_place (w : InfinitePlace D.host.F) : w.IsReal :=
  @IsTotallyReal.isReal _ _ D.sp.cm.totReal w
theorem plW_eq_tauPl (τ : D.what₂.Tau) : plW D τ = Formalism.L2.Host.tauPl D τ := rfl
theorem plW_symm (w : InfinitePlace D.host.F) : plW D ((Formalism.L2.Host.tauPl D).symm w) = w := by
  rw [plW_eq_tauPl]; exact (Formalism.L2.Host.tauPl D).apply_symm_apply w
theorem symm_plW (τ : D.what₂.Tau) : (Formalism.L2.Host.tauPl D).symm (plW D τ) = τ := by
  rw [plW_eq_tauPl]; exact (Formalism.L2.Host.tauPl D).symm_apply_apply τ
def gW (w : InfinitePlace D.host.F) : Ainf D.host.F →+* ℂ :=
  (extensionEmbedding w).comp (Pi.evalRingHom (fun v : InfinitePlace D.host.F => v.Completion) w)
theorem gW_apply (w : InfinitePlace D.host.F) (a : Ainf D.host.F) : gW D w a = extensionEmbedding w (a w) := rfl
theorem gW_real (w : InfinitePlace D.host.F) (a : Ainf D.host.F) :
    gW D w a = ((isometryEquivRealOfIsReal (isReal_place D w) (a w) : ℝ) : ℂ) := by
  rw [gW_apply, ← extensionEmbeddingOfIsReal_apply (isReal_place D w)]
  rfl
theorem gW_symm (w : InfinitePlace D.host.F) (t : ℝ) :
    extensionEmbedding w ((isometryEquivRealOfIsReal (isReal_place D w)).symm t) = (t : ℂ) := by
  rw [← extensionEmbeddingOfIsReal_apply (isReal_place D w)]
  congr 1
  exact (isometryEquivRealOfIsReal (isReal_place D w)).apply_symm_apply t
theorem gW_algebraMap (τ : D.what₂.Tau) (x : D.host.F) :
    gW D (plW D τ) (algebraMap D.host.F (Ainf D.host.F) x) = fEmb D τ x := by
  rw [gW_apply, InfiniteAdeleRing.algebraMap_apply, extensionEmbedding_coe, plW_embedding D τ]
  rfl
def thetaC (τ : D.what₂.Tau) : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ :=
  letI : Algebra D.host.F ℂ := (fEmb D τ).toAlgebra
  (Algebra.TensorProduct.productMap
    ({ gW D (plW D τ) with commutes' := fun x => gW_algebraMap D τ x } : Ainf D.host.F →ₐ[D.host.F] ℂ)
    ({ tauE D τ with commutes' := fun _ => rfl } : D.host.E →ₐ[D.host.F] ℂ)).toRingHom
theorem thetaC_tmul (τ : D.what₂.Tau) (a : Ainf D.host.F) (x : D.host.E) :
    thetaC D τ (a ⊗ₜ[D.host.F] x) = gW D (plW D τ) a * tauE D τ x := by
  let _ : Algebra D.host.F ℂ := (fEmb D τ).toAlgebra
  exact Algebra.TensorProduct.productMap_apply_tmul _ _ a x
theorem exists_alpha : ∃ α : D.host.E, star α = -α ∧ α ≠ 0 := by
  have h2 : Module.finrank D.host.F D.host.E = 2 := D.sp.cm.deg2
  have hb : ∃ b : D.host.E, b ∉ (algebraMap D.host.F D.host.E).range := by
    by_contra hc
    push Not at hc
    have : Module.finrank D.host.F D.host.E ≤ 1 := finrank_le_one (1 : D.host.E) fun w => by
      obtain ⟨c, hc⟩ := hc w
      exact ⟨c, by rw [Algebra.smul_def, mul_one, hc]⟩
    omega
  obtain ⟨b, hb⟩ := hb
  refine ⟨b - star b, by simp [star_sub, star_star], fun h0 => hb ?_⟩
  have : star b = b := (sub_eq_zero.mp h0).symm
  exact (D.sp.cm.fixed b).mp this
def alphaE : D.host.E := (exists_alpha D).choose
theorem star_alphaE : star (alphaE D) = -alphaE D := (exists_alpha D).choose_spec.1
theorem alphaE_ne : alphaE D ≠ 0 := (exists_alpha D).choose_spec.2
theorem linInd_alpha : LinearIndependent D.host.F ![(1 : D.host.E), alphaE D] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have ht : t = 0 := by
    by_contra ht
    have e1 : alphaE D = algebraMap D.host.F D.host.E (-(s / t)) := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
      have ht' : algebraMap D.host.F D.host.E t ≠ 0 := by
        rwa [ne_eq, map_eq_zero_iff _ (algebraMap D.host.F D.host.E).injective]
      rw [map_neg, map_div₀]
      field_simp
      linear_combination hst
    have e2 := star_alphaE D
    rw [e1, star_algebraMapF] at e2
    have e3 : algebraMap D.host.F D.host.E (-(s / t)) = 0 := by
      have := e2; rw [← e1] at this
      have h2 : (2 : D.host.E) * alphaE D = 0 := by linear_combination this
      rw [← e1]
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    exact alphaE_ne D (e1.trans e3)
  subst ht
  refine ⟨?_, rfl⟩
  rw [zero_smul, add_zero, Algebra.smul_def, mul_one] at hst
  exact (map_eq_zero_iff _ (algebraMap D.host.F D.host.E).injective).mp hst
def basE : Module.Basis (Fin 2) D.host.F D.host.E :=
  basisOfLinearIndependentOfCardEqFinrank (linInd_alpha D) (by rw [Fintype.card_fin]; exact D.sp.cm.deg2.symm)
theorem basE_zero : basE D 0 = 1 := by simp [basE]
theorem basE_one : basE D 1 = alphaE D := by simp [basE]
def basA : Module.Basis (Fin 2) (Ainf D.host.F) (Ainf D.host.F ⊗[D.host.F] D.host.E) :=
  Algebra.TensorProduct.basis (Ainf D.host.F) (basE D)
theorem decomp (x : Ainf D.host.F ⊗[D.host.F] D.host.E) :
    x = (basA D).repr x 0 ⊗ₜ[D.host.F] (1 : D.host.E) + (basA D).repr x 1 ⊗ₜ[D.host.F] alphaE D := by
  conv_lhs => rw [← (basA D).sum_repr x]
  rw [Fin.sum_univ_two]
  simp only [basA, Algebra.TensorProduct.basis_apply, basE_zero, basE_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
def betaT (τ : D.what₂.Tau) : ℂ := tauE D τ (alphaE D)
theorem conj_betaT (τ : D.what₂.Tau) : starRingEnd ℂ (betaT D τ) = -betaT D τ := by
  rw [betaT, ← tauE_star, star_alphaE, map_neg]
theorem betaT_re (τ : D.what₂.Tau) : (betaT D τ).re = 0 := by
  have h := congrArg Complex.re (conj_betaT D τ)
  rw [Complex.conj_re, Complex.neg_re] at h
  linarith
theorem betaT_im_ne (τ : D.what₂.Tau) : (betaT D τ).im ≠ 0 := by
  intro h
  have : betaT D τ = 0 := Complex.ext (betaT_re D τ) h
  exact alphaE_ne D ((map_eq_zero_iff _ (tauE D τ).injective).mp this)
theorem thetaC_decomp (τ : D.what₂.Tau) (x : Ainf D.host.F ⊗[D.host.F] D.host.E) :
    thetaC D τ x = gW D (plW D τ) ((basA D).repr x 0) + gW D (plW D τ) ((basA D).repr x 1) * betaT D τ := by
  conv_lhs => rw [decomp D x]
  rw [map_add, thetaC_tmul, thetaC_tmul, map_one, mul_one]
  rfl
theorem thetaC_inj (x : Ainf D.host.F ⊗[D.host.F] D.host.E) (h : ∀ τ, thetaC D τ x = 0) : x = 0 := by
  have hc : ∀ i : Fin 2, (basA D).repr x i = 0 := by
    have key : ∀ τ, gW D (plW D τ) ((basA D).repr x 0) = 0 ∧ gW D (plW D τ) ((basA D).repr x 1) = 0 := by
      intro τ
      have h0 := h τ
      rw [thetaC_decomp, gW_real, gW_real] at h0
      set r0 := isometryEquivRealOfIsReal (isReal_place D (plW D τ)) ((basA D).repr x 0 (plW D τ))
      set r1 := isometryEquivRealOfIsReal (isReal_place D (plW D τ)) ((basA D).repr x 1 (plW D τ))
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
        betaT_re, mul_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im, add_zero] at hre him
      have h1 : r1 = 0 := by
        rcases mul_eq_zero.mp him with h | h
        · exact h
        · exact absurd h (betaT_im_ne D τ)
      rw [gW_real, gW_real]
      exact ⟨Complex.ofReal_eq_zero.mpr hre, Complex.ofReal_eq_zero.mpr h1⟩
    have hz : ∀ i : Fin 2, (∀ τ, gW D (plW D τ) ((basA D).repr x i) = 0) → (basA D).repr x i = 0 := by
      intro i hi
      funext w
      obtain ⟨τ, rfl⟩ : ∃ τ, plW D τ = w := ⟨_, plW_symm D w⟩
      apply (extensionEmbedding (plW D τ)).injective
      rw [← gW_apply, hi τ]
      exact (map_zero (extensionEmbedding (plW D τ))).symm
    intro i
    fin_cases i
    · exact hz 0 fun τ => (key τ).1
    · exact hz 1 fun τ => (key τ).2
  have : (basA D).repr x = 0 := Finsupp.ext hc
  simpa using congrArg (basA D).repr.symm this
def preA (y : D.what₂.Tau → ℂ) (k : Fin 2) : Ainf D.host.F := fun w =>
  (isometryEquivRealOfIsReal (isReal_place D w)).symm
    (if k = 0 then (y ((Formalism.L2.Host.tauPl D).symm w)).re
      else (y ((Formalism.L2.Host.tauPl D).symm w)).im / (betaT D ((Formalism.L2.Host.tauPl D).symm w)).im)
def splitInv (y : D.what₂.Tau → ℂ) : Ainf D.host.F ⊗[D.host.F] D.host.E :=
  preA D y 0 ⊗ₜ[D.host.F] (1 : D.host.E) + preA D y 1 ⊗ₜ[D.host.F] alphaE D
theorem archimedean_image_real (y : D.what₂.Tau → ℂ) (τ : D.what₂.Tau) :
    gW D (plW D τ) (preA D y 0) = ((y τ).re : ℂ) := by
  rw [gW_apply]
  dsimp only [preA]
  rw [if_pos rfl, gW_symm, symm_plW]
theorem archimedean_image_imaginary (y : D.what₂.Tau → ℂ) (τ : D.what₂.Tau) :
    gW D (plW D τ) (preA D y 1) = (((y τ).im / (betaT D τ).im : ℝ) : ℂ) := by
  rw [gW_apply]
  dsimp only [preA]
  rw [if_neg (by decide), gW_symm, symm_plW]
theorem thetaC_splitInv (y : D.what₂.Tau → ℂ) (τ : D.what₂.Tau) : thetaC D τ (splitInv D y) = y τ := by
  rw [splitInv, map_add, thetaC_tmul, thetaC_tmul, map_one, mul_one, archimedean_image_real, archimedean_image_imaginary,
    show tauE D τ (alphaE D) = betaT D τ from rfl]
  apply Complex.ext
  · simp [Complex.mul_re, betaT_re]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add, betaT_re, mul_zero, add_zero]
    field_simp [betaT_im_ne D τ]
def splitHom : Ainf D.host.F ⊗[D.host.F] D.host.E →+* (D.what₂.Tau → ℂ) := RingHom.pi fun τ => thetaC D τ
theorem splitHom_bij : Function.Bijective (splitHom D) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => thetaC_inj D x fun τ => congrFun hx τ, fun y =>
    ⟨splitInv D y, funext fun τ => thetaC_splitInv D y τ⟩⟩
def splitEquiv : (Ainf D.host.F ⊗[D.host.F] D.host.E) ≃+* (D.what₂.Tau → ℂ) := RingEquiv.ofBijective _ (splitHom_bij D)
instance isModuleTopology_ainfE : IsModuleTopology (Ainf D.host.F) (Ainf D.host.F ⊗[D.host.F] D.host.E) := ⟨rfl⟩
end Formalism.IndefR.Eqv
end


