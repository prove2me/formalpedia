-- Prove2me | Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:04:48.089642+00:00
-- url     : https://prove2.me/theorems/fcedc5b2-61b1-5d5d-95ff-43908defe358
-- title:
--   T2 Space Adele Ring
-- statement:
--   Definitions and structural lemmas for T2 Space Adele Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_ba.hex_0c.Thm_GlobalTheory_AdelicU_isCompact_stabLoc
import Theorems.hex_e3.hex_4a.Thm_GlobalTheory_AdelicU_isEmbedding_matHom
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_67.hex_d6.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_infiniteAdeleRing_of_numberField_field
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_a6.hex_8b.Thm_GlobalTheory_Doubling_aH_ioDiag
import Theorems.hex_5e.hex_35.Thm_GlobalTheory_Doubling_absE_conjUnit
import Theorems.hex_18.hex_64.Thm_GlobalTheory_Doubling_conjUnit_detH
import Theorems.hex_0c.hex_00.Thm_GlobalTheory_Doubling_continuous_aOf
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_Doubling_continuous_absE
import Theorems.hex_1e.hex_ae.Thm_GlobalTheory_Doubling_continuous_absEv
import Theorems.hex_be.hex_da.Thm_GlobalTheory_Doubling_exists_leviElt_mem_UJ
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_e6.hex_2e.Thm_GlobalTheory_Doubling_gram_hdbl
import Theorems.hex_4b.hex_99.Thm_GlobalTheory_Doubling_gram_hsum
import Theorems.hex_9c.hex_55.Thm_GlobalTheory_Doubling_hom_pos
import Theorems.hex_d4.hex_97.Thm_GlobalTheory_Doubling_isClosed_siegelOf
import Theorems.hex_a0.hex_2e.Thm_GlobalTheory_Doubling_isCompact_levelAll
import Theorems.hex_7e.hex_96.Thm_GlobalTheory_Doubling_isLattice_frameLat
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_28.hex_bc.Thm_GlobalTheory_Doubling_isUnit_det_JR
import Theorems.hex_c7.hex_48.Thm_GlobalTheory_Doubling_iwAbs_mul_of_triv
import Theorems.hex_4c.hex_04.Thm_GlobalTheory_Doubling_leviElt_mem_anti
import Theorems.hex_14.hex_48.Thm_GlobalTheory_Doubling_leviElt_mem_diag
import Theorems.hex_e5.hex_fb.Thm_GlobalTheory_Doubling_leviMat_leviElt
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf
import Theorems.hex_db.hex_9f.Thm_GlobalTheory_Doubling_sigR_invol
import Theorems.hex_49.hex_0a.Thm_GlobalTheory_Doubling_t2Space_tensorProduct_finiteExtension
import Theorems.hex_53.hex_35.Thm_GlobalTheory_Doubling_triv_of_isCompact
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section Points
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (ν : (R ⊗[F] E)ˣ →* ℝ≥0)
  (K : Subgroup (HA R σ Q))
def HasIwasawa : Prop := ∀ g : HA R σ Q, ∃ p : siegelH R σ Q, ∃ k ∈ K, g = p * k
abbrev hgtH : HA R σ Q → ℝ≥0 := hgtOf finSumFinEquiv (matHom R σ Q) ν K
abbrev degPSH [TopologicalSpace R] (μ : (R ⊗[F] E)ˣ →* Circle) (s : ℂ) : Submodule ℂ (HA R σ Q → ℂ) :=
  degPSOf finSumFinEquiv (matHom R σ Q) ν K μ s
abbrev flatH (Φ : HA R σ Q → ℂ) (s₀ s : ℂ) : HA R σ Q → ℂ := flatOf finSumFinEquiv (matHom R σ Q) ν K Φ s₀ s
variable {Q}
def zetaH [TopologicalSpace R] (h : Q = dblGram finSumFinEquiv J) (m : Measure (HA R σ J)) (Φ : HA R σ Q → ℂ)
    (c : HA R σ J → ℂ) : ℂ := pairInt m (fun g => Φ (ioH R σ h (g, 1))) c
def ZetaConvH [TopologicalSpace R] (h : Q = dblGram finSumFinEquiv J) (m : Measure (HA R σ J)) (Φ : HA R σ Q → ℂ)
    (c : HA R σ J → ℂ) : Prop := PairConv m (fun g => Φ (ioH R σ h (g, 1))) c
variable {σ ν K}
@[simp] theorem flatH_self (Φ : HA R σ Q → ℂ) (s₀ : ℂ) : flatH σ Q ν K Φ s₀ s₀ = Φ := flatSec_self Φ s₀
variable [TopologicalSpace R]
omit [TopologicalSpace R] in

theorem abs_detH (hν : ∀ x, ν (conjUnit σ x) = ν x) {m : ℕ} {J : Matrix (Fin m) (Fin m) E} (hJ : J.det ≠ 0)
    (g : HA R σ J) : ν (detH R σ J g) = 1 := by
  have h := hν (detH R σ J g)
  rw [conjUnit_detH hJ, map_inv, inv_eq_iff_eq_inv, ← mul_eq_one_iff_eq_inv₀ (hom_pos ν _).ne', ← sq] at h
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 h
variable [IsTopologicalRing R] [FiniteDimensional F E]
theorem continuous_aH : Continuous (aH R σ Q) :=
  haveI := isTopologicalRing_tens (F := F) (E := E) (R := R)
  continuous_aOf (isEmbedding_matHom R σ Q).continuous
variable [T2Space R]
theorem isClosed_siegelH : IsClosed (siegelH R σ Q : Set (HA R σ Q)) :=
  haveI := isTopologicalRing_tens (F := F) (E := E) (R := R)
  haveI := t2Space_tensorProduct_finiteExtension (F := F) (E := E) (R := R)
  isClosed_siegelOf (isEmbedding_matHom R σ Q).continuous
variable (hν : Continuous ν) (hK : IsCompact (K : Set (HA R σ Q)))
include hν hK
theorem abs_aH_eq_one (p : siegelH R σ Q) (hp : (p : HA R σ Q) ∈ K) : ν (aH R σ Q p) = 1 :=
  triv_of_isCompact (δ := absAOf finSumFinEquiv (matHom R σ Q) ν) isClosed_siegelH (hν.comp continuous_aH) hK p hp
theorem hgtH_mul (p : siegelH R σ Q) {k : HA R σ Q} (hk : k ∈ K) : hgtH σ Q ν K (p * k) = ν (aH R σ Q p) :=
  iwAbs_mul_of_triv (δ := absAOf finSumFinEquiv (matHom R σ Q) ν) (abs_aH_eq_one hν hK) p hk
namespace HasIwasawa
variable (hI : HasIwasawa σ Q K)
include hI
end HasIwasawa
end Points
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
section Defs
variable (v : HeightOneSpectrum (𝓞 F)) (w : InfinitePlace F) (b : GL (Fin n) (w.Completion ⊗[F] E))
  (a : GL (Fin n) (AF F ⊗[F] E))
abbrev hgtFin : GLoc σ Q v → ℝ≥0 := hgtH σ Q (absEv F E v) (KFin σ Q L v)
abbrev hgtArch : GArch σ Q w → ℝ≥0 := hgtH σ Q (absEw F E w) (KArch σ Q w b)
abbrev hgtAd : GAd σ Q → ℝ≥0 := hgtH σ Q (absE F E) (KAd σ Q L a)
abbrev degPSFin (μ : (Fv F v ⊗[F] E)ˣ →* Circle) (s : ℂ) : Submodule ℂ (GLoc σ Q v → ℂ) :=
  degPSH σ Q (absEv F E v) (KFin σ Q L v) μ s
abbrev degPSArch (μ : (w.Completion ⊗[F] E)ˣ →* Circle) (s : ℂ) : Submodule ℂ (GArch σ Q w → ℂ) :=
  degPSH σ Q (absEw F E w) (KArch σ Q w b) μ s
abbrev degPSAd (μ : (AF F ⊗[F] E)ˣ →* Circle) (s : ℂ) : Submodule ℂ (GAd σ Q → ℂ) :=
  degPSH σ Q (absE F E) (KAd σ Q L a) μ s
abbrev flatFin (Φ : GLoc σ Q v → ℂ) (s₀ s : ℂ) : GLoc σ Q v → ℂ := flatH σ Q (absEv F E v) (KFin σ Q L v) Φ s₀ s
abbrev flatArch (Φ : GArch σ Q w → ℂ) (s₀ s : ℂ) : GArch σ Q w → ℂ := flatH σ Q (absEw F E w) (KArch σ Q w b) Φ s₀ s
abbrev flatAd (Φ : GAd σ Q → ℂ) (s₀ s : ℂ) : GAd σ Q → ℂ := flatH σ Q (absE F E) (KAd σ Q L a) Φ s₀ s
def prodFun (Φi : ∀ w, GArch σ Q w → ℂ) (Φf : ∀ v, GLoc σ Q v → ℂ) : GAd σ Q → ℂ :=
  fun g => (∏ w, Φi w (projArch σ Q w g)) * ∏ᶠ v, Φf v (proj σ Q v g)
def AlmostOne (Φf : ∀ v, GLoc σ Q v → ℂ) : Prop := ∀ᶠ v in Filter.cofinite, ∀ k ∈ KFin σ Q L v, Φf v k = 1
variable {Q} (h : Q = dblGram finSumFinEquiv J) {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
def zetaFin (m : Measure (GLoc σ J v)) (Φ : GLoc σ Q v → ℂ) (s₀ s : ℂ) (π : GLoc σ J v → X → X) (x y : X) : ℂ :=
  zetaH σ h m (flatFin σ Q L v Φ s₀ s) (coef π x y)
def ZetaConvFin (m : Measure (GLoc σ J v)) (Φ : GLoc σ Q v → ℂ) (s₀ s : ℂ) (π : GLoc σ J v → X → X) (x y : X) : Prop :=
  ZetaConvH σ h m (flatFin σ Q L v Φ s₀ s) (coef π x y)
def zetaArch (m : Measure (GArch σ J w)) (Φ : GArch σ Q w → ℂ) (s₀ s : ℂ) (π : GArch σ J w → X → X) (x y : X) : ℂ :=
  zetaH σ h m (flatArch σ Q w b Φ s₀ s) (coef π x y)
def ZetaConvArch (m : Measure (GArch σ J w)) (Φ : GArch σ Q w → ℂ) (s₀ s : ℂ) (π : GArch σ J w → X → X) (x y : X) :
    Prop := ZetaConvH σ h m (flatArch σ Q w b Φ s₀ s) (coef π x y)
end Defs
section Lemmas
variable {σ Q L} {a : GL (Fin n) (AF F ⊗[F] E)}
variable [Submodule.IsLattice E L]
theorem isCompact_KFin (v : HeightOneSpectrum (𝓞 F)) : IsCompact (KFin σ Q L v : Set (GLoc σ Q v)) :=
  isCompact_stabLoc σ Q _ v
theorem isCompact_KAd (hc : IsCMExt F E σ) : IsCompact (KAd σ Q L a : Set (GAd σ Q)) := isCompact_levelAll hc Q _ _
theorem t2Space_adeleRing' : T2Space (AF F) :=
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_infiniteAdeleRing_of_numberField_field F
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField F
  inferInstanceAs (T2Space (Ainf F × Af F))
theorem hgtFin_mul {v : HeightOneSpectrum (𝓞 F)} (p : siegelH (Fv F v) σ Q) {k : GLoc σ Q v} (hk : k ∈ KFin σ Q L v) :
    hgtFin σ Q L v (p * k) = absEv F E v (aH _ σ Q p) := hgtH_mul (continuous_absEv v) (isCompact_KFin v) p hk
theorem hgtAd_mul (hc : IsCMExt F E σ) (p : siegelH (AF F) σ Q) {k : GAd σ Q} (hk : k ∈ KAd σ Q L a) :
    hgtAd σ Q L a (p * k) = absE F E (aH _ σ Q p) :=
  haveI := t2Space_adeleRing' (F := F)
  hgtH_mul continuous_absE (isCompact_KAd hc) p hk
end Lemmas
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
abbrev negSp (V : HSp D) : HSp D := hneg V
abbrev sumSp (V W : HSp D) : HSp D := hsum V W
abbrev dblSp (V : HSp D) : HSp D := hdbl V
def ioSum (V W : HSp D) : GA D V × GA D W →* GA D (sumSp V W) := sumH _ D.sp.cm.sig (gram_hsum V W)
variable (V : HSp D)
def negEquiv : GA D (negSp V) ≃* GA D V :=
  MulEquiv.subgroupCongr ((congrArg (UJ _) (Matrix.map_neg _ (map_neg (incA D)) V.gram)).trans (UJ_neg _ _))
def io : GA D V × GA D V →* GA D (dblSp V) := ioH _ D.sp.cm.sig (gram_hdbl V)
abbrev siegel : Subgroup (GA D (dblSp V)) := siegelH _ D.sp.cm.sig (dblSp V).gram
abbrev siegelQ : Subgroup (GA D (dblSp V)) := siegel V ⊓ GQ (dblSp V)
abbrev aP : siegel V →* (AE D)ˣ := aH _ D.sp.cm.sig (dblSp V).gram
abbrev detA : GA D V →* (AE D)ˣ := detH _ D.sp.cm.sig V.gram
variable (D) in

abbrev absA : (AE D)ˣ →* ℝ≥0 := absE D.host.F D.host.E
abbrev IsMaj (a : GL (Fin V.rank) (AE D)) : Prop := IsMajorantFrame D.sp.cm.sig V.gram a
variable (a : GL (Fin V.rank) (AE D))
abbrev Kmax : Subgroup (GA D V) := levelAll D.sp.cm.sig V.gram (frameLat V) a
abbrev Khat : Subgroup (GA D (dblSp V)) := KAd D.sp.cm.sig (dblSp V).gram (frameLat V) a
abbrev hgt : GA D (dblSp V) → ℝ≥0 := hgtAd D.sp.cm.sig (dblSp V).gram (frameLat V) a
abbrev degPS (μ : (AE D)ˣ →* Circle) (s : ℂ) : Submodule ℂ (GA D (dblSp V) → ℂ) :=
  degPSAd D.sp.cm.sig (dblSp V).gram (frameLat V) a μ s
abbrev flat (Φ : GA D (dblSp V) → ℂ) (s₀ s : ℂ) : GA D (dblSp V) → ℂ :=
  flatAd D.sp.cm.sig (dblSp V).gram (frameLat V) a Φ s₀ s
abbrev zetaA (m : Measure (GA D V)) (Φ : GA D (dblSp V) → ℂ) (s₀ s : ℂ) (c : GA D V → ℂ) : ℂ :=
  zetaH D.sp.cm.sig (gram_hdbl V) m (flat V a Φ s₀ s) c
abbrev ZetaConvA (m : Measure (GA D V)) (Φ : GA D (dblSp V) → ℂ) (s₀ s : ℂ) (c : GA D V → ℂ) : Prop :=
  ZetaConvH D.sp.cm.sig (gram_hdbl V) m (flat V a Φ s₀ s) c
section Local
variable (v : HeightOneSpectrum (𝓞 D.host.F)) (w : InfinitePlace D.host.F)
  {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
abbrev Gv : Type := GLoc D.sp.cm.sig V.gram v
abbrev Gw : Type := GArch D.sp.cm.sig V.gram w
abbrev degPSv (μ : (AE D)ˣ →* Circle) (s : ℂ) : Submodule ℂ (Gv (dblSp V) v → ℂ) :=
  degPSFin D.sp.cm.sig (dblSp V).gram (frameLat V) v (charAt μ v) s
abbrev degPSw (μ : (AE D)ˣ →* Circle) (s : ℂ) : Submodule ℂ (Gw (dblSp V) w → ℂ) :=
  degPSArch D.sp.cm.sig (dblSp V).gram w (bc (compInf _ _ w) a) (charAtInf μ w) s
abbrev Zv (m : Measure (Gv V v)) (Φ : Gv (dblSp V) v → ℂ) (s₀ s : ℂ) (π : Gv V v → X → X) (x y : X) : ℂ :=
  zetaFin D.sp.cm.sig (frameLat V) v (gram_hdbl V) m Φ s₀ s π x y
abbrev ZvConv (m : Measure (Gv V v)) (Φ : Gv (dblSp V) v → ℂ) (s₀ s : ℂ) (π : Gv V v → X → X) (x y : X) : Prop :=
  ZetaConvFin D.sp.cm.sig (frameLat V) v (gram_hdbl V) m Φ s₀ s π x y
abbrev Zw (m : Measure (Gw V w)) (Φ : Gw (dblSp V) w → ℂ) (s₀ s : ℂ) (π : Gw V w → X → X) (x y : X) : ℂ :=
  zetaArch D.sp.cm.sig w (bc (compInf _ _ w) a) (gram_hdbl V) m Φ s₀ s π x y
abbrev ZwConv (m : Measure (Gw V w)) (Φ : Gw (dblSp V) w → ℂ) (s₀ s : ℂ) (π : Gw V w → X → X) (x y : X) : Prop :=
  ZetaConvArch D.sp.cm.sig w (bc (compInf _ _ w) a) (gram_hdbl V) m Φ s₀ s π x y
abbrev dLoc (W : HSp D) (s : ℂ) : ℂ := GlobalTheory.LFun.dv D.host.E V.rank W.rank v s
end Local
instance isLattice_frameLat_host : Submodule.IsLattice D.host.E (frameLat V) := isLattice_frameLat V
theorem isHermND_gram : IsHermND D.sp.cm.sig V.gram :=
  ⟨fun i j => V.herm.eq (V.frame j) (V.frame i), (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.gram_det_isUnit V).ne_zero⟩
theorem hgt_mul (p : siegel V) {k : GA D (dblSp V)} (hk : k ∈ Khat V a) : hgt V a (p * k) = absA D (aP V p) :=
  hgtAd_mul (Q := (dblSp V).gram) (L := frameLat V) (a := a) (isCMExt_host D) p hk
example (g : GA D V) : hgt V a (io V (g, g)) = 1 := by
  have := hgt_mul V a (ioDiag (gram_hdbl V) g) (one_mem _)
  rwa [mul_one, aH_ioDiag, abs_detH (absE_conjUnit _) (isHermND_gram V).2] at this
end Record
theorem exists_leviH {R : Type} [CommRing R] [Algebra F R] {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x)
    {Q : Matrix (Fin (n + n)) (Fin (n + n)) E} (h : Q = dblGram finSumFinEquiv J) (hJ : IsHermND σ J)
    (α : GL (Fin n) (R ⊗[F] E)) : ∃ p : siegelH R σ Q, (p : HA R σ Q) ∈ leviH R σ Q ∧
      leviOf finSumFinEquiv (matHom R σ Q) p = α ∧ aH R σ Q p = Matrix.GeneralLinearGroup.det α := by
  letI : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  letI : Invertible (2 : R ⊗[F] E) := (Invertible.map (algebraMap F (R ⊗[F] E)) 2).copy _ (map_ofNat _ 2).symm
  obtain ⟨β, hβ⟩ := exists_leviElt_mem_UJ finSumFinEquiv (σ := Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R σ) (sigR_invol hσ)
    (J := JR R J) (by ext i j; exact congrArg (fun x => (1 : R) ⊗ₜ[F] x) (hJ.1 i j)) (isUnit_det_JR hJ.2) α
  rw [← JR_dblGram, ← h] at hβ
  obtain ⟨g, hg⟩ : ∃ g : HA R σ Q, matHom R σ Q g = leviElt finSumFinEquiv (α, β) := ⟨⟨_, hβ⟩, rfl⟩
  have h1 : g ∈ siegelH R σ Q := Subgroup.mem_comap.2 (hg ▸ leviElt_mem_diag finSumFinEquiv (α, β))
  have e : leviOf finSumFinEquiv (matHom R σ Q) ⟨g, h1⟩ = α :=
    Units.ext (by rw [val_leviOf, hg, leviMat_leviElt])
  exact ⟨⟨g, h1⟩, ⟨h1, Subgroup.mem_comap.2 (hg ▸ leviElt_mem_anti finSumFinEquiv (α, β))⟩, e,
    by rw [aH, aOf, MonoidHom.comp_apply, e]⟩
example (hd : Module.finrank F E = 2) {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J)
    [Submodule.IsLattice E L] (v : HeightOneSpectrum (𝓞 F)) (c : (Fv F v)ˣ) :
    ∃ g, hgtFin σ (dblGram finSumFinEquiv J) L v g = ‖c.1‖₊ ^ (2 * n) := by
  obtain ⟨p, -, -, hp⟩ := exists_leviH hσ rfl hJ (Matrix.GeneralLinearGroup.scalar (Fin n)
    (Units.map (algebraMap (Fv F v) (Fv F v ⊗[F] E)).toMonoidHom c))
  refine ⟨p * 1, ?_⟩
  rw [hgtFin_mul p (one_mem _), hp, pow_mul, ← hd, ← absEv_algebraMap, ← map_pow]
  congr 1
  ext
  simp
example {R : Type} [CommRing R] [Algebra F R] (Q : Matrix (Fin (0 + 0)) (Fin (0 + 0)) E) (K : Subgroup (HA R σ Q)) :
    HasIwasawa σ Q K := fun g =>
  ⟨⟨g, mem_siegelOf.2 (Subsingleton.elim _ _)⟩, 1, one_mem _, (mul_one g).symm⟩
end GlobalTheory.Doubling
end


