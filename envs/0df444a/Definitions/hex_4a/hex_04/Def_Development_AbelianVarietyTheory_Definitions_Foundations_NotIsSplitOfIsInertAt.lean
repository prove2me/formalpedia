-- Prove2me | Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T02:13:05.431404+00:00
-- url     : https://prove2.me/theorems/4a046c13-57ac-56da-ac7a-93ed01be2ab2
-- title:
--   Not Is Split Of Is Inert At
-- statement:
--   Definitions and structural lemmas for Not Is Split Of Is Inert At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsSplitOfIsInertAt.lean

import Mathlib
import Definitions.hex_8c.hex_de.Def_Formalism_SatakeDualWeyl_StatementG
import Definitions.hex_f2.hex_4f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedLocW
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_7f.Thm_GlobalTheory_AdeleBaseChange_adMap_algebraMap
import Theorems.hex_0b.hex_23.Thm_GlobalTheory_AdeleBaseChange_locMap_algebraMap
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_fc.hex_8e.Thm_GlobalTheory_AdeleBaseChange_map_surjective
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_14.hex_e0.Thm_GlobalTheory_LGrp_card_bcParam
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
namespace GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section Compl
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
def complMap (h : w.under (𝓞 F) = v) : Fv F v →+* w.adicCompletion E := by
  subst h; exact GlobalTheory.AdeleBaseChange.locMap F w
theorem complMap_algebraMap (h : w.under (𝓞 F) = v) (x : F) :
    complMap h (algebraMap F _ x) = algebraMap E _ (algebraMap F E x) := by
  subst h; exact GlobalTheory.AdeleBaseChange.locMap_algebraMap w x
def toCompl (h : w.under (𝓞 F) = v) : Fv F v ⊗[F] E →+* w.adicCompletion E :=
  letI : Algebra F (w.adicCompletion E) := ((algebraMap E (w.adicCompletion E)).comp (algebraMap F E)).toAlgebra
  (Algebra.TensorProduct.productMap (⟨complMap h, complMap_algebraMap h⟩ : Fv F v →ₐ[F] w.adicCompletion E)
    (⟨algebraMap E _, fun _ => rfl⟩ : E →ₐ[F] w.adicCompletion E)).toRingHom
@[simp] theorem toCompl_tmul (h : w.under (𝓞 F) = v) (a : Fv F v) (x : E) :
    toCompl h (a ⊗ₜ[F] x) = complMap h a * algebraMap E _ x := rfl
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
def locMat (h : w.under (𝓞 F) = v) : GLoc σ J v →* GL (Fin n) (w.adicCompletion E) :=
  (bc (toCompl h)).comp (matHom _ σ J)
variable (w) in

def latAt : Submodule (Ov E w) (Fin n → w.adicCompletion E) :=
  Submodule.span (Ov E w) ((fun x i => algebraMap E (w.adicCompletion E) (x i)) '' (L : Set (Fin n → E)))
variable (w) in

def IsFrameAt (a : GL (Fin n) (w.adicCompletion E)) : Prop :=
  ∀ y : Fin n → w.adicCompletion E, (∀ i, y i ∈ Ov E w) ↔ a.1 *ᵥ y ∈ latAt w L
def IsSplitChart (h : w.under (𝓞 F) = v) (e : GLoc σ J v ≃* GL (Fin n) (w.adicCompletion E)) : Prop :=
  (∃ a, IsFrameAt w L a ∧ ∀ g, e g = a⁻¹ * locMat σ J h g * a) ∧ ∀ g, g ∈ stabLoc σ J L v ↔ e g ∈ KGL w n
def IsConjAt (h : w.under (𝓞 F) = v) (c : w.adicCompletion E →+* w.adicCompletion E) : Prop :=
  ∀ y, c (toCompl h y) = toCompl h (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR _ σ y)
def IsInertChart (h : w.under (𝓞 F) = v) (c : w.adicCompletion E →+* w.adicCompletion E)
    (e : GLoc σ J v ≃* GU c n) : Prop :=
  IsConjAt σ h c ∧
    (∃ a, IsFrameAt w L a ∧ cT c a.1 * J.map (algebraMap E _) * a.1 = antiJ _ n ∧
      ∀ g, (e g : GL (Fin n) (w.adicCompletion E)) = a⁻¹ * locMat σ J h g * a) ∧
    ∀ g, g ∈ stabLoc σ J L v ↔ e g ∈ KU c n
variable {σ J L}
end Compl
section Param
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} {V : Type} [AddCommGroup V] [Module ℂ V]
def IsParamVec (h : w.under (𝓞 F) = v) (ρ : Representation ℂ (GLoc σ J v) V) (x : V) (B : Multiset ℂˣ) : Prop :=
  (IsSplit (E := E) v ∧ ∃ e, IsSplitChart σ J L h e ∧ IsSatVecGL w (ρ.comp e.symm.toMonoidHom) x B) ∨
  (IsInertAt F E v w ∧ ∃ c ϖ e α, IsUnramInv ϖ c (qV F v) ∧ IsInertChart σ J L h c e ∧
    IsSatVecU ϖ (qV F v) (ρ.comp e.symm.toMonoidHom) x α ∧ B = bcParam n α)
def HasParam (h : w.under (𝓞 F) = v) (ρ : Representation ℂ (GLoc σ J v) V) (B : Multiset ℂˣ) : Prop :=
  (IsSplit (E := E) v ∧ ∃ e, IsSplitChart σ J L h e ∧ HasSatGL w (ρ.comp e.symm.toMonoidHom) B) ∨
  (IsInertAt F E v w ∧ ∃ c ϖ e α, IsUnramInv ϖ c (qV F v) ∧ IsInertChart σ J L h c e ∧
    HasSatU ϖ (qV F v) (ρ.comp e.symm.toMonoidHom) α ∧ B = bcParam n α)
open Classical in

def paramOf (h : w.under (𝓞 F) = v) (ρ : Representation ℂ (GLoc σ J v) V) : Multiset ℂˣ :=
  if hB : ∃ B, HasParam σ J L h ρ B then hB.choose else 0
variable (n) in

def IsSysParam (h : w.under (𝓞 F) = v) (c : List ℤ → ℂ) (B : Multiset ℂˣ) : Prop :=
  (IsSplit (E := E) v ∧ B.card = n ∧
    ∀ j ≤ n, c (List.replicate j 1 ++ List.replicate (n - j) 0) = satEig (qV E w) n B j) ∨
  (IsInertAt F E v w ∧ ∃ τ ϖ α, IsUnramInv ϖ τ (qV F v) ∧ IsConjAt σ h τ ∧ B = bcParam n α ∧
    ∀ (d : Fin n → ℤ) (t : GU τ n), Antitone d → t.1.1 = Matrix.diagonal (fun i => ϖ ^ d i) →
      c (List.ofFn d) = SatU ϖ (qV F v) (dosetInd ℂ (KU τ n) t) fun i => (α i : ℂ))
variable {σ J L} {h : w.under (𝓞 F) = v} {ρ : Representation ℂ (GLoc σ J v) V} {x : V} {B B' : Multiset ℂˣ}
theorem IsParamVec.card (hx : IsParamVec σ J L h ρ x B) : B.card = n := by
  rcases hx with ⟨-, e, -, hx⟩ | ⟨-, c, ϖ, e, α, -, -, -, rfl⟩
  · exact hx.2.2.1
  · exact GlobalTheory.LGrp.card_bcParam n α
end Param
section Global
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
  (S : Set (HeightOneSpectrum (𝓞 F))) {V : Type} [AddCommGroup V] [Module ℂ V]
  {Vl : HeightOneSpectrum (𝓞 F) → Type} [∀ v, AddCommGroup (Vl v)] [∀ v, Module ℂ (Vl v)]
def HasParamOff (π : ∀ v, Representation ℂ (GLoc σ J v) (Vl v)) (c : Fam E) : Prop :=
  ∀ v ∉ S, ∀ (w : HeightOneSpectrum (𝓞 E)) (h : w.under (𝓞 F) = v), HasParam σ J L h (π v) (c w)
def HasParamOffFin (ρ : Representation ℂ (GFin σ J) V) (c : Fam E) : Prop :=
  HasParamOff σ J L S (Vl := fun _ => V) (fun v => ρ.comp (embLocFin σ J v)) c
def HasParamOffAd (ρ : Representation ℂ (GAd σ J) V) (c : Fam E) : Prop :=
  HasParamOff σ J L S (Vl := fun _ => V) (fun v => ρ.comp (emb σ J v)) c
def IsParamVecOff (ρ : Representation ℂ (GAd σ J) V) (x : V) (c : Fam E) : Prop :=
  ∀ v ∉ S, ∀ (w : HeightOneSpectrum (𝓞 E)) (h : w.under (𝓞 F) = v),
    IsParamVec σ J L h (ρ.comp (emb σ J v)) x (c w)
def IsParamFun (f : GAd σ J → V) (c : Fam E) : Prop := IsParamVecOff σ J L S (rightReg ℂ _ V) f c
variable (n) in

def IsSysParamOff (c : HeightOneSpectrum (𝓞 E) → List ℤ → ℂ) (B : Fam E) : Prop :=
  ∀ v ∉ S, ∀ (w : HeightOneSpectrum (𝓞 E)) (h : w.under (𝓞 F) = v), IsSysParam σ n h (c w) (B w)
def paramFam (π : ∀ v, Representation ℂ (GLoc σ J v) (Vl v)) : Fam E :=
  fun w => paramOf σ J L (rfl : w.under (𝓞 F) = _) (π _)
def LvRep (π : ∀ v, Representation ℂ (GLoc σ J v) (Vl v)) (m : HeightOneSpectrum (𝓞 E) → ℂˣ)
    (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ := LvTw (paramFam σ J L π) m v s
def LSRep (π : ∀ v, Representation ℂ (GLoc σ J v) (Vl v)) (m : HeightOneSpectrum (𝓞 E) → ℂˣ) (s : ℂ) : ℂ :=
  LSTw S (paramFam σ J L π) m s
variable {σ J L S}
end Global
section Characters
open Formalism.L2.Host (HChar IsUnitAt IsUnifAt atFin unif)
variable (F E) in

def IsHecke (χ : (AF F ⊗[F] E)ˣ →* Circle) : Prop :=
  Continuous χ ∧ ∀ x : Eˣ, χ (Units.map (inclR (F := F) (AF F)).toMonoidHom x) = 1
variable (F) in

def IsHeckeF (χ : (AF F)ˣ →* Circle) : Prop :=
  Continuous χ ∧ ∀ a : Fˣ, χ (Units.map (algebraMap F (AF F)).toMonoidHom a) = 1
variable (F E) in

def ideleMap : (AF F)ˣ →* (AF F ⊗[F] E)ˣ := Units.map (algebraMap (AF F) (AF F ⊗[F] E)).toMonoidHom
variable (F E) in

def IsEta (η : (AF F)ˣ →* Circle) : Prop :=
  Continuous η ∧ (∀ a : Fˣ, η (Units.map (algebraMap F (AF F)).toMonoidHom a) = 1) ∧
    (∀ x : (AF F ⊗[F] E)ˣ, η (Units.map (Algebra.norm (AF F) : AF F ⊗[F] E →* AF F) x) = 1) ∧ η ≠ 1
variable (F E) in

def ResEta (χ : (AF F ⊗[F] E)ˣ →* Circle) (k : ℕ) : Prop :=
  AllSome (IsEta F E) fun η => ∀ a, χ (ideleMap F E a) = η a ^ k
def toHChar (χ : (AF F)ˣ →* Circle) (h : IsHeckeF F χ) : HChar F :=
  ⟨Circle.toUnits.comp χ, Units.continuous_iff.2 ⟨continuous_subtype_val.comp h.1,
    (continuous_subtype_val.comp h.1.inv).congr fun x => Circle.coe_inv (χ x)⟩, fun k => (congrArg Circle.toUnits (h.2 k)).trans (map_one _)⟩
variable (F E) in

def toFinAd : Af F ⊗[F] E →+* FiniteAdeleRing (𝓞 E) E :=
  letI : Algebra F (FiniteAdeleRing (𝓞 E) E) :=
    ((algebraMap E (FiniteAdeleRing (𝓞 E) E)).comp (algebraMap F E)).toAlgebra
  (Algebra.TensorProduct.productMap
    (⟨GlobalTheory.AdeleBaseChange.adMap F E, GlobalTheory.AdeleBaseChange.adMap_algebraMap⟩ : Af F →ₐ[F] FiniteAdeleRing (𝓞 E) E)
    (⟨algebraMap E _, fun _ => rfl⟩ : E →ₐ[F] FiniteAdeleRing (𝓞 E) E)).toRingHom
theorem toFinAd_tmul (a : Af F) (x : E) :
    toFinAd F E (a ⊗ₜ[F] x) = GlobalTheory.AdeleBaseChange.adMap F E a * algebraMap E _ x := rfl
theorem toFinAd_bijective : Function.Bijective (toFinAd F E) := by
  let c := (Algebra.TensorProduct.comm F E (Af F)).toRingEquiv
  have h : ∀ x a, ((toFinAd F E).comp c.toRingHom) (x ⊗ₜ[F] a) =
      algebraMap E _ x * GlobalTheory.AdeleBaseChange.adMap F E a := fun x a => (toFinAd_tmul a x).trans (mul_comm _ _)
  exact (Function.Bijective.of_comp_iff _ c.bijective).1
    ⟨GlobalTheory.AdeleBaseChange.map_injective h, GlobalTheory.AdeleBaseChange.map_surjective h⟩
variable (F E) in

def finAdEquiv : Af F ⊗[F] E ≃+* FiniteAdeleRing (𝓞 E) E := RingEquiv.ofBijective _ toFinAd_bijective
variable (F E) in

def extZero : Af F ⊗[F] E →ₙ+* AF F ⊗[F] E :=
  GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.tensNU (R' := AF F) (LinearMap.inr F (Ainf F) (Af F)) fun _ _ => Prod.ext (mul_zero _).symm rfl
variable (F E) in

def ofFinIdele : (Af F ⊗[F] E)ˣ →* (AF F ⊗[F] E)ˣ :=
  Units.map
    { toFun := fun y => 1 - extZero F E 1 + extZero F E y
      map_one' := sub_add_cancel _ _
      map_mul' := fun a b => by
        have h1 := map_mul (extZero F E) 1 1
        have h2 := map_mul (extZero F E) a 1
        have h3 := map_mul (extZero F E) 1 b
        rw [mul_one] at h1 h2
        rw [one_mul] at h3
        rw [map_mul]
        linear_combination h1 - h2 - h3 }
variable (F) in

def locIdele (w : HeightOneSpectrum (𝓞 E)) : (w.adicCompletion E)ˣ →* (AF F ⊗[F] E)ˣ :=
  (ofFinIdele F E).comp ((Units.map (finAdEquiv F E).symm.toRingHom.toMonoidHom).comp (GlobalTheory.CMVal.single w))
variable (χ ψ : (AF F ⊗[F] E)ˣ →* Circle) (w : HeightOneSpectrum (𝓞 E))
def locChar : (w.adicCompletion E)ˣ →* ℂˣ := Circle.toUnits.comp (χ.comp (locIdele F w))
def UnrAt : Prop := ∀ x, IsUnitAt w x → locChar χ w x = 1
def UnrOff (S : Set (HeightOneSpectrum (𝓞 F))) : Prop := ∀ w ∉ above E S, UnrAt χ w
def val : ℂˣ := locChar χ w (atFin w (unif w))
open Classical in

def charFam : Fam E := fun w => if UnrAt χ w then {val χ w} else 0
def charL (S : Set (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ := LS S (charFam χ) s
variable {χ ψ w}
theorem charFam_of_unrAt (h : UnrAt χ w) : charFam χ w = {val χ w} := if_pos h
end Characters
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
abbrev IsParamFunV {X : Type} [AddCommGroup X] [Module ℂ X] (f : GA D V → X) (c : Fam D.host.E) : Prop :=
  IsParamFun D.sp.cm.sig V.gram (frameLat V) (S : Set _) f c
abbrev HasParamOffV {X : Type} [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ (GA D V) X)
    (c : Fam D.host.E) : Prop :=
  HasParamOffAd D.sp.cm.sig V.gram (frameLat V) (S : Set _) ρ c
variable (D) in

abbrev IsSysParamD (n : ℕ) (c : HeightOneSpectrum (𝓞 D.host.E) → List ℤ → ℂ) (B : Fam D.host.E) : Prop :=
  IsSysParamOff D.sp.cm.sig n (S : Set _) c B
variable (D) in

abbrev LSD (c : Fam D.host.E) (μ : (AE D)ˣ →* Circle) (s : ℂ) : ℂ := LSTw (F := D.host.F) (S : Set _) c (val μ) s
end Record
example (S : Set (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    charL (1 : (AF F ⊗[F] E)ˣ →* Circle) S s = zetaOff (above E S) s := by
  have : charFam (1 : (AF F ⊗[F] E)ˣ →* Circle) = fun _ => {1} :=
    funext fun w => (charFam_of_unrAt (χ := 1) fun _ _ => map_one Circle.toUnits).trans (by simp [val, locChar])
  rw [charL, this, LS, zetaOff]
example (μ : (AF F ⊗[F] E)ˣ →* Circle) : twist (fun w => {val μ w}) (val μ)⁻¹ = fun _ => {1} := by
  funext w; simp [twist]
end GlobalTheory.LFun
end


