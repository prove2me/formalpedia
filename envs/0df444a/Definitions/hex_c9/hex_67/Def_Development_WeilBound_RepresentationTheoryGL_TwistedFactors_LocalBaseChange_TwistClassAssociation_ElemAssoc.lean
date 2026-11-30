-- Prove2me | Definitions.hex_c9.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_TwistClassAssociation_ElemAssoc
-- name    : Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_TwistClassAssociation_ElemAssoc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:13:38.246369+00:00
-- url     : https://prove2.me/theorems/c9677645-a4b7-542d-8c59-3b8dfa6a78c6
-- title:
--   Elem Assoc
-- statement:
--   Definitions and structural lemmas for Elem Assoc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TwistedFactors/LocalBaseChange/TwistClassAssociation/ElemAssoc.lean

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_af.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_91.hex_a4.Thm_PositivityTheory_Rg_Tf_Loc_sigmaGL_val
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open MeasureTheory ValuativeRel PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
namespace PositivityTheory.Lbc
def V1 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul₂ G] [MeasurableInv G]
    (μG : Measure G) [μG.IsMulLeftInvariant] [μG.IsOpenPosMeasure] [SFinite μG]
    (H : Subgroup G), IsClosed (H : Set G) →
    ∀ (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] [μH.IsInvInvariant] [SFinite μH]
      (J : Subgroup G), IsOpen (J : Set G) → IsCompact (J : Set G) →
    ∀ (F : G → ℝ≥0∞), (∀ h ∈ H, ∀ g, F (h * g) = F g) → (∀ g, ∀ j ∈ J, F (g * j) = F g) →
    ∀ R : Set G, (∀ g, ∃ x ∈ R, ∃ h ∈ H, ∃ j ∈ J, g = h * x * j) →
      (∀ x ∈ R, ∀ y ∈ R, (∃ h ∈ H, ∃ j ∈ J, y = h * x * j) → x = y) →
      quotLIntegral μG H μH F = ∑' x : R, F x * μG J / μH {h : H | (x : G)⁻¹ * (h : G) * x ∈ J}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (k) in

def fixT (N : ℕ) (θ : MulAut (GL (Fin N) k)) : Subgroup (Tor k N) :=
  (MonoidHom.eqLocus θ.toMonoidHom (MonoidHom.id _)).comap (Tor k N).subtype
variable (k) in

def orbSet (N : ℕ) (J : Subgroup (GL (Fin N) k)) (θ : MulAut (GL (Fin N) k)) (t δ : GL (Fin N) k) :
    Set (Tor k N ⧸ (fixT k N θ ⊔ J.subgroupOf (Tor k N))) :=
  {q | ∃ s : Tor k N, (s : Tor k N ⧸ (fixT k N θ ⊔ J.subgroupOf (Tor k N))) = q ∧
    ∃ κ ∈ J ⊓ Tor k N, (s : GL (Fin N) k)⁻¹ * δ * θ s = t * κ}
variable (k) in

def V2 : Prop :=
  ∀ (N : ℕ) (J : Subgroup (GL (Fin N) k)) (θ : MulAut (GL (Fin N) k)) (l : ℕ) (t : GL (Fin N) k),
    admitted k N J θ l → GoodT k N J θ l t →
    ∀ [MeasurableSpace (GL (Fin N) k)] [BorelSpace (GL (Fin N) k)]
      [MeasurableMul₂ (GL (Fin N) k)] [MeasurableInv (GL (Fin N) k)]
      (μG : Measure (GL (Fin N) k)) [μG.IsHaarMeasure] [SFinite μG],
    ∀ δ ∈ Tor k N, IncrV k N (tnorm θ l δ) →
    ∀ (μδ : Measure (twCent θ.toMonoidHom δ)) [μδ.IsHaarMeasure],
      twOrbIntegral θ.toMonoidHom μG δ μδ (Set.indicator (dcos J t) 1) =
        ((orbSet k N J θ t δ).encard : ℝ≥0∞) * μG J / μδ {x | (x : GL (Fin N) k) ∈ J}
variable (k) in

def TwistClassVanishing : Prop :=
  ∀ (N : ℕ) (J : Subgroup (GL (Fin N) k)) (θ : MulAut (GL (Fin N) k)) (l : ℕ) (t : GL (Fin N) k),
    admitted k N J θ l → GoodT k N J θ l t →
    ∀ [MeasurableSpace (GL (Fin N) k)] (μG : Measure (GL (Fin N) k)) (δ : GL (Fin N) k)
      (μδ : Measure (twCent θ.toMonoidHom δ)),
      (¬ ∃ g : GL (Fin N) k, ∃ κ ∈ J ⊓ Tor k N, twConj θ.toMonoidHom g δ = t * κ) →
      twOrbIntegral θ.toMonoidHom μG δ μδ (Set.indicator (dcos J t) 1) = 0
def sigmaAut {F E : Type} [Field F] [Field E] [Algebra F E] (n : ℕ) (σ : E ≃ₐ[F] E) :
    MulAut (GL (Fin n) E) where
  toFun := sigmaGL σ
  invFun := sigmaGL σ.symm
  left_inv g := by ext i j; simp [sigmaGL_val]
  right_inv g := by ext i j; simp [sigmaGL_val]
  map_mul' := map_mul _
def ElemAssoc : Prop :=
  ∀ (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [IsGalois F E]
    (σ : E ≃ₐ[F] E), (∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) →
    ∀ (n : ℕ) (J' : Subgroup (GL (Fin n) E)) (J : Subgroup (GL (Fin n) F))
      (t' : GL (Fin n) E) (t : GL (Fin n) F),
      admitted E n J' (sigmaAut n σ) (Module.finrank F E) → admitted F n J 1 1 →
      GoodT E n J' (sigmaAut n σ) (Module.finrank F E) t' → GoodT F n J 1 1 t →
      incl (E := E) t = normGL σ t' →
      (∀ s ∈ Tor F n, s ∈ J ↔ ∃ s' ∈ J' ⊓ Tor E n, incl (E := E) s = normGL σ s') →
    ∀ [MeasurableSpace (GL (Fin n) E)] [BorelSpace (GL (Fin n) E)]
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
      (μE : Measure (GL (Fin n) E)) (μF : Measure (GL (Fin n) F)),
      μE.IsHaarMeasure → μF.IsHaarMeasure →
      (∀ (δ : GL (Fin n) E) (γ : GL (Fin n) F) (h : GL (Fin n) E)
          (μδ : Measure (twCent (sigmaGL σ) δ)) (μγ : Measure (Subgroup.centralizer {γ})),
          IsRegSemisimple γ → normGL σ δ = h * incl γ * h⁻¹ →
          μδ.IsHaarMeasure → μγ.IsHaarMeasure →
          Measure.map (fun x : twCent (sigmaGL σ) δ => h⁻¹ * (x : GL (Fin n) E) * h) μδ =
            Measure.map (fun s : Subgroup.centralizer {γ} => incl (s : GL (Fin n) F)) μγ →
          orbIntegral μF γ μγ (fun g => μE J' / μF J * Set.indicator (dcos J t) 1 g) =
            twOrbIntegral (sigmaGL σ) μE δ μδ (Set.indicator (dcos J' t') 1)) ∧
      (∀ (γ : GL (Fin n) F) (μγ : Measure (Subgroup.centralizer {γ})),
          IsRegSemisimple γ → (¬ ∃ δ : GL (Fin n) E, IsNormOf σ δ γ) → μγ.IsHaarMeasure →
          orbIntegral μF γ μγ (Set.indicator (dcos J t) 1) = 0)
end PositivityTheory.Lbc
end


