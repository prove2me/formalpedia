-- Prove2me | Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodFormsSpanInduced
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodFormsSpanInduced
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:06:43.556316+00:00
-- url     : https://prove2.me/theorems/0d3b55e7-b8d6-5399-ac62-b24bb3bd77af
-- title:
--   Good Forms Span Induced
-- statement:
--   Definitions and structural lemmas for Good Forms Span Induced, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GoodFormsSpanInduced.lean

import Mathlib
import Definitions.hex_d5.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_BaseEmbeddingInclusion
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.GoodFormsSpanInduced
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH
  Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Alg
variable {K LL : Type} [Field K] [Field LL] [Algebra K LL] {C : Type} [AddCommGroup C] [Module K C]
  {G : Type} [Group G]
def chiL (LL : Type) [Field LL] [Algebra K LL] (chi : G →* Kˣ) : G →* LLˣ :=
  (Units.map (algebraMap K LL).toMonoidHom).comp chi
end Alg
section Alg2
variable {K LL : Type} [Field K] [Field LL] [NumberField LL] [Algebra K LL] {C : Type} [AddCommGroup C] [Module K C]
  {G : Type} [Group G]
def algType (ρ : G →* (C →ₗ[K] C)) (chi : G →* Kˣ) (H : Subgroup G) (lam : H →* LLˣ) : Submodule LL (LL ⊗[K] C) :=
  ⨅ p : H, LinearMap.eqLocus (rhoOf LL ρ p) (((chiL LL chi p * lam p : LLˣ) : LL) • LinearMap.id)
def algProj [Fintype G] (ρ : G →* (C →ₗ[K] C)) (chi : G →* Kˣ) (e : MonoidAlgebra LL G) :
    LL ⊗[K] C →ₗ[LL] LL ⊗[K] C :=
  ∑ g, (e.coeff g * (((chiL LL chi g)⁻¹ : LLˣ) : LL)) • rhoOf LL ρ g
def algGood [Fintype G] (ρ : G →* (C →ₗ[K] C)) (chi : G →* Kˣ) (H : Subgroup G) (lam : H →* LLˣ)
    (e : MonoidAlgebra LL G) : Submodule LL (LL ⊗[K] C) :=
  algType ρ chi H lam ⊓ LinearMap.range (algProj ρ chi e)
end Alg2
section Cx
variable {D : D7}
def levelAt {LL : Type} [Field LL] {Pg : Finset (Formalism.L2.DIV.Pl D.host.E)} {r : ℕ} (σ : LL →+* ℂ)
    (P : Formalism.L2.DIV.LevelP Pg r LL) : Formalism.L2.DIV.LevelP Pg r ℂ :=
  ⟨P.H, (Units.map σ.toMonoidHom).comp P.chi⟩
def datW (V : HSp D) {r : ℕ} (hr : V.rank = r) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)) (P : Formalism.L2.DIV.LevelP Pg r ℂ) :
    Formalism.L2.DIV.LevDat D.host.E ℂ V.rank :=
  Lev.datY V.rank r 1 0 hr.ge Pg ∅ P (fun _ _ => 1) (fun _ => 1) Lev.Frm.A
def frameOn (V : HSp D) {r : ℕ} (hr : V.rank = r) (β : GL (Fin r) (Lev.EAf D)) : GL (Fin V.rank) (Lev.EAf D) :=
  Units.map (Matrix.reindexRingEquiv (Lev.EAf D) (finCongr hr.symm)).toMonoidHom β
def IsLift (V : HSp D) {r : ℕ} (hr : V.rank = r) (β : GL (Fin r) (Lev.EAf D)) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E))
    (g : Formalism.L2.DIV.G0 Pg r) (κ : GA D V) : Prop :=
  Lev.IsLevelLift V (frameOn V hr β) (datW V hr Pg (Formalism.L2.DIV.LevelP.triv Pg r ℂ)) g κ
variable {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank}
theorem actG0_add (g : Formalism.L2.DIV.G0 L.Pg L.r) (F F' : GA D V → ℂ) (h : GA D V) :
    Lev.actG0 V β L g (F + F') h = Lev.actG0 V β L g F h + Lev.actG0 V β L g F' h := by
  unfold Lev.actG0; split_ifs <;> simp [mul_add]
theorem actG0_smul (g : Formalism.L2.DIV.G0 L.Pg L.r) (a : ℂ) (F : GA D V → ℂ) (h : GA D V) :
    Lev.actG0 V β L g (a • F) h = a * Lev.actG0 V β L g F h := by
  unfold Lev.actG0
  split_ifs
  · exact mul_left_comm _ _ _
  · exact (mul_zero a).symm
variable (V β L)
def typeGood (e : Formalism.L2.DIV.G0 L.Pg L.r →₀ ℂ) : Submodule ℂ (GA D V → ℂ) where
  carrier := {F | Lev.HasType V β L F ∧ Lev.eAct V β L e F = F}
  zero_mem' := ⟨fun κ _ h => by simp, by
    funext h
    have := fun g => actG0_smul (β := β) (L := L) g 0 0 h
    simp only [zero_smul, zero_mul] at this
    simp [Lev.eAct, Finsupp.sum, this]⟩
  add_mem' := by
    rintro F F' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun κ hκ h => by simp [h1 κ hκ h, h1' κ hκ h, mul_add], ?_⟩
    funext h
    have a := congrFun h2 h
    have b := congrFun h2' h
    simp only [Lev.eAct, Finsupp.sum] at a b ⊢
    simp only [actG0_add, mul_add, Finset.sum_add_distrib, Pi.add_apply, a, b]
  smul_mem' := by
    rintro a F ⟨h1, h2⟩
    refine ⟨fun κ hκ h => by simp [h1 κ hκ h, mul_left_comm], ?_⟩
    funext h
    have b := congrFun h2 h
    simp only [Lev.eAct, Finsupp.sum] at b ⊢
    simp only [actG0_smul, Pi.smul_apply, smul_eq_mul]
    rw [← b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
end Cx
section At
variable {D : D7} {K LL : Type} [Field K] [Field LL] [NumberField LL] [Algebra K LL]
  {C : Type} [AddCommGroup C] [Module K C] {r : ℕ} {Comp : Type}
  (σ : LL →+* ℂ) (V : HSp D) (hr : V.rank = r) {X : Comp → Data D.host.E r} (la : ∀ c, Wt (X c).Ψ r)
  (rd : C →ₛₗ[σ.comp (algebraMap K LL)] FDSec X) (dict : GA D V → Σ c, Frame (X c).Ψ r) (mu : GA D V → ℂ)
  (β : GL (Fin r) (Lev.EAf D)) {Pg : Finset (Formalism.L2.DIV.Pl D.host.E)}
def readFn : LL ⊗[K] C →ₛₗ[σ] (GA D V → ℂ) := extJ σ ((adel V dict mu).comp rd)
def cxGood (P : Formalism.L2.DIV.LevelP Pg r LL) (e : MonoidAlgebra LL (Formalism.L2.DIV.G0 Pg r)) : Submodule ℂ (GA D V → ℂ) :=
  (holSub X la).map (adel V dict mu) ⊓
    typeGood V (frameOn V hr β) (datW V hr Pg (levelAt σ P)) (Finsupp.mapRange σ (map_zero σ) e.coeff)
variable [Fintype (Formalism.L2.DIV.G0 Pg r)] (ρ : Formalism.L2.DIV.G0 Pg r →* (C →ₗ[K] C)) (chi : Formalism.L2.DIV.G0 Pg r →* Kˣ)
def LevSpanAt (P : Formalism.L2.DIV.LevelP Pg r LL) (e : MonoidAlgebra LL (Formalism.L2.DIV.G0 Pg r)) : Prop :=
  Submodule.span ℂ (readFn σ V rd dict mu '' (algGood ρ chi P.conj.H P.conj.chi e : Set (LL ⊗[K] C))) =
    cxGood σ V hr la dict mu β P e
def LevelSpanInL2Quotient (h : JMemL2 V (σ.comp (algebraMap K LL)) rd dict mu) (P : Formalism.L2.DIV.LevelP Pg r LL)
    (e : MonoidAlgebra LL (Formalism.L2.DIV.G0 Pg r)) : Prop :=
  Submodule.span ℂ (extJ σ (uniformisationL2 V (σ.comp (algebraMap K LL)) rd dict mu h) ''
      (algGood ρ chi P.conj.H P.conj.chi e : Set (LL ⊗[K] C))) =
    Submodule.span ℂ {F | ∃ φ ∈ cxGood σ V hr la dict mu β P e, ∃ hφ : MemLp (onQ V φ) 2 (muQ1 V), F = hφ.toLp _}
end At
section Closed
variable {D : D7} (T : CoreJ D) (j : ℕ) (hr : ∀ σ, GoodEmb T.Q.c σ → (T.V j σ).rank = D.R.r)
  (β : GL (Fin D.R.r) (Lev.EAf D)) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E))
def IsVertex : Prop :=
  (∃ pb : Fin 2 → 𝓞 D.host.E, Lev.IsTypePlaces D.host.g pb Pg ∧ T.Q.l.Mb = Ideal.span {pb 0 * pb 1}) ∧
    ∀ σ (hσ : GoodEmb T.Q.c σ),
      ∃ Λ, Lev.IsBaseFrame (T.V j σ) (frameOn (T.V j σ) (hr σ hσ) β) Λ 1
def Induces (gM : (T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La) (κ : GA D (T.V j T.σ₀)) : Prop :=
  let ι := LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast (hr _ T.good_σ₀)) ∘ₗ T.iota j
  ∀ a ∈ T.Q.l.Mb.map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) • (⊤ : Submodule (𝓞 D.host.E) (T.Q.Dw j).La),
    ∃ w ∈ latGHat (T.V j T.σ₀) 1,
      finVec (T.V j T.σ₀) (ι (gM a)) - (finHom (T.V j T.σ₀) κ).1.mulVec (finVec (T.V j T.σ₀) (ι a)) = (T.Q.l.M : ℕ) • w
def IsGeomAct {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ}
    (ρ : Formalism.L2.DIV.G0 Pg D.R.r →* (T.cuspA j a n →ₗ[T.Q.c.F] T.cuspA j a n)) : Prop :=
  ∀ g, ∃ gM : (T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La,
    (∀ κ, IsLift (T.V j T.σ₀) (hr _ T.good_σ₀) β Pg g κ → Induces T j hr gM κ) ∧
    ∀ (p : TRing T.Q.c.F) (y : FrPt (T.Q.Xo j) T.Q.c p.R), ∃ y' : FrPt (T.Q.Xo j) T.Q.c p.R,
      levR (gM, LinearMap.id) y y' ∧ ∀ f : T.cuspA j a n, (ρ g f : T.R j) p y = (f : T.R j) p y'
def IsTwistChar (chi : Formalism.L2.DIV.G0 Pg D.R.r →* (T.Q.c.F)ˣ) : Prop :=
  ∀ g κ, IsLift (T.V j T.σ₀) (hr _ T.good_σ₀) β Pg g κ → T.σ₀ ((chi g : (T.Q.c.F)ˣ) : T.Q.c.F) * T.mu j T.σ₀ κ = 1
def IsFramePin {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ}
    (ρ : Formalism.L2.DIV.G0 Pg D.R.r →* (T.cuspA j a n →ₗ[T.Q.c.F] T.cuspA j a n))
    (chi : Formalism.L2.DIV.G0 Pg D.R.r →* (T.Q.c.F)ˣ) (σ : T.Q.c.F →+* ℂ) (hσ : GoodEmb T.Q.c σ) : Prop :=
  ∃ ℓ : Formalism.L2.DIV.G0 Pg D.R.r → GA D (T.V j σ), (∀ g, IsLift (T.V j σ) (hr σ hσ) β Pg g (ℓ g)) ∧
    CEquiv (T.V j σ) σ (rdC (T.U j) σ a n) (T.dict j σ) (T.mu j σ) (T.cE j σ) ρ chi ℓ
end Closed
def GoodFormsSpan : Prop :=
  ∀ (D : D7) (T : CoreJ D), LawsJ T → ∀ (hK : DV.KapDef D) (hn : Even D.R.nV) (j : ℕ), InR D j →
    ∀ (hr : ∀ σ, GoodEmb T.Q.c σ → (T.V j σ).rank = D.R.r) (β : GL (Fin D.R.r) (Lev.EAf D))
      (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)) [Fintype (Formalism.L2.DIV.G0 Pg D.R.r)], IsVertex T j hr β Pg →
    let w := DIV.Cons.kaWt D hK hn j
    ∀ (ρ : Formalism.L2.DIV.G0 Pg D.R.r →* (T.cuspA j (wtA w) w.n →ₗ[T.Q.c.F] T.cuspA j (wtA w) w.n))
      (chi : Formalism.L2.DIV.G0 Pg D.R.r →* (T.Q.c.F)ˣ), IsGeomAct T j hr β Pg ρ → IsTwistChar T j hr β Pg chi →
    ∀ (LL : Type) [Field LL] [NumberField LL] [Algebra T.Q.c.F LL] (σ : LL →+* ℂ)
      (hσ : GoodEmb T.Q.c (σ.comp (algebraMap T.Q.c.F LL))), IsFramePin T j hr β Pg ρ chi _ hσ →
    ∀ (P : Formalism.L2.DIV.LevelP Pg D.R.r LL) (e : MonoidAlgebra LL (Formalism.L2.DIV.G0 Pg D.R.r)),
      IsIdempotentElem e → (∀ x, Commute x e) →
      LevSpanAt σ (T.V j _) (hr _ hσ) (laU (T.U j _) (wtA w) w.n) (rdC (T.U j) _ (wtA w) w.n) (T.dict j _)
        (muPin (T.V j _) (T.dict j _) (T.mu j _) (T.cE j _)) β ρ chi P e
example {E : Type} [Field E] [NumberField E] (Pg : Finset (Formalism.L2.DIV.Pl E)) (r : ℕ) : Finite (Formalism.L2.DIV.G0 Pg r) := by
  haveI : ∀ PP : Formalism.L2.DIV.Pl E, Finite (Formalism.L2.DIV.kP PP) := fun PP =>
    Ideal.finiteQuotientOfFreeOfNeBot PP.asIdeal PP.ne_bot
  infer_instance
example {D : D7} {LL : Type} [Field LL] (V : HSp D) {r : ℕ} (hr : V.rank = r) {Pg : Finset (Formalism.L2.DIV.Pl D.host.E)}
    (σ : LL →+* ℂ) (P : Formalism.L2.DIV.LevelP Pg r LL) : (datW V hr Pg (levelAt σ P)).P = levelAt σ P.conj := by
  show (levelAt σ P).conj = _
  unfold levelAt Formalism.L2.DIV.LevelP.conj
  congr 1
example {K LL : Type} [Field K] [Field LL] [NumberField LL] [Algebra K LL] {C : Type} [AddCommGroup C] [Module K C]
    {G : Type} [Group G] [Fintype G] (ρ : G →* (C →ₗ[K] C)) (chi : G →* Kˣ) :
    algGood (LL := LL) ρ chi ⊥ 1 1 = ⊤ := by
  classical
  have h1 : algProj (LL := LL) ρ chi 1 = LinearMap.id := by
    unfold algProj
    rw [Finset.sum_eq_single 1]
    · simp [MonoidAlgebra.one_def, Module.End.one_eq_id]
    · intro g _ hg
      simp [MonoidAlgebra.one_def, Finsupp.single_apply, hg.symm]
    · simp
  have h2 : algType (LL := LL) ρ chi ⊥ 1 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    simp only [algType, Submodule.mem_iInf, LinearMap.mem_eqLocus]
    rintro ⟨p, hp⟩
    obtain rfl := Subgroup.mem_bot.1 hp
    simp
  simp [algGood, h1, h2]
end GlobalTheory.IndefiniteRowSideFullHecke.GoodFormsSpanInduced


