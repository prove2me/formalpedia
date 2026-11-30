-- Prove2me | Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:04:51.539164+00:00
-- url     : https://prove2.me/theorems/d363054b-7240-5fa8-9fa1-39c810ce3ac2
-- title:
--   Exists Cell Of Is Subquotient
-- statement:
--   Definitions and structural lemmas for Exists Cell Of Is Subquotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsCellOfIsSubquotient.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b6.hex_f5.Thm_GlobalTheory_SmGL_Model_jac_detRep
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_SmGL_absPow_add
import Theorems.hex_40.hex_54.Thm_GlobalTheory_SmGL_detLevi_apply
import Theorems.hex_f4.hex_24.Thm_GlobalTheory_SmGL_isCuspidal_detRep_one
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_SmGL_leviEmb_mem_normalizer
import Theorems.hex_74.hex_05.Thm_GlobalTheory_SmGL_modExp_fin
import Theorems.hex_85.hex_1f.Thm_GlobalTheory_SmGL_twKer_detRep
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
namespace GlobalTheory
namespace SmGL
section Relative
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α β : Type} [Fintype α] [Fintype β] [LinearOrder β]
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {c : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
  {W : Type} [AddCommGroup W] [Module ℂ W]
def relParab (f : ∀ i, (Σ j, c i j) ≃ m i) : Subgroup (Levi k m) :=
  Subgroup.pi Set.univ fun i => parab k (f i)
def relUnip (f : ∀ i, (Σ j, c i j) ≃ m i) : Subgroup (Levi k m) :=
  Subgroup.pi Set.univ fun i => unipRad k (f i)
def relProj (f : ∀ i, (Σ j, c i j) ≃ m i) : relParab k f →* ∀ i, Levi k (c i) where
  toFun p i := leviProj k (f i) ⟨p.1 i, p.2 i trivial⟩
  map_one' := funext fun i => map_one (leviProj k (f i))
  map_mul' p q := funext fun i =>
    map_mul (leviProj k (f i)) ⟨p.1 i, p.2 i trivial⟩ ⟨q.1 i, q.2 i trivial⟩
def relEmb (f : ∀ i, (Σ j, c i j) ≃ m i) : (∀ i, Levi k (c i)) →* Levi k m :=
  MonoidHom.pi fun i => (leviEmb k (f i)).comp (Pi.evalMonoidHom (fun i => Levi k (c i)) i)
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Fintype α] in

theorem relEmb_mem_normalizer (f : ∀ i, (Σ j, c i j) ≃ m i) (g : ∀ i, Levi k (c i)) :
    relEmb k f g ∈ Subgroup.normalizer (relUnip k f : Set (Levi k m)) :=
  Subgroup.mem_normalizer_iff.2 fun u => forall₂_congr fun i _ =>
    Subgroup.mem_normalizer_iff.1 (leviEmb_mem_normalizer k (f i) (g i)) (u i)
def relDeltaHalf (c : α → β → Type) [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)] :
    (∀ i, Levi k (c i)) →* ℂˣ :=
  ∏ i, (deltaHalf k (c i)).comp (Pi.evalMonoidHom (fun i => Levi k (c i)) i)
def swapBlocks {α β : Type} (c : α → β → Type) [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)] :
    (∀ j, Levi k fun i => c i j) →* ∀ i, Levi k (c i) where
  toFun g i j := g j i
  map_one' := rfl
  map_mul' _ _ := rfl
variable {k}
def relJac (f : ∀ i, (Σ j, c i j) ≃ m i) (ρ : Representation ℂ (Levi k m) W) :
    Representation ℂ (∀ i, Levi k (c i)) (Jacquet ρ (relUnip k f)) :=
  twist (jacquet ρ (relUnip k f) (relEmb k f) (relEmb_mem_normalizer k f)) (relDeltaHalf k c)⁻¹
def relInd (f : ∀ i, (Σ j, c i j) ≃ m i) (ρ : Representation ℂ (∀ i, Levi k (c i)) W) :
    Representation ℂ (Levi k m)
      (smoothPart (ind (relParab k f) ((twist ρ (relDeltaHalf k c)).comp (relProj k f)))) :=
  smInd (relParab k f) ((twist ρ (relDeltaHalf k c)).comp (relProj k f))
def cellFunctor [LinearOrder α] {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
    (f : ∀ i, (Σ j, c i j) ≃ m i) (g : ∀ j, (Σ i, c i j) ≃ m' j)
    (ρ : Representation ℂ (Levi k m) W) :=
  relInd (c := fun j i => c i j) g ((relJac f ρ).comp (swapBlocks k c))
def SizeMatrix {α β : Type} [Fintype α] [Fintype β] (m : α → Type) [∀ i, Fintype (m i)]
    (m' : β → Type) [∀ j, Fintype (m' j)] : Type :=
  {b : α → β → ℕ // (∀ i, ∑ j, b i j = Fintype.card (m i)) ∧ ∀ j, ∑ i, b i j = Fintype.card (m' j)}
end Relative
section Ring
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
abbrev GrothGL : Type 1 := (Σ n : ℕ, IrrCl (GL (Fin n) k)) →₀ ℤ
structure Segment : Type 1 where

  d : ℕ
  d_pos : 0 < d

  start : IrrCl (GL (Fin d) k)
  cusp : ∃ σ : IrrRep (GL (Fin d) k), σ.cl = start ∧ IsCuspidal σ.ρ

  len : ℕ
  len_pos : 0 < len
variable {k} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def clsGL {n : ℕ} (π : Representation ℂ (GL (Fin n) k) V) (h : HasFiniteLength π) : GrothGL k :=
  (cls π h).mapDomain (Sigma.mk n)
def segTerm {d : Type} [Fintype d] [DecidableEq d] (σ : Representation ℂ (GL d k) V) (l : ℕ)
    (a : Fin l) : Representation ℂ (GL d k) V :=
  twist σ (detChar d (absPow k ((a : ℕ) : ℂ)))
def IrrRep.det (n : Type) [Fintype n] [DecidableEq n] (χ : kˣ →* ℂˣ) (h : IsSmoothChar χ) :
    IrrRep (GL n k) :=
  IrrRep.ofChar (detChar n χ) h.detChar
def Segment.ofChar (χ : kˣ →* ℂˣ) (h : IsSmoothChar χ) (l : ℕ) (hl : 0 < l) : Segment k :=
  ⟨1, one_pos, (IrrRep.det (Fin 1) χ h).cl, ⟨_, rfl, isCuspidal_detRep_one h⟩, l, hl⟩
omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in

theorem isSmoothChar_one {G : Type} [Group G] [TopologicalSpace G] : IsSmoothChar (1 : G →* ℂˣ) := by
  unfold IsSmoothChar; simp
variable (k) in

def GrothGL.unit : GrothGL k :=
  Finsupp.single ⟨0, (IrrRep.det (Fin 0) 1 isSmoothChar_one).cl⟩ 1
variable (k) in

def JacquetOfInducedFiltration : Prop :=
  ∀ (α β n : Type) [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β] [Fintype n] [DecidableEq n]
    (m : α → Type) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (m' : β → Type) [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
    (e : (Σ i, m i) ≃ n) (e' : (Σ j, m' j) ≃ n),
    ∃ (N : ℕ) (b : Fin N ≃ SizeMatrix m m'),
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Levi k m) W), IsSmooth ρ →
        ∃ S : Fin (N + 1) → Subrepresentation (jac e' (parInd e ρ)),
          Monotone S ∧ S 0 = ⊥ ∧ S (Fin.last N) = ⊤ ∧
            ∀ (t : Fin N) (f : ∀ i, (Σ j, Fin ((b t).1 i j)) ≃ m i)
              (g : ∀ j, (Σ i, Fin ((b t).1 i j)) ≃ m' j),
              Nonempty ((subQuot (S t.succ) (S t.castSucc)).Equiv (cellFunctor f g ρ))
variable (k) in

def CellSemisimplification : Prop :=
  ∀ (α β : Type) [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (m : α → Type) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (m' : β → Type) [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
    (c : α → β → Type) [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
    (f : ∀ i, (Σ j, c i j) ≃ m i) (g : ∀ j, (Σ i, c i j) ≃ m' j)
    (X : α → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    (ρ : ∀ i, Representation ℂ (GL (m i) k) (X i)),
    (∀ i, IsSmooth (ρ i)) → (∀ i, HasFiniteLength (ρ i)) →
      ∃ T : Finset (∀ i j, IrrCl (GL (c i j) k)),
        (∀ s ∉ T, ∃ i, jhMult (piTensor fun j => (s i j).rep.ρ) (jac (f i) (ρ i)) = 0) ∧
        ∀ τ : IrrRep (Levi k m'),
          jhMult τ.ρ (cellFunctor f g (piTensor ρ)) =
            ∑ s ∈ T, (∏ i, jhMult (piTensor fun j => (s i j).rep.ρ) (jac (f i) (ρ i))) *
              jhMult τ.ρ (piTensor fun j => multiProd (g j) fun i => (s i j).rep.ρ)
variable (k) in

def IsSegmentClass (Z : ∀ Δ : Segment k, IrrCl (GL (Fin (Δ.len * Δ.d)) k)) : Prop :=
  ∀ (Δ : Segment k) (σ : IrrRep (GL (Fin Δ.d) k)), σ.cl = Δ.start →
    ∀ (e : (Σ _ : Fin Δ.len, Fin Δ.d) ≃ Fin (Δ.len * Δ.d)) (π : IrrRep (GL (Fin (Δ.len * Δ.d)) k)),
      (π.cl = Z Δ ↔ ∃ φ : π.ρ.IntertwiningMap (multiProd e (segTerm σ.ρ Δ.len)),
        Function.Injective φ) ∧
      (π.cl = Z Δ ↔ Nonempty ((jac e π.ρ).Equiv (piTensor (segTerm σ.ρ Δ.len))))
variable (k) in

def IsProductIso {A : Type 1} [CommRing A] (Ψ : GrothGL k ≃+ A) : Prop :=
  Ψ (GrothGL.unit k) = 1 ∧
    ∀ (r t : ℕ) (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (π₁ : Representation ℂ (GL (Fin r) k) V) (π₂ : Representation ℂ (GL (Fin t) k) W)
      (h₁ : HasFiniteLength π₁) (h₂ : HasFiniteLength π₂), IsSmooth π₁ → IsSmooth π₂ →
        ∃ h : HasFiniteLength (prod₂ π₁ π₂),
          Ψ (clsGL (prod₂ π₁ π₂) h) = Ψ (clsGL π₁ h₁) * Ψ (clsGL π₂ h₂)
end Ring
end SmGL
namespace Published
def GeometricLemma : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    JacquetOfInducedFiltration k ∧ CellSemisimplification k
def ZelevinskyPolynomialRing : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    ∃ (Z : ∀ Δ : Segment k, IrrCl (GL (Fin (Δ.len * Δ.d)) k))
      (Ψ : GrothGL k ≃+ MvPolynomial (Segment k) ℤ),
      IsSegmentClass k Z ∧ IsProductIso k Ψ ∧
        ∀ Δ, Ψ (Finsupp.single ⟨Δ.len * Δ.d, Z Δ⟩ 1) = MvPolynomial.X Δ
end Published
namespace SmGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
section Geometric
variable {α β n : Type} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β] [Fintype n]
  [DecidableEq n] {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
instance : Finite (SizeMatrix m m') :=
  Finite.of_injective (fun (b : SizeMatrix m m') (i : α) (j : β) =>
    (⟨b.1 i j, Nat.lt_succ_of_le (b.2.1 i ▸
      Finset.single_le_sum (f := b.1 i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩ :
        Fin (Fintype.card (m i) + 1)))
    fun _ _ h => Subtype.ext (funext fun i => funext fun j =>
      congrArg Fin.val (congrFun (congrFun h i) j))
end Geometric
section RingConsequences
variable {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
variable {A : Type 1} [CommRing A] {Ψ : GrothGL k ≃+ A}
end RingConsequences
section Characters
variable {n : Type} [Fintype n] [DecidableEq n] {l : ℕ}
theorem nonempty_jac_det_equiv (e : (Σ _ : Fin l, Fin 1) ≃ n) (χ : kˣ →* ℂˣ) :
    Nonempty ((jac e (detRep n (χ * absPow k (((l : ℂ) - 1) / 2)))).Equiv
      (piTensor (segTerm (detRep (Fin 1) χ) l))) := by
  refine ⟨.mk ((Submodule.quotEquivOfEqBot _ (twKer_detRep e _)).trans
    (PiTensorProduct.constantBaseRingEquiv (Fin l) ℂ).toLinearEquiv.symm) fun g => ?_⟩
  have key : ∀ y, piTensor (segTerm (detRep (Fin 1) χ) l) g y =
      (detLevi e (χ * absPow k (((l : ℂ) - 1) / 2)) g : ℂ) • y := by
    intro y
    induction y using PiTensorProduct.induction_on with
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
    | smul_tprod c x =>
      rw [map_smul, smul_comm, piTensor_tprod, detLevi_apply, Units.coe_prod,
        ← MultilinearMap.map_smul_univ]
      congr 2
      funext i
      rw [modExp_fin _ (fun _ => by simp), mul_assoc, ← absPow_add,
        show ((l : ℂ) - 1) / 2 + -(((l : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) : ℤ) : ℂ) / 2 = ((i : ℕ) : ℂ) by
          push_cast; ring]
      simp [segTerm, detRep, mul_left_comm, mul_assoc]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  rw [key, Model.jac_detRep, map_smul]
theorem IsSegmentClass.ofChar {Z : ∀ Δ : Segment k, IrrCl (GL (Fin (Δ.len * Δ.d)) k)}
    (hZ : IsSegmentClass k Z) {χ : kˣ →* ℂˣ} (hχ : IsSmoothChar χ) (hl : 0 < l) :
    Z (Segment.ofChar χ hχ l hl) = (IrrRep.det (Fin (l * 1)) (χ * absPow k (((l : ℂ) - 1) / 2))
      (hχ.mul (isSmoothChar_of_isUnram (isUnram_absPow k _)))).cl := by
  let e : (Σ _ : Fin l, Fin 1) ≃ Fin (l * 1) := Fintype.equivOfCardEq (by simp)
  have h1 := (hZ (Segment.ofChar χ hχ l hl) (IrrRep.det (Fin 1) χ hχ) rfl e
    (IrrRep.det (Fin (l * 1)) (χ * absPow k (((l : ℂ) - 1) / 2))
      (hχ.mul (isSmoothChar_of_isUnram (isUnram_absPow k _))))).2
  exact (h1.2 (nonempty_jac_det_equiv (l := l) (n := Fin (l * 1)) e χ)).symm
example : Function.Injective fun l : ℕ =>
    Segment.ofChar (1 : kˣ →* ℂˣ) isSmoothChar_one (l + 1) l.succ_pos :=
  fun _ _ h => Nat.succ_injective (congrArg Segment.len h)
example : ∃ b b' : SizeMatrix (fun _ : Fin 2 => Fin 1) (fun _ : Fin 2 => Fin 1), b ≠ b' :=
  ⟨⟨![![1, 0], ![0, 1]], by decide⟩, ⟨![![0, 1], ![1, 0]], by decide⟩, fun h =>
    absurd (congrArg (fun b => b.1 0 0) h) (by decide)⟩
end Characters
end SmGL
end GlobalTheory


