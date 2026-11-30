-- Prove2me | Definitions.hex_84.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_HasTypeVecIff
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_HasTypeVecIff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:09:19.71726+00:00
-- url     : https://prove2.me/theorems/84d6c153-36ed-56f6-a65b-ef35ce63dfe5
-- title:
--   Has Type Vec Iff
-- statement:
--   Definitions and structural lemmas for Has Type Vec Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/HasTypeVecIff.lean

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_08.hex_da.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_GIface
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
namespace UpperTheory.Gal.TypesAndIwahori
section Defs
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n] {V : Type} [AddCommGroup V] [Module ℂ V]
def leviChar {R : Type} [CommRing R] (m : α → Type) [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
    (θ : α → Rˣ →* ℂˣ) : Levi R m →* ℂˣ :=
  ∏ a, (detChar (m a) (θ a)).comp (Pi.evalMonoidHom (fun a => GL (m a) R) a)
def typeChar (e : (Σ a, m a) ≃ n) (θ : α → 𝓀[k]ˣ →* ℂˣ) : parahoric k e →* ℂˣ :=
  (leviChar m θ).comp (parahoricProj k e)
def typeSp (π : Representation ℂ (GL n k) V) (e : (Σ a, m a) ≃ n) (θ : α → 𝓀[k]ˣ →* ℂˣ) : Submodule ℂ V where
  carrier := {v | ∀ g : parahoric k e, π g v = (typeChar e θ g : ℂ) • v}
  add_mem' := fun {a b} ha hb g => by rw [map_add, ha g, hb g, smul_add]
  zero_mem' := fun g => by simp
  smul_mem' := fun c v hv g => by rw [map_smul, hv g, smul_comm]
def HasTypeVec (π : Representation ℂ (GL n k) V) (e : (Σ a, m a) ≃ n) (θ : α → 𝓀[k]ˣ →* ℂˣ) : Prop :=
  ∃ v : V, v ≠ 0 ∧ ∀ g : parahoric k e, π g v = (typeChar e θ g : ℂ) • v
variable (k) in

def blockDet (e : (Σ a, m a) ≃ n) : parahoric k e →* (α → 𝓀[k]ˣ) :=
  MonoidHom.pi fun a => GeneralLinearGroup.det.comp
    ((Pi.evalMonoidHom (fun a => GL (m a) 𝓀[k]) a).comp (parahoricProj k e))
variable (k) in

def typeKer (e : (Σ a, m a) ≃ n) : Subgroup (GL n k) := (blockDet k e).ker.map (parahoric k e).subtype
abbrev iwBlocks (N : ℕ) : (Σ _ : Fin N, Fin 1) ≃ Fin N := stdBlocks (fun _ : Fin N => 1) (by simp)
abbrev blockOf {s N : ℕ} (d : Fin s → ℕ) (hd : ∑ a, d a = N) (i : Fin N) : Fin s := ((stdBlocks d hd).symm i).1
def HasTameSupp {N : ℕ} (π : Representation ℂ (GL (Fin N) k) V) (ω : Fin N → 𝓀[k]ˣ →* ℂˣ) : Prop :=
  ∃ μ : Fin N → kˣ →* ℂˣ, (∀ i, IsTameLift (μ i) (ω i)) ∧
    IsCuspSupport π (fun _ : Fin N => 1) (fun i => detRep (Fin 1) (μ i))
def IsTameSphProd {N s : ℕ} (π : Representation ℂ (GL (Fin N) k) V) (d : Fin s → ℕ) (hd : ∑ a, d a = N)
    (θ : Fin s → 𝓀[k]ˣ →* ℂˣ) : Prop :=
  ∃ η : Fin s → kˣ →* ℂˣ, (∀ a, IsSmoothChar (η a) ∧ IsTameLift (η a) (θ a)) ∧ UpperTheory.TNZ.IsTwSphProd π d hd η
end Defs
def IwIff : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → π.IsIrreducible →
    ∀ ω : Fin N → 𝓀[k]ˣ →* ℂˣ, HasTypeVec π (iwBlocks N) ω ↔ HasTameSupp π ω
def IwEntries : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ),
    parahoric k (iwBlocks N) = iwahori k (Fin N) ∧ typeKer k (iwBlocks N) = proRad k (iwBlocks N) ∧
    ∀ g : parahoric k (iwBlocks N), ∃ u : Fin N → 𝒪[k]ˣ,
      (∀ i, ((g : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i i = algebraMap 𝒪[k] k (u i)) ∧
      ∀ i, blockDet k (iwBlocks N) g i = unitRes k (u i)
def SuppOfType : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (N s : ℕ) (d : Fin s → ℕ) (hd : ∑ a, d a = N) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → π.IsIrreducible →
    ∀ θ : Fin s → 𝓀[k]ˣ →* ℂˣ, HasTypeVec π (stdBlocks d hd) θ → HasTameSupp π fun i => θ (blockOf d hd i)
def TypeOfSph : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (N s : ℕ) (d : Fin s → ℕ) (hd : ∑ a, d a = N) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (θ : Fin s → 𝓀[k]ˣ →* ℂˣ),
    IsTameSphProd π d hd θ → HasTypeVec π (stdBlocks d hd) θ
def TopA : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (a r s : ℕ) (t : Fin s → ℕ) (ht : ∑ j, t j = a) (hd : ∑ j, Fin.append t (fun _ : Fin r => 1) j = a + r)
    (χ : Fin s → 𝓀[k]ˣ →* ℂˣ) (ω : Fin r → 𝓀[k]ˣ →* ℂˣ)
    (X Y V : Type) [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
    (A : Representation ℂ (GL (Fin a) k) X) (B : Representation ℂ (GL (Fin r) k) Y)
    (π : Representation ℂ (GL (Fin (a + r)) k) V),
    IsTameSphProd A t ht χ → HasTameSupp B ω → Nonempty (π.Equiv (prod₂ A B)) →
    HasTypeVec π (stdBlocks (Fin.append t fun _ : Fin r => 1) hd) (Fin.append χ ω)
def TopB : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (N s : ℕ) (d : Fin s → ℕ) (hd : ∑ a, d a = N), (∀ a, 0 < d a) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → π.IsIrreducible →
    ∀ θ : Fin s → 𝓀[k]ˣ →* ℂˣ, Function.Injective θ → HasTypeVec π (stdBlocks d hd) θ → IsTameSphProd π d hd θ
def TameSuppUnique : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (ω ω' : Fin N → 𝓀[k]ˣ →* ℂˣ), HasTameSupp π ω → HasTameSupp π ω' →
    Finset.univ.val.map ω = Finset.univ.val.map ω'
def TypeSpan : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (N s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin N) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), fixed π (typeKer k e) = ⨆ θ : Fin s → 𝓀[k]ˣ →* ℂˣ, typeSp π e θ
def TopC : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (N s s' : ℕ) (d : Fin s → ℕ) (hd : ∑ a, d a = N) (d' : Fin s' → ℕ) (hd' : ∑ a, d' a = N)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → π.IsIrreducible →
    ∀ (θ : Fin s → 𝓀[k]ˣ →* ℂˣ) (θ' : Fin s' → 𝓀[k]ˣ →* ℂˣ),
    HasTypeVec π (stdBlocks d hd) θ → HasTypeVec π (stdBlocks d' hd') θ' →
    (∑ a, Multiset.replicate (d a) (θ a)) = ∑ a, Multiset.replicate (d' a) (θ' a)
end UpperTheory.Gal.TypesAndIwahori


