-- Prove2me | Definitions.hex_af.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
-- name    : Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:33:14.723468+00:00
-- url     : https://prove2.me/theorems/affeab9d-10e8-5e26-be7d-466ed5d42f0b
-- title:
--   Coset Map
-- statement:
--   Definitions and structural lemmas for Coset Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TwistedFactors/LocalBaseChange/ElementaryCosets/CosetMap.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
namespace PositivityTheory.Lbc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def ones (N : ℕ) : Fin N → ℕ := fun _ => 1
theorem sum_ones (N : ℕ) : ∑ a, ones N a = N := by simp [ones]
variable (k) in

abbrev torEmb (N : ℕ) : Levi k (Bl (ones N)) →* GL (Fin N) k := leviEmb k (stdBlocks (ones N) (sum_ones N))
variable (k) in

def Tor (N : ℕ) : Subgroup (GL (Fin N) k) := (torEmb k N).range
variable (k) in

def Nup (N : ℕ) : Subgroup (GL (Fin N) k) := unipRad k (stdBlocks (ones N) (sum_ones N))
variable (k) in

def Nlo (N : ℕ) : Subgroup (GL (Fin N) k) := unipRadLower k (stdBlocks (ones N) (sum_ones N))
def tnorm {G : Type} [Group G] (θ : MulAut G) (l : ℕ) (x : G) : G :=
  (List.ofFn fun i : Fin l => (θ ^ (i : ℕ)) x).prod
def dcos {G : Type} [Group G] (J : Subgroup G) (t : G) : Set G :=
  {g | ∃ a ∈ J, ∃ b ∈ J, g = a * t * b}
variable (k) in

def DomT (N : ℕ) (J : Subgroup (GL (Fin N) k)) (x : GL (Fin N) k) : Prop :=
  ∃ s, torEmb k N s = x ∧ IsDominant k N J (ones N) (sum_ones N) s
variable (k) in

def StrDomT (N : ℕ) (J : Subgroup (GL (Fin N) k)) (x : GL (Fin N) k) : Prop :=
  ∃ s, torEmb k N s = x ∧ IsStrictlyDominant k N J (ones N) (sum_ones N) s ∧
    ∀ U : Set (GL (Fin N) k), IsOpen U → (1 : GL (Fin N) k) ∈ U →
      ∃ j : ℕ, ∀ n ∈ KNl k N J (ones N) (sum_ones N), (x ^ j)⁻¹ * n * x ^ j ∈ U
variable (k) in

def admitted (N : ℕ) (J : Subgroup (GL (Fin N) k)) (θ : MulAut (GL (Fin N) k)) (l : ℕ) : Prop :=
  IsOpen (J : Set (GL (Fin N) k)) ∧ IsCompact (J : Set (GL (Fin N) k)) ∧
    HasIwahoriFact k N J (ones N) (sum_ones N) ∧ Continuous θ ∧ 0 < l ∧ θ ^ l = 1 ∧
    J.map θ.toMonoidHom = J ∧ (Nup k N).map θ.toMonoidHom = Nup k N ∧
    (Nlo k N).map θ.toMonoidHom = Nlo k N ∧ (Tor k N).map θ.toMonoidHom = Tor k N
variable (k) in

def GoodT (N : ℕ) (J : Subgroup (GL (Fin N) k)) (θ : MulAut (GL (Fin N) k)) (l : ℕ) (t : GL (Fin N) k) : Prop :=
  t ∈ Tor k N ∧ (∀ i < l, DomT k N J ((θ ^ i) t)) ∧ StrDomT k N J (tnorm θ l t)
variable (k) in

def IncrV (N : ℕ) (x : GL (Fin N) k) : Prop :=
  ∀ i j : Fin N, i < j →
    valuation k ((x : Matrix (Fin N) (Fin N) k) i i) < valuation k ((x : Matrix (Fin N) (Fin N) k) j j)
variable (k) in

def cosetMap (N : ℕ) (J : Subgroup (GL (Fin N) k)) :
    Tor k N ⧸ J.subgroupOf (Tor k N) → GL (Fin N) k ⧸ J :=
  fun c => Quotient.liftOn' c (fun s => ((s : GL (Fin N) k) : GL (Fin N) k ⧸ J)) (fun a b h => by
    apply QuotientGroup.eq.2
    rw [QuotientGroup.leftRel_apply] at h
    exact h)
variable (k) in

def E1 : Prop :=
  ∀ (N : ℕ) (J : Subgroup (GL (Fin N) k)) (θ : MulAut (GL (Fin N) k)) (l : ℕ) (t : GL (Fin N) k),
    admitted k N J θ l → GoodT k N J θ l t →
    ∀ g ∈ dcos J t, ∃ j ∈ J, ∃ κ ∈ J ⊓ Tor k N, g = j⁻¹ * (t * κ) * θ j
variable (k) in

def E2 : Prop :=
  ∀ (N : ℕ) (J : Subgroup (GL (Fin N) k)) (θ : MulAut (GL (Fin N) k)) (l : ℕ) (t : GL (Fin N) k),
    admitted k N J θ l → GoodT k N J θ l t →
    ∀ δ ∈ Tor k N, ∀ x : GL (Fin N) k, x⁻¹ * δ * θ x ∈ dcos J t →
      ∃ (σ : Equiv.Perm (Fin N)) (w : GL (Fin N) k), (w : Matrix (Fin N) (Fin N) k) = σ.permMatrix k ∧
        ∃ s ∈ Tor k N, ∃ j ∈ J, x = w * s * j
variable (k) in

def E3 : Prop :=
  ∀ (N : ℕ) (J : Subgroup (GL (Fin N) k)) (θ : MulAut (GL (Fin N) k)) (l : ℕ) (t : GL (Fin N) k),
    admitted k N J θ l → GoodT k N J θ l t →
    ∀ δ ∈ Tor k N, IncrV k N (tnorm θ l δ) →
      let A : Set (Tor k N ⧸ J.subgroupOf (Tor k N)) :=
        {c | ∃ s : Tor k N, (s : Tor k N ⧸ J.subgroupOf (Tor k N)) = c ∧
          ∃ κ ∈ J ⊓ Tor k N, (s : GL (Fin N) k)⁻¹ * δ * θ s = t * κ}
      let B : Set (GL (Fin N) k ⧸ J) :=
        {q | ∃ x : GL (Fin N) k, (x : GL (Fin N) k ⧸ J) = q ∧ x⁻¹ * δ * θ x ∈ dcos J t}
      Set.BijOn (cosetMap k N J) A B ∧
      (∀ (u : Tor k N) (c : Tor k N ⧸ J.subgroupOf (Tor k N)),
        cosetMap k N J (u • c) = (u : GL (Fin N) k) • cosetMap k N J c) ∧
      ∀ u : Tor k N, θ u = u → (∀ c ∈ A, u • c ∈ A) ∧ ∀ q ∈ B, (u : GL (Fin N) k) • q ∈ B
variable (k) in

def E4 : Prop :=
  ∀ (N m : ℕ) (K : Fin N → Subgroup kˣ), 1 ≤ m → (∀ i, IsOpen (K i : Set kˣ)) →
    (∀ i, ∀ x ∈ K i, valuation k (x : k) = 1) →
    (∀ i (x : kˣ), valuation k ((x : k) - 1) ≤ uniformizer k ^ (2 * m) → x ∈ K i) →
    ∃ J : Subgroup (GL (Fin N) k),
      (∀ g : GL (Fin N) k, g ∈ J ↔
        (∀ i, ∃ x ∈ K i, (g : Matrix (Fin N) (Fin N) k) i i = x) ∧
          ∀ i j, i ≠ j → valuation k ((g : Matrix (Fin N) (Fin N) k) i j) ≤ uniformizer k ^ m) ∧
      IsOpen (J : Set (GL (Fin N) k)) ∧ IsCompact (J : Set (GL (Fin N) k)) ∧
      HasIwahoriFact k N J (ones N) (sum_ones N) ∧
      (∀ s : Levi k (Bl (ones N)), torEmb k N s ∈ J ↔
        ∀ i, ∃ x ∈ K i, ((torEmb k N s : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i i = x) ∧
      (∀ σ : k ≃+* k, (∀ x, valuation k (σ x) = valuation k x) →
        (∀ i (x : kˣ), x ∈ K i ↔ Units.map σ.toMonoidHom x ∈ K i) →
        ∀ g ∈ J, Matrix.GeneralLinearGroup.map σ.toRingHom g ∈ J) ∧
      ∀ s : Levi k (Bl (ones N)), IncrV k N (torEmb k N s) →
        DomT k N J (torEmb k N s) ∧ StrDomT k N J (torEmb k N s)
end PositivityTheory.Lbc
end


