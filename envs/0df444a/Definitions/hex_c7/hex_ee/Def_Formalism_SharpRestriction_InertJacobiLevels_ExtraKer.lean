-- Prove2me | Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
-- name    : Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T09:51:06.744568+00:00
-- url     : https://prove2.me/theorems/c7eeaa0d-b763-5d92-835e-a6679aa2bc13
-- title:
--   Extra Ker
-- statement:
--   Definitions and structural lemmas for Extra Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraKer.lean

import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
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
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain
structure ServedEmb (D : D7) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    [Fact (D.what₂.places.resChar w).Prime] (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) where
  iLL : D.what₂.LL →+* (D.gat u w h).Kf
  iLL_w : ∀ x : D.what₂.LL, (0 : WithTop ℤ) ≤ D.what₂.places.val w x ↔
    iLL x ∈ Set.range (algebraMap (D.gat u w h).O (D.gat u w h).Kf)
  iK : (D.gat u w h).Kf →+* ℂ_[D.what₂.places.resChar w]
  iw : ∀ v : Fin (D.gat u w h).P.nV, D.host.E →+* (D.gat u w h).P.Qq v
  glob : (D.gat u w h).P.Tup → Submodule (𝓞 D.host.E) (Fin ((D.gat u w h).P.m + 1) → D.host.E)
  glob_loc : ∀ L : (D.gat u w h).P.Tup, (D.gat u w h).P.IsLatTup L → ∀ v,
    L v = Submodule.span ((D.gat u w h).P.W v) {y | ∃ x ∈ glob L, y = fun i => iw v (x i)}
theorem exists_lam {K : Type} [Field K] [NumberField K] (e : K →+* ℂ) {C : Type} [Field C] [IsAlgClosed C]
    (f : K →+* C) : ∃ lam : (algebraicClosure ℚ ℂ) →+* C,
      ∀ (x : K) (hx : e x ∈ algebraicClosure ℚ ℂ), f x = lam ⟨e x, hx⟩ := by
  have hmem : ∀ x : K, e x ∈ algebraicClosure ℚ ℂ := fun x => by
    rw [mem_algebraicClosure_iff]
    have h1 : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
    exact h1.algHom e.toRatAlgHom
  let j : K →+* algebraicClosure ℚ ℂ := e.codRestrict (algebraicClosure ℚ ℂ).toSubring hmem
  letI : Algebra K (algebraicClosure ℚ ℂ) := j.toAlgebra
  letI : Algebra K C := f.toAlgebra
  have h0 : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  have : Algebra.IsAlgebraic K (algebraicClosure ℚ ℂ) := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let l : algebraicClosure ℚ ℂ →ₐ[K] C := IsAlgClosed.lift
  refine ⟨l.toRingHom, fun x hx => ?_⟩
  exact (l.commutes x).symm
theorem span_zero_image {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid N] [Module S N]
    (f : M → N) (hf : ∀ x, f x = 0) (A : Set M) : Submodule.span S (f '' A) = ⊥ := by
  rw [Submodule.span_eq_bot]
  rintro _ ⟨x, -, rfl⟩
  exact hf x
theorem hlat_index_isEmpty {K : Type} [Field K] [NumberField K] [StarRing K] (A : HLat K) [Subsingleton A.V] :
    IsEmpty A.ι := ⟨fun i => A.b.ne_zero i (Subsingleton.elim _ _)⟩
section Cmp
variable (D : D7) [∀ u j, Subsingleton ((D.fm u).lat j).V]
  (hM : ∀ u w h, (D.gat u w h).M = ⊥)
  (S : ∀ u w (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    ServedEmb D u w h)
def latCmpZero : LatCmp D where
  embW := fun u w hg =>
    haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    (S u w hg).iLL
  embW_int := fun u w hg =>
    haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    (S u w hg).iLL_w
  cmp := fun _ _ _ => 0
  cmp_smul := fun _ _ _ _ _ => by simp
  cmp_li := fun u _ _ => by
    have := hlat_index_isEmpty ((D.fm u).lat 0)
    exact linearIndependent_empty_type
  cmp_M := fun u w hg => by
    rw [hM u w hg]
    exact span_zero_image (R := ℕ) _ (fun _ => rfl) _
variable {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts) [∀ u, Subsingleton (D.div.Nu u).V]
end Cmp
section Tw
def atTZ {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc) (T : ℕ) (hT : T.Prime) :
    ColumnsAtT R C :=
  haveI : NeZero T := ⟨hT.ne_zero⟩
  haveI : Fact T.Prime := ⟨hT⟩
  { T := T
    T_prime := hT
    vT := Fin R.f
    card_vT := Fintype.card_fin _
    Fv := fun _ => ZMod T
    card_Fv := fun _ => ZMod.card T
    psiT := fun _ => ZMod.stdAddChar
    psiT_ne := fun _ => by
      have := ZMod.isPrimitive_stdAddChar T (one_ne_zero (α := ZMod T))
      rwa [AddChar.mulShift_one] at this
    rhoT := fun _ => 1
    Mu0 := ⊥
    Mu0_fd := inferInstance
    Mu0_stable := fun _ _ => by simp
    duStar := 1
    duStar_pos := one_pos
    Dstar := 1
    Dstar_pos := one_pos
    GamP := 2
    one_lt_gammaP := one_lt_two }
theorem heq_fun_of_chain_eq {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C C' : ColumnChain R ι hc}
    (h : C = C') (j : ℕ) [IsEmpty (C.Y j)] (a : C.cls j → C.Y j → ℂ) (b : C'.cls j → C'.Y j → ℂ) : HEq a b := by
  subst h
  exact heq_of_eq (funext fun _ => funext fun y => isEmptyElim y)
instance formsY_sub {R : Ranks} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (embLL : LL →+* ℂ)
    (Pl : Rows.Places LL) {Tau : Type} [Fintype Tau] (hTau : Fintype.card Tau = R.f)
    {hc : Tau → HCParam R} (C : ColumnChain R Tau hc) [∀ i, IsEmpty (C.Y i)]
    (A : ColumnsAtT R C) (P : PeriodMap R C) (j : ℕ) : Subsingleton ((Examples₂.formsY embLL Pl hTau C A P).lat j).V :=
  inferInstanceAs (Subsingleton (Examples₂.fmZeroHLat LL).V)
def twFormsZero (D : D7) [∀ u μ i, IsEmpty ((D.chTw u μ).Y i)] [∀ u j, Subsingleton ((D.fm u).lat j).V] :
    TwForms D where
  A := fun u μ => atTZ (D.chTw u μ) (D.mem u).A.T (D.mem u).A.T_prime
  A_T := fun _ _ => rfl
  fm := fun u μ => Examples₂.formsY D.what₂.embLL D.what₂.places D.what₂.card_Tau (D.chTw u μ) _ (D.PTw u μ)
  e0 := fun _ _ => LinearEquiv.ofSubsingleton _ _
  twist_preserves_base_lattice := fun _ _ x => by
    rw [Subsingleton.elim x 0, map_zero]
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  embed_mul_block_embedding := fun _ _ _ => funext fun _ => funext fun y => isEmptyElim y
  eMu0 := fun _ _ _ => LinearEquiv.ofSubsingleton _ _
  eMu0_lat := fun _ _ _ x => by
    rw [Subsingleton.elim x 0, map_zero]
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  eMu0_emb := fun u j _ _ => heq_fun_of_chain_eq (D.memberColumns_twistedChain_base u) j _ _
instance twFormsZero_sub (D : D7) [∀ u μ i, IsEmpty ((D.chTw u μ).Y i)] [∀ u j, Subsingleton ((D.fm u).lat j).V]
    (u : D.what₂.Word) (μ : D.what₂.Tup) (j : ℕ) : Subsingleton (((twFormsZero D).fm u μ).lat j).V :=
  inferInstanceAs (Subsingleton (Examples₂.fmZeroHLat D.what₂.LL).V)
end Tw
section Ker
variable (D : D7) (Gt : GatTies D) [∀ u j, Subsingleton ((D.fm u).lat j).V]
  (hM : ∀ u w h, (D.gat u w h).M = ⊥)
  (S : ∀ u w (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    ServedEmb D u w h)
  (Tw : TwForms D) [∀ u μ j, Subsingleton ((Tw.fm u μ).lat j).V]
  (u : D.what₂.Word) (w : D.what₂.places.Pl)
  [hp : Fact (D.what₂.places.resChar w).Prime] (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
  {Fl : Fills (D.gat u w h)} {Lv : Levels Fl} (Ch : Chain Lv)
def kerZero [∀ j, IsEmpty ((D.chTw u (D.what₂.muAt w)).cls (j + 1))]
    [∀ j, IsEmpty (Lv.compS j)] (ht : Fl.t = D.R.t) (hm : Fl.mm = D.R.m)
    (e : (D.gat u w h).comp ≃ (D.chTw u (D.what₂.muAt w)).cls 0)
    (htr : ∀ (c : (D.gat u w h).comp) (L L' : (D.gat u w h).P.Tup), (D.gat u w h).P.IsLatTup L →
      (D.gat u w h).P.IsLatTup L' → ∃ γ : ((D.gat u w h).lev c).Γ, L' = ((D.gat u w h).lev c).smul γ L)
    (hex : ∃ L : (D.gat u w h).P.Tup, (D.gat u w h).P.IsLatTup L) :
    LocalToGlobal₂ D Gt (latCmpZero D hM S) Tw u w h Ch where
  fl_t := ht
  fl_m := hm
  lam := (exists_lam D.what₂.embLL ((S u w h).iK.comp (S u w h).iLL)).choose
  iK := (S u w h).iK
  iLL_lam := (exists_lam D.what₂.embLL ((S u w h).iK.comp (S u w h).iLL)).choose_spec
  iw := fun j => match j with
    | 0 => (S u w h).iw
    | _ + 1 => (S u w h).iw
  glob := fun j => match j with
    | 0 => fun _ L => (S u w h).glob L
    | j + 1 => fun c _ => isEmptyElim (α := Lv.compS j) c
  glob_loc := fun j => match j with
    | 0 => fun _ _ L hL v => (S u w h).glob_loc L hL v
    | j + 1 => fun _ c _ => isEmptyElim (α := Lv.compS j) c
  cls := fun j => match j with
    | 0 => fun c _ => e c
    | j + 1 => fun c _ => isEmptyElim (α := Lv.compS j) c
  cls_iff := fun j => match j with
    | 0 => fun _ c c' L L' hL hL' =>
      ⟨fun hc => ⟨e.injective hc, htr c L L' hL hL'⟩, fun hc => congrArg e hc.1⟩
    | j + 1 => fun _ c _ => isEmptyElim (α := Lv.compS j) c
  cls_surj := fun j => match j with
    | 0 => fun _ x => ⟨e.symm x, hex.choose, hex.choose_spec, e.apply_symm_apply x⟩
    | _ + 1 => fun _ x => isEmptyElim x
  Th := fun _ _ _ => 0
  cmp := fun _ => 0
  cmp_inj := fun _ _ _ _ _ => Subsingleton.elim _ _
  cmp_zero := fun _ => rfl
  cmp_int := (span_zero_image (R := ℕ) _ (fun _ => rfl) _).trans (hM u w h).symm
  cmp_K := fun j _ _ _ _ => funext fun c => isEmptyElim (α := Lv.compS j) c
end Ker
end Formalism.MainNotions.Inhab
end


