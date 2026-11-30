-- Prove2me | Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:36:21.850533+00:00
-- url     : https://prove2.me/theorems/4abf633b-7259-59a2-ba04-2146ca39da13
-- title:
--   Comparison Zero Embedding
-- statement:
--   Definitions and structural lemmas for Comparison Zero Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ComparisonZeroEmbedding.lean

import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_b9.Thm_Formalism_L2_G_Cmp_CmpMaps_inj
import Theorems.hex_be.hex_f2.Thm_Formalism_L2_G_Cmp_chainFirst_cmp_K
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
namespace Formalism.L2.G.Cmp
section Zero
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
def cmpSl : ((D.fm u).lat 0).V →ₛₗ[c.embW u w h] (D.gat u w h).Fn where
  toFun := c.cmp u w h
  map_add' := (c.cmp u w h).map_add
  map_smul' := c.cmp_smul u w h
@[simp] theorem cmpSl_apply (x : ((D.fm u).lat 0).V) : cmpSl c u w h x = c.cmp u w h x := rfl
def cmpZero : ((Tw.fm u (D.what₂.muAt w)).lat 0).V →ₛₗ[c.embW u w h] (D.gat u w h).Fn :=
  (cmpSl c u w h).comp (Tw.e0 u (D.what₂.muAt w)).symm.toLinearMap
theorem comparison_zero_embedding (x : ((D.fm u).lat 0).V) : cmpZero c Tw u w h (Tw.e0 u (D.what₂.muAt w) x) = c.cmp u w h x := by
  simp [cmpZero]
theorem semilinear_apply_mem_span_image_basis {K L V W κ : Type*} [Field K] [Field L] {σ : K →+* L} [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module L W] (B : Module.Basis κ K V) (φ : V →ₛₗ[σ] W) (x : V) :
    φ x ∈ Submodule.span L (Set.range (φ ∘ B)) := by
  have hx : x ∈ Submodule.span K (Set.range B) := by
    rw [B.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]; exact add_mem hy hz
  | smul r y _ hy =>
    rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hy
theorem linearIndependent_semilinear_basis_of_basis {K L V W κ κ' : Type*} [Field K] [Field L] {σ : K →+* L} [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module L W] [Fintype κ] [Fintype κ'] (B : Module.Basis κ K V)
    (B' : Module.Basis κ' K V) (φ : V →ₛₗ[σ] W) (hB : LinearIndependent L (φ ∘ B)) :
    LinearIndependent L (φ ∘ B') := by
  rw [linearIndependent_iff_card_eq_finrank_span] at hB ⊢
  have hs : Submodule.span L (Set.range (φ ∘ B')) = Submodule.span L (Set.range (φ ∘ B)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact semilinear_apply_mem_span_image_basis B φ (B' a)
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact semilinear_apply_mem_span_image_basis B' φ (B a)
  unfold Set.finrank at hB ⊢
  rw [hs, ← hB]
  exact Fintype.card_congr (B'.indexEquiv B)
theorem cmpZero_li : LinearIndependent (D.gat u w h).Kf
    fun a => cmpZero c Tw u w h (((Tw.fm u (D.what₂.muAt w)).lat 0).b a) := by
  have e : (fun a => cmpZero c Tw u w h (((Tw.fm u (D.what₂.muAt w)).lat 0).b a)) =
      cmpSl c u w h ∘ (((Tw.fm u (D.what₂.muAt w)).lat 0).b.map (Tw.e0 u (D.what₂.muAt w)).symm) := by
    funext a
    simp [cmpZero]
  rw [e]
  exact linearIndependent_semilinear_basis_of_basis ((D.fm u).lat 0).b _ (cmpSl c u w h) (c.5 u w h)
theorem cmpZero_image : cmpZero c Tw u w h '' (((Tw.fm u (D.what₂.muAt w)).lat 0).L : Set _) =
    c.cmp u w h '' (((D.fm u).lat 0).L : Set _) := by
  ext y
  constructor
  · rintro ⟨x', hx', rfl⟩
    refine ⟨(Tw.e0 u (D.what₂.muAt w)).symm x', ?_, ?_⟩
    · exact (Tw.5 u (D.what₂.muAt w) _).2 (by simpa using hx')
    · simp [cmpZero]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Tw.e0 u (D.what₂.muAt w) x, (Tw.5 u (D.what₂.muAt w) x).1 hx, comparison_zero_embedding c Tw u w h x⟩
theorem cmpZero_int : Submodule.span (D.gat u w h).O
    (cmpZero c Tw u w h '' (((Tw.fm u (D.what₂.muAt w)).lat 0).L : Set _)) = (D.gat u w h).M := by
  rw [cmpZero_image]
  exact c.cmp_M u w h
end Zero
section Up
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
structure CmpUp where
  cmpS : ∀ j, ((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).V →ₛₗ[c.embW u w h] Lv.Fm (j + 1)
  liS : ∀ j, j + 1 ≤ D.R.m → LinearIndependent (D.gat u w h).Kf
    fun a => cmpS j (((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).b a)
variable {c Tw u w h Lv}
def CmpUp.cmp (S : CmpUp c Tw u w h Lv) :
    (j : ℕ) → ((Tw.fm u (D.what₂.muAt w)).lat j).V →ₛₗ[c.embW u w h] Lv.Fm j
  | 0 => cmpZero c Tw u w h
  | j + 1 => S.cmpS j
def CmpUp.maps (S : CmpUp c Tw u w h Lv) : CmpMaps c Tw u w h Lv where
  cmp := S.cmp
  li := fun j hj => match j, hj with
    | 0, _ => cmpZero_li c Tw u w h
    | j + 1, hj => S.liS j hj
end Up
structure KerData (D : D7) (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    [Fact (D.what₂.places.resChar w).Prime]
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl) where
  fl_t : Fl.t = D.R.t
  fl_m : Fl.mm = D.R.m
  lam : (algebraicClosure ℚ ℂ) →+* ℂ_[D.what₂.places.resChar w]
  iK : (D.gat u w h).Kf →+* ℂ_[D.what₂.places.resChar w]
  iLL_lam : ∀ (x : D.what₂.LL) (hx : D.what₂.embLL x ∈ algebraicClosure ℚ ℂ),
    iK (c.embW u w h x) = lam ⟨D.what₂.embLL x, hx⟩
  iw : ∀ j (v : Fin (Fl.Pj j).nV), D.host.E →+* (Fl.Pj j).Qq v
  glob : ∀ j, Lv.comp j → (Fl.Pj j).Tup → Submodule (𝓞 D.host.E) (Fin ((Fl.Pj j).m + 1) → D.host.E)
  glob_loc : ∀ j, j ≤ D.R.m → ∀ (a : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L → ∀ v,
    L v = Submodule.span ((Fl.Pj j).W v) {y | ∃ x ∈ glob j a L, y = fun i => iw j v (x i)}
  cls : ∀ j, Lv.comp j → (Fl.Pj j).Tup → (D.chTw u (D.what₂.muAt w)).cls j
  cls_iff : ∀ j, j ≤ D.R.m → ∀ (a a' : Lv.comp j) (L L' : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
    (Fl.Pj j).IsLatTup L' →
    (cls j a L = cls j a' L' ↔ a = a' ∧ ∃ γ : (Lv.lev j a).Γ, L' = (Lv.lev j a).smul γ L)
  cls_surj : ∀ j, j ≤ D.R.m → ∀ x : (D.chTw u (D.what₂.muAt w)).cls j, ∃ a L, (Fl.Pj j).IsLatTup L ∧ cls j a L = x
  Th : ∀ j, Lv.comp j × (Fl.Pj j).Tup → Lv.comp (j + 1) × (Fl.Pj (j + 1)).Tup →
    MvPowerSeries (D.what₂.Tau × Fin ((Fl.Pj (j + 1)).m + 1) × Fin ((Fl.Pj j).m + 1)) ℂ_[D.what₂.places.resChar w]
  up : CmpUp c Tw u w h Lv
  intS : ∀ j, j + 1 ≤ D.R.m → Submodule.span (D.gat u w h).O
    (up.cmpS j '' (((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).L : Set ((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).V)) =
      Lv.Int (j + 1)
def kerAtP_of {D : D7} (Gt : GatTies D) {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
    [Fact (D.what₂.places.resChar w).Prime]
    {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
    (K : KerData D c Tw u w h Lv) : LocalToGlobal₂ D Gt c Tw u w h (chainFirst K.up.maps) where
  fl_t := K.fl_t
  fl_m := K.fl_m
  lam := K.lam
  iK := K.iK
  iLL_lam := K.iLL_lam
  iw := K.iw
  glob := K.glob
  glob_loc := K.glob_loc
  cls := K.cls
  cls_iff := K.cls_iff
  cls_surj := K.cls_surj
  Th := K.Th
  cmp := K.up.maps.cmp
  cmp_inj := K.up.maps.inj
  cmp_zero := comparison_zero_embedding c Tw u w h
  cmp_int := cmpZero_int c Tw u w h
  cmp_K := chainFirst_cmp_K K.up.maps
def KerData.ofKer {D : D7} {Gt : GatTies D} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
    [Fact (D.what₂.places.resChar w).Prime]
    {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
    {Ch : Chain Lv} (Kp : LocalToGlobal₂ D Gt c Tw u w h Ch)
    (hli : ∀ j, j + 1 ≤ D.R.m → LinearIndependent (D.gat u w h).Kf
      fun a => Kp.cmp (j + 1) (((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).b a))
    (hI : Kp.CmpIntAll) : KerData D c Tw u w h Lv where
  fl_t := Kp.fl_t
  fl_m := Kp.fl_m
  lam := Kp.lam
  iK := Kp.iK
  iLL_lam := Kp.iLL_lam
  iw := Kp.iw
  glob := Kp.glob
  glob_loc := Kp.glob_loc
  cls := Kp.cls
  cls_iff := Kp.cls_iff
  cls_surj := Kp.cls_surj
  Th := Kp.Th
  up := ⟨fun j => Kp.cmp (j + 1), hli⟩
  intS := fun j hj => hI (j + 1) hj
def withFirst {D : D7} (c : LatCmp D) (Tw : TwForms D) (Y : LatInst D)
    (M : ∀ u w hg, CmpMaps c Tw u w hg (Y.Lv u w hg)) : LatInst D :=
  { Y with Ch := fun u w hg => chainFirst (M u w hg), Vram := vramC c }
def kerAll {D : D7} (hT : GatTies D) (c : LatCmp D) (Tw : TwForms D) (Y : LatInst D)
    (K : ∀ u w (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
      haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
      KerData D c Tw u w h (Y.Lv u w h)) :
    ∀ u w (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
      haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
      LocalToGlobal₂ D hT c Tw u w h ((withFirst c Tw Y fun u w h =>
        haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
        (K u w h).up.maps).Ch u w h) :=
  fun u w h =>
    haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    kerAtP_of hT (K u w h)
end Formalism.L2.G.Cmp
end


