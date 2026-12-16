-- Prove2me | Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:09:38.65528+00:00
-- url     : https://prove2.me/theorems/f5ef2a41-27b2-59e2-a51e-550745454bd8
-- title:
--   Chart Comparison
-- statement:
--   Definitions and structural lemmas for Chart Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison.lean

import Definitions.hex_f6.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_KerLabelsMu
import Definitions.hex_c1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpJMemSpan
import Definitions.hex_12.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_IntAtJIffN
import Definitions.hex_8b.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_HtupWLeHtupJ
import Definitions.hex_91.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_TwPinned
import Theorems.hex_cb.hex_62.Thm_Formalism_BasicNotions_D7_val_nonneg_iff
import Theorems.hex_1a.hex_9e.Thm_Formalism_CountingSumsFrames_RoomIProof_core
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_41.hex_2a.Thm_Formalism_GM_GammaExpansion_IsPD_add
import Theorems.hex_d1.hex_a5.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_add
import Theorems.hex_6c.hex_4d.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_zero
import Theorems.hex_84.hex_2e.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_add
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_3c.hex_3a.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_zero
import Theorems.hex_da.hex_ae.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_add
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_c3.hex_73.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_up
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_3f.hex_f2.Thm_Formalism_L2_G_Cmp_CmpHypR_hyp
import Theorems.hex_fd.hex_c0.Thm_Formalism_L2_G_Cmp_Fib_cls_iff
import Theorems.hex_53.hex_f2.Thm_Formalism_L2_G_Cmp_Fib_cls_surj
import Theorems.hex_c7.hex_db.Thm_Formalism_L2_G_Cmp_cmp_inj
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting
import Theorems.hex_68.hex_fc.Thm_Formalism_L2_G_val_nonneg_iff
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_0b.hex_2c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_add
import Theorems.hex_2d.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_zero
import Theorems.hex_b3.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_core
import Theorems.hex_06.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_core
import Theorems.hex_cc.hex_2b.Thm_Formalism_MainNotions_G_CmpJ_CmpUpMu_cmp_zero
import Theorems.hex_24.hex_b2.Thm_Formalism_MainNotions_G_CmpJ_StepIn_cmpJL_apply
import Theorems.hex_62.hex_b0.Thm_Formalism_MainNotions_G_CmpJ_StepIn_cmpJ_inj
import Theorems.hex_db.hex_19.Thm_Formalism_MainNotions_G_CmpJ_StepIn_cmpJ_lat
import Theorems.hex_ca.hex_d0.Thm_Formalism_MainNotions_G_CmpJ_StepIn_cmpJ_rat
import Theorems.hex_c7.hex_b7.Thm_Formalism_MainNotions_G_CmpJ_StepIn_desc
import Theorems.hex_77.hex_e4.Thm_Formalism_MainNotions_G_CmpJ_StepIn_surj_of_card
import Theorems.hex_79.hex_8e.Thm_Formalism_MainNotions_G_CmpJ_StepIn_valIntJ_of
import Theorems.hex_e2.hex_53.Thm_Formalism_MainNotions_G_CmpJ_StepsMu_cmp_int
import Theorems.hex_c1.hex_c2.Thm_Formalism_MainNotions_G_CmpJ_mfin_of
import Theorems.hex_9e.hex_cf.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_add
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_77.hex_68.Thm_Formalism_MainNotions_G_Inhab_gatHasPlaces_of_ties
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_7c.hex_e3.Thm_Formalism_MainNotions_G_cmp_inj
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_5d.hex_c3.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_add
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_f1.hex_2a.Thm_Formalism_MainNotions_LemmaBAlt_HomD_add
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_4a.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_zero
import Theorems.hex_ee.hex_b8.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_add
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_61.hex_ce.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_zero
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_12.hex_49.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_add
import Theorems.hex_12.hex_ef.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_zero
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_17.hex_5c.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_add
import Theorems.hex_c1.hex_8e.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_zero
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_29.hex_64.Thm_PI_SzEatI_W_core
import Theorems.hex_0a.hex_08.Thm_PI_WADVR_Sm_add
import Theorems.hex_b2.hex_15.Thm_PI_WADVR_Sm_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField
theorem locW_map {LL : Type} [Field LL] [NumberField LL] (Pl : Rows.Places LL) (w : Pl.Pl) {V V' : Type} [AddCommGroup V] [Module LL V]
    [Module (𝓞 LL) V] [AddCommGroup V'] [Module LL V'] [Module (𝓞 LL) V'] (ε : V →ₗ[LL] V') (L : Submodule (𝓞 LL) V)
    (L' : Submodule (𝓞 LL) V') (h : ∀ x, x ∈ L → ε x ∈ L') (x : V) (hx : x ∈ Formalism.BasicNotions.locW Pl w L) :
    ε x ∈ Formalism.BasicNotions.locW Pl w L' := by
  unfold Formalism.BasicNotions.locW at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (h y hy)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul a y _ h1 =>
    rw [Subring.smul_def, map_smul, ← Subring.smul_def]
    exact Submodule.smul_mem _ _ h1
theorem locW_equiv {LL : Type} [Field LL] [NumberField LL] (Pl : Rows.Places LL) (w : Pl.Pl) {V V' : Type} [AddCommGroup V] [Module LL V]
    [Module (𝓞 LL) V] [AddCommGroup V'] [Module LL V'] [Module (𝓞 LL) V'] (ε : V ≃ₗ[LL] V') (L : Submodule (𝓞 LL) V)
    (L' : Submodule (𝓞 LL) V') (h : ∀ x, x ∈ L ↔ ε x ∈ L') (y : V') :
    ε.symm y ∈ Formalism.BasicNotions.locW Pl w L ↔ y ∈ Formalism.BasicNotions.locW Pl w L' := by
  constructor
  · intro hy
    have := locW_map Pl w ε.toLinearMap L L' (fun x hx => (h x).1 hx) _ hy
    rwa [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
  · intro hy
    exact locW_map Pl w ε.symm.toLinearMap L' L (fun x hx => (h _).2 (by rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; exact hx)) _ hy
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
structure StepAt (j : ℕ) (hj : j + 1 ≤ D.R.m) where
  C : ColumnChain D.R D.what₂.Tau (D.hcW u)
  A : ColumnsAtT D.R C
  P : PeriodMap D.R C
  M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P
  eps : (M.lat (j + 1)).V ≃ₗ[D.what₂.LL] ((Tw.fm u μ).lat (j + 1)).V
  eps_lat : ∀ x, x ∈ (M.lat (j + 1)).L ↔ eps x ∈ ((Tw.fm u μ).lat (j + 1)).L
  eps_emb : ∀ x, HEq ((Tw.fm u μ).emb (j + 1) (eps x)) (M.emb (j + 1) x)
  st : StepIn M (j + 1) hj (gatJ Lv (j + 1))
variable {Tw u μ w h Lv}
def StepAt.ofTw {j : ℕ} {hj : j + 1 ≤ D.R.m} (st : StepIn (Tw.fm u μ) (j + 1) hj (gatJ Lv (j + 1))) : StepAt Tw u μ w h Lv j hj where
  C := D.chTw u μ
  A := Tw.A u μ
  P := D.PTw u μ
  M := Tw.fm u μ
  eps := LinearEquiv.refl _ _
  eps_lat := fun _ => Iff.rfl
  eps_emb := fun _ => HEq.rfl
  st := st
def StepAt.ofMem {j : ℕ} {hj : j + 1 ≤ D.R.m} (st : StepIn (D.fm u) (j + 1) hj (gatJ Lv (j + 1))) :
    StepAt Tw u D.what₂.mu0 w h Lv j hj where
  C := (D.mem u).C
  A := (D.mem u).A
  P := (D.mem u).P
  M := D.fm u
  eps := Tw.eMu0 u (j + 1) hj
  eps_lat := Tw.eMu0_lat u (j + 1) hj
  eps_emb := Tw.eMu0_emb u (j + 1) hj
  st := st
variable (Tw u μ w h Lv)
structure CmpJIn where
  at' : ∀ j (hj : j + 1 ≤ D.R.m), StepAt Tw u μ w h Lv j hj
variable {Tw u μ w h Lv}
def CmpJIn.Pinned (Hh : Formalism.L2.Herm.HermTied D) (I : CmpJIn Tw u μ w h Lv) : Prop := ∀ j hj, (I.at' j hj).st.TwPinned Hh
structure CmpJHyp (I : CmpJIn Tw u μ w h Lv) : Prop where

  core : ∀ j hj β, (I.at' j hj).st.Core (c.embW u w h) β

  ok : ∀ j hj, (I.at' j hj).st.okW w

  twUnit : ∀ j hj β, (I.at' j hj).st.TwUnit w β

  valIntN : ∀ j hj, (I.at' j hj).st.ValIntN (c.embW u w h) w

  iwF : ∀ j hj β, (I.at' j hj).st.IwF β

  fin : ∀ j, j + 1 ≤ D.R.m → (gatJ Lv (j + 1)).FinClasses

  card : ∀ j hj, Fintype.card ((I.at' j hj).M.lat (j + 1)).ι = Module.finrank (D.gat u w h).O (gatJ Lv (j + 1)).M
variable {c}
def plc (Gt : GatTies D) (u : D.what₂.Word) (w : D.what₂.places.Pl) (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) :
    Fin (D.gat u w h).P.nV := ⟨0, Formalism.MainNotions.G.Inhab.gatHasPlaces_of_ties Gt u w h⟩
theorem CmpJHyp.valInt {I : CmpJIn Tw u μ w h Lv} (H : CmpJHyp c I) (j : ℕ) (hj : j + 1 ≤ D.R.m) :
    (I.at' j hj).st.ValIntJ (c.embW u w h) w :=
  StepIn.valIntJ_of (S := (I.at' j hj).st) (c.embW u w h) w (H.twUnit j hj) (H.valIntN j hj)
open Classical in

def cmpSJ {I : CmpJIn Tw u μ w h Lv} (H : CmpJHyp c I) (hS : BlockRationalityField) (j : ℕ) :
    ((Tw.fm u μ).lat (j + 1)).V →ₛₗ[c.embW u w h] Lv.Fm (j + 1) :=
  if hj : j + 1 ≤ D.R.m then
    (StepIn.cmpJL (S := (I.at' j hj).st) (c.embW u w h) (H.core j hj) hS).comp (I.at' j hj).eps.symm.toLinearMap
  else 0
theorem cmpSJ_apply {I : CmpJIn Tw u μ w h Lv} (H : CmpJHyp c I) (hS : BlockRationalityField) (j : ℕ) (hj : j + 1 ≤ D.R.m)
    (x : ((Tw.fm u μ).lat (j + 1)).V) :
    cmpSJ H hS j x = (I.at' j hj).st.cmpJ (c.embW u w h) ((I.at' j hj).eps.symm x) := by
  unfold cmpSJ
  rw [dif_pos hj]
  rfl
theorem descUp {I : CmpJIn Tw u μ w h Lv} (H : CmpJHyp c I) (Gt : GatTies D) : DescUp c u w h Lv := by
  intro j hj
  have : IsFractionRing (gatJ Lv (j + 1)).O (gatJ Lv (j + 1)).Kf := ((D.gat u w h).P.setting (plc Gt u w h)).frac_O
  exact StepIn.desc (S := (I.at' j hj).st) (c.embW u w h) (H.core j hj) (H.iwF j hj) (D.plEq w)
    (fun x => (D.val_nonneg_iff w x).symm.trans (c.embW_int u w h x)) (H.fin j hj)
def stepsMu {I : CmpJIn Tw u μ w h Lv} (H : CmpJHyp c I) (hS : BlockRationalityField) (Gt : GatTies D) :
    StepsMu c Tw u μ w h Lv where
  cmpS := cmpSJ H hS
  injS := fun j hj x y hxy => (I.at' j hj).eps.symm.injective
    (StepIn.cmpJ_inj (S := (I.at' j hj).st) (c.embW u w h) (H.core j hj) hS (by
      rw [StepIn.cmpJL_apply, StepIn.cmpJL_apply, ← cmpSJ_apply H hS j hj, ← cmpSJ_apply H hS j hj]
      exact hxy))
  ratS := fun j hj x => by
    rw [cmpSJ_apply H hS j hj]
    exact StepIn.cmpJ_rat (S := (I.at' j hj).st) (c.embW u w h) _
  latS := fun j hj x => by
    rw [cmpSJ_apply H hS j hj]
    exact (StepIn.cmpJ_lat (S := (I.at' j hj).st) (c.embW u w h) (H.core j hj) hS w (H.ok j hj) (H.valInt j hj) _).trans
      (locW_equiv D.what₂.places w (I.at' j hj).eps _ _ (I.at' j hj).eps_lat x)
  surjS := fun j hj F hF hr => by
    have : IsFractionRing (gatJ Lv (j + 1)).O (gatJ Lv (j + 1)).Kf := ((D.gat u w h).P.setting (plc Gt u w h)).frac_O
    have : Module.Finite (gatJ Lv (j + 1)).O (gatJ Lv (j + 1)).M := mfin_of Gt u w h Lv (j + 1) (H.fin j hj)
    obtain ⟨x, hx⟩ := StepIn.surj_of_card (S := (I.at' j hj).st) (c.embW u w h) (H.core j hj) hS w (H.ok j hj) (H.valInt j hj)
      (H.card j hj) F hF hr
    exact ⟨(I.at' j hj).eps x, by rw [cmpSJ_apply H hS j hj, LinearEquiv.symm_apply_apply, hx]⟩
def kerAtMu_cmpJ (K : KerLabelsMu Tw u μ w h Lv) {I : CmpJIn Tw u μ w h Lv} (H : CmpJHyp c I) (hS : BlockRationalityField)
    (Gt : GatTies D) : TwTie.KerAtMu D c Tw u μ w h (chainMu (stepsMu H hS Gt).up) :=
  kerAtMu K (stepsMu H hS Gt) (descUp H Gt) (plc Gt u w h)
def kerAtMu_any (K : KerLabelsMu Tw u μ w h Lv) {I : CmpJIn Tw u μ w h Lv} (H : CmpJHyp c I) (hS : BlockRationalityField)
    (Gt : GatTies D) (Ch : Chain Lv)
    (hCh : ∀ j, j < D.R.m → ∀ (x : ((Tw.fm u μ).lat j).V) (y : ((Tw.fm u μ).lat (j + 1)).V),
      (Tw.fm u μ).emb (j + 1) y = (D.chTw u μ).K j ((Tw.fm u μ).emb j x) →
      (stepsMu H hS Gt).up.cmp (j + 1) y = Ch.Kz j ((stepsMu H hS Gt).up.cmp j x)) :
    TwTie.KerAtMu D c Tw u μ w h Ch where
  fl_t := K.fl_t
  fl_m := K.fl_m
  cls := K.cls
  cls_iff := K.cls_iff
  cls_surj := K.cls_surj
  stab_zero := K.stab_zero
  stab_dvd := K.stab_dvd
  cmp := (kerAtMu_cmpJ K H hS Gt).cmp
  cmp_inj := (kerAtMu_cmpJ K H hS Gt).cmp_inj
  cmp_zero := (kerAtMu_cmpJ K H hS Gt).cmp_zero
  cmp_int := (kerAtMu_cmpJ K H hS Gt).cmp_int
  cmp_K := hCh
  rat := K.rat
  val := (kerAtMu_cmpJ K H hS Gt).val
structure TieAt (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} {Lv : Levels Fl} (Ch : Chain Lv)
    (hS : BlockRationalityField) (Gt : GatTies D) where
  lab : KerLabelsMu Tw u μ w h Lv
  inp : CmpJIn Tw u μ w h Lv
  hyp : CmpJHyp c inp
  ch : ∀ j, j < D.R.m → ∀ (x : ((Tw.fm u μ).lat j).V) (y : ((Tw.fm u μ).lat (j + 1)).V),
      (Tw.fm u μ).emb (j + 1) y = (D.chTw u μ).K j ((Tw.fm u μ).emb j x) →
      (stepsMu hyp hS Gt).up.cmp (j + 1) y = Ch.Kz j ((stepsMu hyp hS Gt).up.cmp j x)
def twistCompatibleAt_of_localCompatibility {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Dx : DivX D} {cX : ExtraC}
    (E : Extra D L hT Gi Gl K Dx cX)
    (LC : D.what₂.Tup → ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
      Σ Lv : Levels (Gl.Fl u w hg), Chain Lv) (hS : BlockRationalityField)
    (t : ∀ (μ : D.what₂.Tup), DV.Used D μ → ∀ u (w : D.what₂.places.Pl) (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
      D.what₂.places.resChar w ∉ Dx.Qp μ → TieAt E.cmp E.tw u μ w h (((Pk.reW Gl LC).Yt μ).Ch u w h) hS hT)
    (e0 : ∀ u, E.tw.e0 u D.what₂.mu0 = E.tw.eMu0 u 0 (Nat.zero_le _)) : TwTie.TwistedUnitaryExtraData E where
  LC := LC
  ker := fun μ hU u w h hq => kerAtMu_any (t μ hU u w h hq).lab (t μ hU u w h hq).hyp hS hT _ (t μ hU u w h hq).ch
  twisted_e0_at_mu0_eq_eMu0 := e0
end Formalism.MainNotions.G.CmpJ
end


