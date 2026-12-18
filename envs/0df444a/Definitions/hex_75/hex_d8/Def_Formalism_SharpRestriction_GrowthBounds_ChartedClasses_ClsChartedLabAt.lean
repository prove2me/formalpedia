-- Prove2me | Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:03:39.550883+00:00
-- url     : https://prove2.me/theorems/75d8a167-d24d-5a5d-9c87-b1ae56794622
-- title:
--   Cls Charted Lab At
-- statement:
--   Definitions and structural lemmas for Cls Charted Lab At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ClsChartedLabAt.lean

import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
import Definitions.hex_03.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_InTwSt
import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_ad.hex_e2.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_YbOfEqOfCls
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Definitions.hex_3c.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan
import Theorems.hex_1a.hex_9e.Thm_Formalism_CountingSumsFrames_RoomIProof_core
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_6c.hex_4d.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_zero
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_3c.hex_3a.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_zero
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_c3.hex_73.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_up
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_08.hex_e1.Thm_Formalism_L2_G_CmpLeft_core
import Theorems.hex_fd.hex_c0.Thm_Formalism_L2_G_Cmp_Fib_cls_iff
import Theorems.hex_53.hex_f2.Thm_Formalism_L2_G_Cmp_Fib_cls_surj
import Theorems.hex_f6.hex_05.Thm_Formalism_L2_G_Cmp_clsOf_surj
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_36.hex_a4.Thm_Formalism_L2_G_RelativeIndexFlags_blockRationality_holds
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_2d.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_zero
import Theorems.hex_b3.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_core
import Theorems.hex_06.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_core
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_16.hex_27.Thm_Formalism_MainNotions_G_KAat_clsOf_card
import Theorems.hex_16.hex_ba.Thm_Formalism_MainNotions_G_KAat_clsOf_iff
import Theorems.hex_c2.hex_38.Thm_Formalism_MainNotions_G_KAat_clsOf_surj
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_4a.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_zero
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_61.hex_ce.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_zero
import Theorems.hex_12.hex_ef.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_zero
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_c1.hex_8e.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_zero
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_29.hex_64.Thm_PI_SzEatI_W_core
import Theorems.hex_b2.hex_15.Thm_PI_WADVR_Sm_zero
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PStabEq
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Cast
variable {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R}
def castCls {C C' : ColumnChain R ι hc} (h : C = C') (j : ℕ) (c : C.cls j) : C'.cls j := h ▸ c
theorem castCls_inj {C C' : ColumnChain R ι hc} (h : C = C') (j : ℕ) : Function.Injective (castCls h j) := by
  subst h; exact fun _ _ h => h
theorem castCls_surj {C C' : ColumnChain R ι hc} (h : C = C') (j : ℕ) : Function.Surjective (castCls h j) := by
  subst h; exact fun c => ⟨c, rfl⟩
theorem castCls_card {C C' : ColumnChain R ι hc} (h : C = C') (j : ℕ) (c : C.cls j) :
    Nat.card (C'.stab j (castCls h j c)) = Nat.card (C.stab j c) := by
  subst h; rfl
end Cast
variable {D : D7} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
structure LabIn (I : CmpJIn Tw u μ w h Lv) where
  onCh : ∀ j hj, (I.at' j hj).C = D.chTw u μ
  chX : ∀ j hj, ChX (I.at' j hj).st
  fl_t : Fl.t = D.R.t
  fl_m : Fl.mm = D.R.m
  c0 : Formalism.L2.G.TwTie0.ClsAt0 D u μ w h Lv
  fill : ∀ j, D.R.m < j → Lv.comp j → (D.chTw u μ).cls j
  rat : ∀ j, j < D.R.m → (Tw.fm u μ).KRat j
  dgam : (D.chTw u μ).DGam ∣ (D.mem u).C.DGam
variable {I : CmpJIn Tw u μ w h Lv}
def clsAt (X : LabIn I) (H : CmpJHyp c I) : ∀ j, Lv.comp j → (Fl.Pj j).Tup → (D.chTw u μ).cls j
  | 0 => X.c0.cls
  | j + 1 => fun a L =>
    if hj : j + 1 ≤ D.R.m then castCls (X.onCh j hj) (j + 1) (clsOf (S := (I.at' j hj).st) (H.core j hj) a L)
    else X.fill (j + 1) (by omega) a
theorem clsAt_succ (X : LabIn I) (H : CmpJHyp c I) (j : ℕ) (hj : j + 1 ≤ D.R.m) (a : Lv.comp (j + 1)) (L : (Fl.Pj (j + 1)).Tup) :
    clsAt X H (j + 1) a L = castCls (X.onCh j hj) (j + 1) (clsOf (S := (I.at' j hj).st) (H.core j hj) a L) := dif_pos hj
def levelChartElement (H : CmpJHyp c I) (j : ℕ) (hj : j + 1 ≤ D.R.m) (a : Lv.comp (j + 1)) (L : (Fl.Pj (j + 1)).Tup) :
    GL (Fin (D.R.N (j + 1))) D.host.E := gam0 (S := (I.at' j hj).st) (H.core j hj) a L
def labAt (X : LabIn I) (H : CmpJHyp c I) : KerLabelsMu Tw u μ w h Lv where
  fl_t := X.fl_t
  fl_m := X.fl_m
  cls := clsAt X H
  cls_iff := fun j hj a a' L L' hL hL' => by
    cases j with
    | zero => exact X.c0.cls_iff a a' L L' hL hL'
    | succ j =>
      rw [clsAt_succ X H j hj, clsAt_succ X H j hj, (castCls_inj _ _).eq_iff]
      exact clsOf_iff (S := (I.at' j hj).st) (H.core j hj) (X.chX j hj) a a' L L' hL hL'
  cls_surj := fun j hj x => by
    cases j with
    | zero => exact X.c0.cls_surj x
    | succ j =>
      obtain ⟨x0, rfl⟩ := castCls_surj (X.onCh j hj) (j + 1) x
      obtain ⟨a, L, hL, e⟩ := clsOf_surj (S := (I.at' j hj).st) (H.core j hj) x0
      exact ⟨a, L, hL, by rw [clsAt_succ X H j hj]; exact congrArg _ e⟩
  stab_zero := X.c0.stab_zero
  stab_dvd := fun j hj a L hL => by
    cases j with
    | zero =>
      have e : Nat.card {γ : (Lv.lev 0 a).Γ // (Lv.lev 0 a).smul γ L = L} = 1 := X.c0.stab_zero a L hL
      rw [e]
      exact ⟨Nat.one_pos, one_dvd _⟩
    | succ j =>
      have e : Nat.card ((D.chTw u μ).stab (j + 1) (clsAt X H (j + 1) a L)) =
          Nat.card {γ : (Lv.lev (j + 1) a).Γ // (Lv.lev (j + 1) a).smul γ L = L} := by
        rw [clsAt_succ X H j hj, castCls_card]
        exact clsOf_card (S := (I.at' j hj).st) (H.core j hj) (X.chX j hj) a L hL
      rw [← e]
      exact ⟨Nat.card_pos, ((D.chTw u μ).dvd_DGam (j + 1) hj _).trans X.dgam⟩
  rat := X.rat
  stab_eq := fun j h1 hj a L hL => by
    cases j with
    | zero => omega
    | succ j =>
      rw [clsAt_succ X H j hj, castCls_card]
      exact clsOf_card (S := (I.at' j hj).st) (H.core j hj) (X.chX j hj) a L hL
abbrev chainAt (H : CmpJHyp c I) (Gt : GatTies D) : Chain Lv := chainMu (stepsMu H Formalism.L2.G.RelativeIndexFlags.blockRationality_holds Gt).up
def kaAt (X : LabIn I) (H : CmpJHyp c I) (Gt : GatTies D) : TwTie.KerAtMu D c Tw u μ w h (chainAt H Gt) :=
  kerAtMu_cmpJ (labAt X H) H Formalism.L2.G.RelativeIndexFlags.blockRationality_holds Gt
def kaAtAny (X : LabIn I) (H : CmpJHyp c I) (Gt : GatTies D) (Ch : Chain Lv)
    (hCh : ∀ j, j < D.R.m → ∀ (x : ((Tw.fm u μ).lat j).V) (y : ((Tw.fm u μ).lat (j + 1)).V),
      (Tw.fm u μ).emb (j + 1) y = (D.chTw u μ).K j ((Tw.fm u μ).emb j x) →
      (stepsMu H Formalism.L2.G.RelativeIndexFlags.blockRationality_holds Gt).up.cmp (j + 1) y = Ch.Kz j ((stepsMu H Formalism.L2.G.RelativeIndexFlags.blockRationality_holds Gt).up.cmp j x)) :
    TwTie.KerAtMu D c Tw u μ w h Ch :=
  kerAtMu_any (labAt X H) H Formalism.L2.G.RelativeIndexFlags.blockRationality_holds Gt Ch hCh
section OnTw
variable {st : ∀ j (hj : j + 1 ≤ D.R.m), StepIn (Tw.fm u μ) (j + 1) hj (gatJ Lv (j + 1))}
end OnTw
section Yb
variable {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop} (T : Formalism.L2.Herm.TwChTied D inQ)
  {st : ∀ j (hj : j + 1 ≤ D.R.m), StepIn (Tw.fm u μ) (j + 1) hj (gatJ Lv (j + 1))}
structure ChTie (st : ∀ j (hj : j + 1 ≤ D.R.m), StepIn (Tw.fm u μ) (j + 1) hj (gatJ Lv (j + 1))) where
  eCh : ∀ j hj, (st j hj).Ch → T.Ch u μ (j + 1)
  chOf : ∀ j hj x, T.chOf u μ (j + 1) x = eCh j hj ((st j hj).chOf x)
variable {T}
end Yb
end Formalism.MainNotions.G.KAat
end


