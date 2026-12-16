-- Prove2me | Definitions.hex_f6.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_KerLabelsMu
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison_KerLabelsMu
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:52:12.276095+00:00
-- url     : https://prove2.me/theorems/f6b84ebb-1551-5ad2-b7c5-99fb93233d71
-- title:
--   Ker Labels Mu
-- statement:
--   Definitions and structural lemmas for Ker Labels Mu, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/KerLabelsMu.lean

import Definitions.hex_22.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_AlgebraMapUnitZpow
import Definitions.hex_15.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_LatticeMultiplicityLemmas_LatticeMultiplicityCheck_Retype
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_c3.hex_73.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_up
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_f6.hex_b9.Thm_Formalism_L2_G_Cmp_CmpMaps_inj
import Theorems.hex_c7.hex_db.Thm_Formalism_L2_G_Cmp_cmp_inj
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_cc.hex_2b.Thm_Formalism_MainNotions_G_CmpJ_CmpUpMu_cmp_zero
import Theorems.hex_6c.hex_e2.Thm_Formalism_MainNotions_G_CmpJ_CmpUpMu_inj
import Theorems.hex_56.hex_4f.Thm_Formalism_MainNotions_G_CmpJ_CmpUpMu_val_of
import Theorems.hex_e2.hex_53.Thm_Formalism_MainNotions_G_CmpJ_StepsMu_cmp_int
import Theorems.hex_46.hex_68.Thm_Formalism_MainNotions_G_CmpJ_chainMu_cmp_K
import Theorems.hex_8b.hex_a9.Thm_Formalism_MainNotions_G_CmpJ_locFree
import Theorems.hex_0f.hex_b2.Thm_Formalism_MainNotions_G_CmpJ_valScalar_of_place
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_7c.hex_e3.Thm_Formalism_MainNotions_G_cmp_inj
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_87.hex_82.Thm_PI_TOW_LiftW_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
namespace Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
section Final
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
structure KerLabelsMu where
  fl_t : Fl.t = D.R.t
  fl_m : Fl.mm = D.R.m
  cls : ∀ j, Lv.comp j → (Fl.Pj j).Tup → (D.chTw u μ).cls j
  cls_iff : ∀ j, j ≤ D.R.m → ∀ (a a' : Lv.comp j) (L L' : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
    (Fl.Pj j).IsLatTup L' →
    (cls j a L = cls j a' L' ↔ a = a' ∧ ∃ γ : (Lv.lev j a).Γ, L' = (Lv.lev j a).smul γ L)
  cls_surj : ∀ j, j ≤ D.R.m → ∀ x : (D.chTw u μ).cls j, ∃ a L, (Fl.Pj j).IsLatTup L ∧ cls j a L = x
  stab_zero : ∀ (a : Lv.comp 0) (L : (Fl.Pj 0).Tup), (Fl.Pj 0).IsLatTup L →
    Nat.card {γ : (Lv.lev 0 a).Γ // (Lv.lev 0 a).smul γ L = L} = 1
  stab_dvd : ∀ j, j ≤ D.R.m → ∀ (a : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
    0 < Nat.card {γ : (Lv.lev j a).Γ // (Lv.lev j a).smul γ L = L} ∧
      Nat.card {γ : (Lv.lev j a).Γ // (Lv.lev j a).smul γ L = L} ∣ (D.mem u).C.DGam
  rat : ∀ j, j < D.R.m → (Tw.fm u μ).KRat j

  stab_eq : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ (a : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
    Nat.card ((D.chTw u μ).stab j (cls j a L)) = Nat.card {γ : (Lv.lev j a).Γ // (Lv.lev j a).smul γ L = L}
variable {c Tw u μ w h Lv}
def kerAtMu_of (K : KerLabelsMu Tw u μ w h Lv) (X : StepsMu c Tw u μ w h Lv) (hd : DescUp c u w h Lv)
    (hs : ValScalar c u w h) (hf : LocFree Tw u μ w D.R.m) : TwTie.KerAtMu D c Tw u μ w h (chainMu X.up) where
  fl_t := K.fl_t
  fl_m := K.fl_m
  cls := K.cls
  cls_iff := K.cls_iff
  cls_surj := K.cls_surj
  stab_zero := K.stab_zero
  stab_dvd := K.stab_dvd
  cmp := X.up.cmp
  cmp_inj := X.up.inj
  cmp_zero := X.up.cmp_zero
  cmp_int := X.cmp_int hd
  cmp_K := chainMu_cmp_K X.up
  rat := K.rat
  val := X.up.val_of D.R.m le_rfl (X.cmp_int hd D.R.m le_rfl) hs hf
end Final
section Rec
variable {D : D7} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
def kerAtMu (K : KerLabelsMu Tw u μ w h Lv) (X : StepsMu c Tw u μ w h Lv) (hd : DescUp c u w h Lv)
    (v : Fin (D.gat u w h).P.nV) : TwTie.KerAtMu D c Tw u μ w h (chainMu X.up) :=
  kerAtMu_of K X hd (valScalar_of_place c u w h v) (locFree Tw u μ w D.R.m)
end Rec
end Formalism.MainNotions.G.CmpJ
end


