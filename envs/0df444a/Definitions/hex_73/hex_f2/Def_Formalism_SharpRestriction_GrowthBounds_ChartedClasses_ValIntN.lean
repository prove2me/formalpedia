-- Prove2me | Definitions.hex_73.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ValIntN
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ValIntN
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:12:33.3099+00:00
-- url     : https://prove2.me/theorems/73f20b71-3b33-5b5d-a5dc-b63c00672a3c
-- title:
--   Val Int N
-- statement:
--   Definitions and structural lemmas for Val Int N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ValIntN.lean

import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Theorems.hex_1a.hex_9e.Thm_Formalism_CountingSumsFrames_RoomIProof_core
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_08.hex_e1.Thm_Formalism_L2_G_CmpLeft_core
import Theorems.hex_3f.hex_f2.Thm_Formalism_L2_G_Cmp_CmpHypR_hyp
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_b3.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_core
import Theorems.hex_06.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_core
import Theorems.hex_23.hex_8f.Thm_Formalism_MainNotions_G_CmpJ_core_of_R
import Theorems.hex_a1.hex_17.Thm_Formalism_MainNotions_G_CmpJ_iwF_of
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_02.hex_79.Thm_Formalism_MainNotions_G_KAat_chX_stepInOf
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_29.hex_64.Thm_PI_SzEatI_W_core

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
variable {D : D7} (X0 : Formalism.L2.Herm.Herm0 D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
structure AtIn where
  Fo : ∀ j (hj : j + 1 ≤ D.R.m), FormsIn (Tw.fm u μ) (j + 1) hj
  Lc : ∀ j (hj : j + 1 ≤ D.R.m), LocIn X0 u w h Lv j (Fo j hj).Ch
variable {X0 Tw u μ w h Lv}
def AtIn.st (Z : AtIn X0 Tw u μ w h Lv) (Gt : GatTies D) (j : ℕ) (hj : j + 1 ≤ D.R.m) :
    StepIn (Tw.fm u μ) (j + 1) hj (gatJ Lv (j + 1)) :=
  stepInOf hj (Z.Fo j hj) (Z.Lc j hj) (Gt.gat_pos u w h)
def AtIn.I (Z : AtIn X0 Tw u μ w h Lv) (Gt : GatTies D) : CmpJIn Tw u μ w h Lv := inTw (Z.st Gt)
structure AtHyp (Z : AtIn X0 Tw u μ w h Lv) (Gt : GatTies D) (c : LatCmp D) : Prop where
  fl_t : Fl.t = D.R.t
  fill : FillTie Gt u w h Fl
  ties : ∀ j hj β, LocTiesR hj (Z.Fo j hj) (Z.Lc j hj) (c.embW u w h) β
  hypC : ∀ j hj β, HypTJC ((Z.Lc j hj).t β)
  ok : ∀ j hj, (Z.st Gt j hj).okW w
  twUnit : ∀ j hj β, (Z.st Gt j hj).TwUnit w β
  valIntN : ∀ j hj, (Z.st Gt j hj).ValIntN (c.embW u w h) w
  fin : ∀ j, j + 1 ≤ D.R.m → (gatJ Lv (j + 1)).FinClasses
  card : ∀ j (hj : j + 1 ≤ D.R.m), Fintype.card ((Tw.fm u μ).lat (j + 1)).ι = Module.finrank (D.gat u w h).O (gatJ Lv (j + 1)).M
variable {Gt : GatTies D} {c : LatCmp D} {T : ∀ u : D.what₂.Word, Forms0 D u}
theorem AtHyp.hyp {Z : AtIn X0 Tw u μ w h Lv} (A : AtHyp Z Gt c) (K : CmpTied D X0 T Gt c) : CmpJHyp c (Z.I Gt) where
  core := fun j hj β => core_of_R hj K A.fl_t A.fill (A.ties j hj β)
  ok := A.ok
  twUnit := A.twUnit
  valIntN := A.valIntN
  iwF := fun j hj β => iwF_of hj (Z.Fo j hj) (Z.Lc j hj) (Gt.gat_pos u w h) β
  fin := A.fin
  card := A.card
theorem AtHyp.chX {Z : AtIn X0 Tw u μ w h Lv} (A : AtHyp Z Gt c) (j : ℕ) (hj : j + 1 ≤ D.R.m) : ChX (((Z.I Gt).at' j hj).st) :=
  chX_stepInOf hj (Z.Fo j hj) (Z.Lc j hj) (Gt.gat_pos u w h) (fun β => (A.ties j hj β).sameU) (fun β => (A.ties j hj β).frRat)
    (A.hypC j hj)
def AtHyp.lab {Z : AtIn X0 Tw u μ w h Lv} (A : AtHyp Z Gt c) (fl_m : Fl.mm = D.R.m) (c0 : Formalism.L2.G.TwTie0.ClsAt0 D u μ w h Lv)
    (fill : ∀ j, D.R.m < j → Lv.comp j → (D.chTw u μ).cls j) (rat : ∀ j, j < D.R.m → (Tw.fm u μ).KRat j)
    (dgam : (D.chTw u μ).DGam ∣ (D.mem u).C.DGam) : LabIn (Z.I Gt) where
  onCh := fun _ _ => rfl
  chX := A.chX
  fl_t := A.fl_t
  fl_m := fl_m
  c0 := c0
  fill := fill
  rat := rat
  dgam := dgam
def kaAtZ {Z : AtIn X0 Tw u μ w h Lv} (A : AtHyp Z Gt c) (K : CmpTied D X0 T Gt c) (fl_m : Fl.mm = D.R.m)
    (c0 : Formalism.L2.G.TwTie0.ClsAt0 D u μ w h Lv) (fill : ∀ j, D.R.m < j → Lv.comp j → (D.chTw u μ).cls j)
    (rat : ∀ j, j < D.R.m → (Tw.fm u μ).KRat j) (dgam : (D.chTw u μ).DGam ∣ (D.mem u).C.DGam) :
    TwTie.KerAtMu D c Tw u μ w h (chainAt (A.hyp K) Gt) :=
  kaAt (A.lab fl_m c0 fill rat dgam) (A.hyp K) Gt
end Formalism.MainNotions.G.KAat
end


