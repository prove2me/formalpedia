-- Prove2me | Definitions.hex_64.hex_8c.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_CmpJInPosEqGat
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_CmpJInPosEqGat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:54:09.222817+00:00
-- url     : https://prove2.me/theorems/648cd5d7-fc8f-5cef-a928-298ed63c7b45
-- title:
--   Cmp JIn Pos Eq Gat
-- statement:
--   Definitions and structural lemmas for Cmp JIn Pos Eq Gat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/OrthogonalChartLevels/CmpJInPosEqGat.lean

import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.Pend Formalism.MainNotions Formalism.MainNotions.G.CmpJ
open Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances
namespace Formalism.L2.PairingIndexBounds.F
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {p : ℕ} {D : D7}
end Gen
section Free
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m}
  {G : GAtP p}
def stepWithPos (S : StepIn M i hi G) (e : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ D.what₂.Tau) : StepIn M i hi G :=
  { S with pos := e }
end Free
section CmpJ
variable {D : D7} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} [Fact (D.what₂.places.resChar w).Prime]
  {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
end CmpJ
section At
variable {D : D7} {u : D.what₂.Word} {w : D.what₂.places.Pl} {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)}
  [Fact (D.what₂.places.resChar w).Prime] {Fl : Fills (D.gat u w h)} {Lv : Levels Fl} (Ch : Chain Lv)
  (std : ∀ v, Std (D.what₂.places.resChar w) ((D.gat u w h).P.n' v) (D.gat u w h).P.m Fl.t Fl.mm Fl.c (D.gat u w h).P.r
    (Fl.TT v) (Fl.a v) (Fl.b v) ((D.gat u w h).P.lam0 v) (Fl.w v))
  (vp : (D.gat u w h).O) (unif : Irreducible vp) (eO : ℕ)
  (eO_spec : Associated ((D.what₂.places.resChar w : ℕ) : (D.gat u w h).O) (vp ^ eO)) (dG : ℕ → ℕ)
  (dG_spec : ∀ j ≤ Fl.mm, ∀ (c : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
    padicValNat (D.what₂.places.resChar w) (Nat.card {γ : (Lv.lev j c).Γ // (Lv.lev j c).smul γ L = L}) ≤ dG j)
  (om : ∀ v, OmBasis (D.what₂.places.resChar w) ((D.gat u w h).P.n' v))
def posAt (Gt : GatTies D) :
    (Σ v : (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pl,
      Fin ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).G.P.n' v)) ≃ D.what₂.Tau :=
  Gt.gat_pos u w h
def cembCAt (E : CEmbC (D.gat u w h)) : CEmbC (sysAt Ch std vp unif eO eO_spec dG dG_spec om).G := E
def cembAt (E : CEmbC (D.gat u w h)) : CEmb (sysAt Ch std vp unif eO eO_spec dG dG_spec om).G :=
  (cembCAt Ch std vp unif eO eO_spec dG dG_spec om E).toCEmb
end At
end Formalism.L2.PairingIndexBounds.F
end


