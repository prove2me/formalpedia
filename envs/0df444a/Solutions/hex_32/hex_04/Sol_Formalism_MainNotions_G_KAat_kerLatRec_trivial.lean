-- Prove2me | solution 1 for Formalism.MainNotions.G.KAat.kerLatRec_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:18.114932+00:00
-- url     : https://prove2.me/submissions/652ffe85-1d48-46cd-87c1-96a4fb33c204

import Definitions.hex_5d.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_BasesAtSpec
import Definitions.hex_ad.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_KerLatRecTrivial
import Theorems.hex_ff.hex_76.Thm_Formalism_MainNotions_G_KAat_latAt_eq_of_kerN
import Theorems.hex_58.hex_15.Thm_Formalism_MainNotions_G_KAat_kerLatRec_orbit
import Theorems.hex_d0.hex_79.Thm_Formalism_MainNotions_G_KAat_frM_comp
import Theorems.hex_fa.hex_82.Thm_Formalism_BasicNotions_D7_locSpan
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_7b.hex_3e.Thm_Formalism_L2_G_Cmp_isLatTup_smul_iff
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_83.hex_15.Thm_Formalism_MainNotions_G_Inhab_isLatTup_smul_iff
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a4.hex_45.Thm_Formalism_MainNotions_J_locSpan
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.MainNotions.G.CmpJ
open Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.UG
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc0 : G.Consts} {Dx : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc0 Dx cX} {u : D.what₂.Word} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)}
  [Fact (D.what₂.places.resChar w).Prime] {Fl : Fills (D.gat u w h)} {Lv : Levels Fl} (Ch : Chain Lv)
  (std : ∀ v, Std (D.what₂.places.resChar w) ((D.gat u w h).P.n' v) (D.gat u w h).P.m Fl.t Fl.mm Fl.c (D.gat u w h).P.r
    (Fl.TT v) (Fl.a v) (Fl.b v) ((D.gat u w h).P.lam0 v) (Fl.w v))
  (vp : (D.gat u w h).O) (unif : Irreducible vp) (eO : ℕ)
  (eO_spec : Associated ((D.what₂.places.resChar w : ℕ) : (D.gat u w h).O) (vp ^ eO)) (dG : ℕ → ℕ)
  (dG_spec : ∀ j ≤ Fl.mm, ∀ (c : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
    padicValNat (D.what₂.places.resChar w) (Nat.card {γ : (Lv.lev j c).Γ // (Lv.lev j c).smul γ L = L}) ≤ dG j)
  (om : ∀ v, OmBasis (D.what₂.places.resChar w) ((D.gat u w h).P.n' v))
  {μ : D.what₂.Tup} (I : CmpJIn ex.tw u μ w h Lv)
  (L0 : Lev0Data D u w h) (a : 𝓞 D.host.E) (bad : Finset (HeightOneSpectrum (𝓞 D.host.F)))
  (t : KerEntTied ex) (cls : ∀ j, Lv.comp j → (Fl.Pj j).Tup → (D.chTw u μ).cls j)
variable {Ch std vp unif eO eO_spec dG dG_spec om I L0 a bad t cls}
set_option maxHeartbeats 3200000
namespace Formalism.MainNotions.G.KAat
theorem _root_.solution (KA : TwTie.KerAtMu D ex.cmp ex.tw u μ w h Ch)
    (H : KerLatRec Ch std vp unif eO eO_spec dG dG_spec om I L0 a bad t KA.cls) (i : ℕ) (hi : i + 1 ≤ D.R.m)
    (ρ : ∀ v : (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pl, D.host.E →+* (sysAt Ch std vp unif eO eO_spec dG dG_spec om).G.P.Qq v)
    (hW : ∀ La' : (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Lt (i + 1), ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj (i + 1)).IsLatTup La'.2 → ∀ v : (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pl,
      Formalism.L2.KerInert.RepTwLat.locSpan D ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).G.P.W v) (ρ v) ((fdAtL Ch std vp unif eO eO_spec dG dG_spec om I L0 a bad).kerN (i + 1) La') =
        ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).latAt v (i + 1) La'.2).map
          ((((fdAtL Ch std vp unif eO eO_spec dG dG_spec om I L0 a bad).frM (i + 1) La' v).mulVecLin).restrictScalars ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).G.P.W v)))
    (hM : ∀ (La' : (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Lt (i + 1)) (v : (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pl),
      Function.Injective ((fdAtL Ch std vp unif eO eO_spec dG dG_spec om I L0 a bad).frM (i + 1) La' v).mulVecLin)
    (c : Lv.comp (i + 1)) (Lt : (Fl.Pj (i + 1)).Tup) (hL : (Fl.Pj (i + 1)).IsLatTup Lt) (γ : (Lv.lev (i + 1) c).Γ) :
    (Lv.lev (i + 1) c).smul γ Lt = Lt := by
  funext v
  exact latAt_eq_of_kerN (fdAtL Ch std vp unif eO eO_spec dG dG_spec om I L0 a bad) (i + 1) (c, (Lv.lev (i + 1) c).smul γ Lt) (c, Lt) v (ρ v)
    (kerLatRec_orbit KA H (i + 1) hi c Lt hL γ) (frM_comp i c _ Lt v)
    (hW (c, (Lv.lev (i + 1) c).smul γ Lt) ((Formalism.MainNotions.G.Inhab.isLatTup_smul_iff _ _ γ Lt).2 hL) v) (hW (c, Lt) hL v) (hM (c, Lt) v)
end Formalism.MainNotions.G.KAat
