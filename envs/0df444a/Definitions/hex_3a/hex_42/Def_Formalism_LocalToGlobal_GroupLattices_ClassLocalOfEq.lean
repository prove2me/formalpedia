-- Prove2me | Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
-- name    : Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:59:37.430071+00:00
-- url     : https://prove2.me/theorems/3a423138-8e1a-5c00-8690-1db25162f742
-- title:
--   Class Local Of Eq
-- statement:
--   Definitions and structural lemmas for Class Local Of Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ClassLocalOfEq.lean

import Definitions.hex_15.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_LatticeMultiplicityLemmas_LatticeMultiplicityCheck_Retype
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_fd.hex_c0.Thm_Formalism_L2_G_Cmp_Fib_cls_iff
import Theorems.hex_53.hex_f2.Thm_Formalism_L2_G_Cmp_Fib_cls_surj
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
namespace Formalism.L2.G.TwTie0
attribute [local instance] Formalism.BasicNotions.Host.cmStar
structure ClsAt0 (D : D7) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl) where

  cls : Lv.comp 0 → (Fl.Pj 0).Tup → (D.chTw u μ).cls 0

  cls_iff : ∀ (a a' : Lv.comp 0) (L L' : (Fl.Pj 0).Tup), (Fl.Pj 0).IsLatTup L → (Fl.Pj 0).IsLatTup L' →
    (cls a L = cls a' L' ↔ a = a' ∧ ∃ γ : (Lv.lev 0 a).Γ, L' = (Lv.lev 0 a).smul γ L)

  cls_surj : ∀ x : (D.chTw u μ).cls 0, ∃ a L, (Fl.Pj 0).IsLatTup L ∧ cls a L = x

  stab_zero : ∀ (a : Lv.comp 0) (L : (Fl.Pj 0).Tup), (Fl.Pj 0).IsLatTup L →
    Nat.card {γ : (Lv.lev 0 a).Γ // (Lv.lev 0 a).smul γ L = L} = 1
structure LocalClassData {p : ℕ} (G : GAtP p) (X : Type) where
  cls : G.comp → G.P.Tup → X
  cls_iff : ∀ (a a' : G.comp) (L L' : G.P.Tup), G.P.IsLatTup L → G.P.IsLatTup L' →
    (cls a L = cls a' L' ↔ a = a' ∧ ∃ γ : (G.lev a).Γ, L' = (G.lev a).smul γ L)
  cls_surj : ∀ x : X, ∃ a L, G.P.IsLatTup L ∧ cls a L = x
  stab_zero : ∀ (a : G.comp) (L : G.P.Tup), G.P.IsLatTup L →
    Nat.card {γ : (G.lev a).Γ // (G.lev a).smul γ L = L} = 1
def LocalClassData.toAt0 {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
    {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} (c : LocalClassData (D.gat u w h) ((D.chTw u μ).cls 0))
    {Fl : Fills (D.gat u w h)} (Lv : Levels Fl) : ClsAt0 D u μ w h Lv where
  cls := c.cls
  cls_iff := c.cls_iff
  cls_surj := c.cls_surj
  stab_zero := c.stab_zero
end Formalism.L2.G.TwTie0
end


