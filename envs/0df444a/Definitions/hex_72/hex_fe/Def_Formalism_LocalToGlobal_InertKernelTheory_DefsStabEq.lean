-- Prove2me | Definitions.hex_72.hex_fe.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsStabEq
-- name    : Formalism_LocalToGlobal_InertKernelTheory_DefsStabEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:55:50.612182+00:00
-- url     : https://prove2.me/theorems/72fecfcd-1d72-5909-b5f1-dd085b6dbb11
-- title:
--   Defs Stab Eq
-- statement:
--   Definitions and structural lemmas for Defs Stab Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/DefsStabEq.lean

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms
namespace Formalism.L2.KerInert.SecondKernelStabilizers
def StabEqFor {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
    {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
    (cls : ∀ j, Lv.comp j → (Fl.Pj j).Tup → (D.chTw u μ).cls j) : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ (a : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
    Nat.card ((D.chTw u μ).stab j (cls j a L)) = Nat.card {γ : (Lv.lev j a).Γ // (Lv.lev j a).smul γ L = L}
def Level.dbl {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {P : Places p O Kf} (C : Level P) : Level P where
  Γ := C.Γ × Multiplicative (ZMod 2)
  act v := (C.act v).comp (MonoidHom.fst _ _)
  χ := C.χ.comp (MonoidHom.fst _ _)
def LabStabEq : Prop :=
  ∀ (D : D7) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (Fl : Fills (D.gat u w h)) (Lv : Levels Fl)
    (K : CmpJ.KerLabelsMu Tw u μ w h Lv), StabEqFor K.cls
def RelabelCls : Prop :=
  ∀ (D : D7) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (Fl : Fills (D.gat u w h)) (Lv : Levels Fl)
    (K : CmpJ.KerLabelsMu Tw u μ w h Lv) (σ : ∀ j, Equiv.Perm ((D.chTw u μ).cls j)),
    (∀ j, j ≤ D.R.m → ∀ (a a' : Lv.comp j) (L L' : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L → (Fl.Pj j).IsLatTup L' →
      (σ j (K.cls j a L) = σ j (K.cls j a' L') ↔ a = a' ∧ ∃ γ : (Lv.lev j a).Γ, L' = (Lv.lev j a).smul γ L)) ∧
    (∀ j, j ≤ D.R.m → ∀ x : (D.chTw u μ).cls j, ∃ a L, (Fl.Pj j).IsLatTup L ∧ σ j (K.cls j a L) = x) ∧
    (StabEqFor (fun j a L => σ j (K.cls j a L)) ↔
      ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ x, Nat.card ((D.chTw u μ).stab j (σ j x)) = Nat.card ((D.chTw u μ).stab j x))
def RelabelAll : Prop :=
  ∀ (D : D7) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (Fl : Fills (D.gat u w h)) (Lv : Levels Fl)
    (K : CmpJ.KerLabelsMu Tw u μ w h Lv),
    (∀ σ : ∀ j, Equiv.Perm ((D.chTw u μ).cls j), StabEqFor (fun j a L => σ j (K.cls j a L))) →
      ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ x y : (D.chTw u μ).cls j,
        Nat.card ((D.chTw u μ).stab j x) = Nat.card ((D.chTw u μ).stab j y)
def DblLevel : Prop :=
  ∀ (p : ℕ) (O Kf : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (P : Places p O Kf) (C : Level P),
    (∀ (g : (Level.dbl C).Γ) (L : P.Tup), (Level.dbl C).smul g L = C.smul g.1 L) ∧
    (∀ L L' : P.Tup, (∃ g : (Level.dbl C).Γ, L' = (Level.dbl C).smul g L) ↔ ∃ γ : C.Γ, L' = C.smul γ L) ∧
    (∀ Hv : P.Tup → Submodule O P.Xsp, (Level.dbl C).funMod Hv = C.funMod Hv) ∧
    ∀ L : P.Tup, Nat.card {g : (Level.dbl C).Γ // (Level.dbl C).smul g L = L} =
      2 * Nat.card {γ : C.Γ // C.smul γ L = L}
end Formalism.L2.KerInert.SecondKernelStabilizers


