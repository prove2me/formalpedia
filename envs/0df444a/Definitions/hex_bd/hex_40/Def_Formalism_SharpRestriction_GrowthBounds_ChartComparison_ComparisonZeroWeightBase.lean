-- Prove2me | Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:18:31.890193+00:00
-- url     : https://prove2.me/theorems/bd40b084-458b-5782-a666-7d596709ccdb
-- title:
--   Comparison Zero Weight Base
-- statement:
--   Definitions and structural lemmas for Comparison Zero Weight Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/ComparisonZeroWeightBase.lean

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_d8.hex_c4.Thm_Formalism_L2_G_Cmp_eq_zero_of_forall_evalCoeff_eq_zero
import Theorems.hex_40.hex_4c.Thm_Formalism_L2_G_Cmp_isRational_iff
import Theorems.hex_b7.hex_51.Thm_Formalism_L2_G_Cmp_li_basis
import Theorems.hex_ae.hex_a1.Thm_Formalism_L2_G_Cmp_li_of_rat
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
section Zero
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
def cmpZeroMu : ((Tw.fm u μ).lat 0).V →ₛₗ[c.embW u w h] (D.gat u w h).Fn :=
  (cmpSl c u w h).comp (Tw.e0 u μ).symm.toLinearMap
theorem comparison_zero_weight_base (x : ((D.fm u).lat 0).V) : cmpZeroMu c Tw u μ w h (Tw.e0 u μ x) = c.cmp u w h x := by
  show c.cmp u w h ((Tw.e0 u μ).symm (Tw.e0 u μ x)) = _
  rw [LinearEquiv.symm_apply_apply]
theorem cmpZeroMu_li : LinearIndependent (D.gat u w h).Kf
    fun a => cmpZeroMu c Tw u μ w h (((Tw.fm u μ).lat 0).b a) := by
  refine li_basis (cmpZeroMu c Tw u μ w h) (((D.fm u).lat 0).b.map (Tw.e0 u μ)) ?_ _
  have h1 : (fun a => cmpZeroMu c Tw u μ w h ((((D.fm u).lat 0).b.map (Tw.e0 u μ)) a)) =
      fun a => c.cmp u w h (((D.fm u).lat 0).b a) := by
    funext a
    rw [Module.Basis.map_apply, comparison_zero_weight_base]
  rw [h1]
  exact c.cmp_li u w h
end Zero
section KL
variable {D : D7} (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup)
def KLxMu (j : ℕ) : ((Tw.fm u μ).lat j).V →ₗ[D.what₂.LL] ((Tw.fm u μ).lat (j + 1)).V :=
  ratMap ((Tw.fm u μ).emb j) ((Tw.fm u μ).emb (j + 1)) ((Tw.fm u μ).emb_inj (j + 1)) ((D.chTw u μ).Klin j)
variable {Tw u μ}
end KL
section Up
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
structure CmpUpMu where
  cmpS : ∀ j, ((Tw.fm u μ).lat (j + 1)).V →ₛₗ[c.embW u w h] Lv.Fm (j + 1)
  liS : ∀ j, j + 1 ≤ D.R.m → LinearIndependent (D.gat u w h).Kf fun a => cmpS j (((Tw.fm u μ).lat (j + 1)).b a)
variable {c Tw u μ w h Lv}
def CmpUpMu.cmp (S : CmpUpMu c Tw u μ w h Lv) : (j : ℕ) → ((Tw.fm u μ).lat j).V →ₛₗ[c.embW u w h] Lv.Fm j
  | 0 => cmpZeroMu c Tw u μ w h
  | j + 1 => S.cmpS j
theorem CmpUpMu.li (S : CmpUpMu c Tw u μ w h Lv) : ∀ j, j ≤ D.R.m →
    LinearIndependent (D.gat u w h).Kf fun a => S.cmp j (((Tw.fm u μ).lat j).b a)
  | 0, _ => cmpZeroMu_li c Tw u μ w h
  | j + 1, hj => S.liS j hj
open Classical in

def chainMu (S : CmpUpMu c Tw u μ w h Lv) : Chain Lv where
  Kz j := if hj : j < D.R.m then
      extK (S.cmp j) (S.cmp (j + 1)) ((Tw.fm u μ).lat j).b (S.li j hj.le) (KLxMu Tw u μ j)
    else 0
theorem li_stepMu (j : ℕ) (f : ((Tw.fm u μ).lat j).V →ₛₗ[c.embW u w h] Lv.Fm j) (hinj : Function.Injective f)
    (hrat : ∀ x, RatFnP (Fl.Pj j) (Lv.comp j) (c.embW u w h) (f x)) :
    LinearIndependent (D.gat u w h).Kf fun a => f (((Tw.fm u μ).lat j).b a) :=
  li_of_rat (c.embW u w h) (evP (Fl.Pj j) (Lv.comp j)) f.toAddMonoidHom (eq_zero_of_forall_evalCoeff_eq_zero (Fl.Pj j) (Lv.comp j))
    (fun a x => LinearMap.map_smulₛₗ f a x) (fun x => (isRational_iff (Fl.Pj j) (Lv.comp j) (c.embW u w h) (f x)).1 (hrat x))
    hinj _ ((Tw.fm u μ).lat j).b.linearIndependent
def CmpUpMu.ofRat (cmpS : ∀ j, ((Tw.fm u μ).lat (j + 1)).V →ₛₗ[c.embW u w h] Lv.Fm (j + 1))
    (injS : ∀ j, j + 1 ≤ D.R.m → Function.Injective (cmpS j))
    (ratS : ∀ j, j + 1 ≤ D.R.m → ∀ x, RatFnP (Fl.Pj (j + 1)) (Lv.comp (j + 1)) (c.embW u w h) (cmpS j x)) :
    CmpUpMu c Tw u μ w h Lv where
  cmpS := cmpS
  liS := fun j hj => li_stepMu (j + 1) (cmpS j) (injS j hj) (ratS j hj)
end Up
section Steps
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
structure StepsMu where
  cmpS : ∀ j, ((Tw.fm u μ).lat (j + 1)).V →ₛₗ[c.embW u w h] Lv.Fm (j + 1)
  injS : ∀ j, j + 1 ≤ D.R.m → Function.Injective (cmpS j)
  ratS : ∀ j, j + 1 ≤ D.R.m → ∀ x, RatFnP (Fl.Pj (j + 1)) (Lv.comp (j + 1)) (c.embW u w h) (cmpS j x)
  latS : ∀ j, j + 1 ≤ D.R.m → ∀ x, cmpS j x ∈ Lv.Int (j + 1) ↔
    x ∈ Formalism.BasicNotions.locW D.what₂.places w ((Tw.fm u μ).lat (j + 1)).L
  surjS : ∀ j, j + 1 ≤ D.R.m → ∀ F ∈ Lv.Int (j + 1),
    RatFnP (Fl.Pj (j + 1)) (Lv.comp (j + 1)) (c.embW u w h) F → ∃ x, cmpS j x = F
variable {c Tw u μ w h Lv}
def StepsMu.up (X : StepsMu c Tw u μ w h Lv) : CmpUpMu c Tw u μ w h Lv := CmpUpMu.ofRat X.cmpS X.injS X.ratS
end Steps
section ValGen
variable {LL Kf O V W ι : Type} [Field LL] [Field Kf] [CommRing O] [Algebra O Kf] [AddCommGroup V] [Module LL V]
  [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W] {e : LL →+* Kf}
end ValGen
section Val
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
def ValScalar : Prop :=
  ∀ (a : D.what₂.LL) (s : ℝ) (ϖ : (D.gat u w h).O), a ≠ 0 → Irreducible ϖ →
    (∃ o : (D.gat u w h).O, c.embW u w h a =
      (algebraMap (D.gat u w h).O (D.gat u w h).Kf ϖ) ^ ⌈s * vUnit (D.gat u w h)⌉ *
        algebraMap (D.gat u w h).O (D.gat u w h).Kf o) →
    DV.ur D w s ≤ (vAdd (D.plEq w) a : ℝ)
def LocFree (j : ℕ) : Prop :=
  ∃ (ι : Type) (b : Module.Basis ι D.what₂.LL ((Tw.fm u μ).lat j).V),
    Formalism.BasicNotions.locW D.what₂.places w ((Tw.fm u μ).lat j).L =
      Submodule.span (Formalism.BasicNotions.intW D.what₂.places w) (Set.range b)
variable {c Tw u μ w h} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
end Val
end Formalism.MainNotions.G.CmpJ
end


