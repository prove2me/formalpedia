-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.iota_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:21:25.380291+00:00
-- url     : https://prove2.me/submissions/8835a124-b603-442e-a1bf-750e97dab7ac

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
import Theorems.hex_21.hex_bd.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_smulLat
import Theorems.hex_df.hex_69.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_X
import Theorems.hex_b1.hex_a0.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_Xs
import Theorems.hex_b2.hex_68.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_mk_e
import Theorems.hex_69.hex_36.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_q_mk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.MainNotions.S Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
variable (e : V ≃ₗ[E] V) (hiso : ∀ v w, H.h (e v) (e w) = H.h v w)
variable {r : ℕ} (t₁ : Loc.Term V M r) {f₂' f₃' : Fin (r + 1) → V} (hf : ∀ a, e (t₁.f a) = t₁.f a)
  (hf' : ∀ b, e (f₂' b) = f₃' b) (hX : ∀ v ∈ H.perp (H.X t₁.f), e v - v ∈ H.X t₁.f)
include hiso
include hf hX
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
theorem _root_.solution {Lam₂ Lam₃ : Submodule M.L.O V} (hL : ∀ x, x ∈ Lam₃ ↔ e.symm x ∈ Lam₂) (g : Loc.SplitG M.L)
    (T T' : F) :
    H.iotaGraph g (⟨Lam₃, t₁.f, f₃', T, T'⟩ : Loc.Term V M r) =
      Prod.map (qE H e hiso hf') id '' H.iotaGraph g (⟨Lam₂, t₁.f, f₂', T, T'⟩ : Loc.Term V M r) := by
  have hL' : ∀ y, y ∈ Lam₂ ↔ e.symm.symm y ∈ Lam₃ := fun y => by
    rw [LinearEquiv.symm_symm, hL, LinearEquiv.symm_apply_apply]
  ext ⟨p1, p2⟩
  constructor
  · rintro ⟨x', x, hx'L, hxL, hsub, hp⟩
    have hp1 : e.symm x' ∈ H.perp (H.X f₂') :=
      perp_map_symm H e hiso _ _ (locInA_X' H e hiso hf') x'.2
    have hp2 : e.symm x ∈ H.perp (H.X t₁.f) :=
      perp_map_symm H e hiso _ _ (locInA_X H e hiso t₁ hf) x.2
    refine ⟨(H.mkW f₂' ⟨e.symm x', hp1⟩, H.mkW t₁.f ⟨e.symm x, hp2⟩),
      ⟨⟨e.symm x', hp1⟩, ⟨e.symm x, hp2⟩, (hL _).1 hx'L, (hL _).1 hxL, ?_, rfl⟩, ?_⟩
    · show e.symm (x : V) - e.symm x' ∈ H.smulLat (algebraMap F E (g.q : F)) Lam₂
      rw [← map_sub]
      exact locInA_smulLat H e.symm hL' _ hsub
    · rw [hp]
      exact Prod.ext (locInA_q_mk H e hiso hf' ⟨e.symm x', hp1⟩ x' (e.apply_symm_apply _).symm)
        (locInA_mk_e H e hiso t₁ hX ⟨e.symm x, hp2⟩ x (e.apply_symm_apply _).symm).symm
  · rintro ⟨⟨q1, q2⟩, ⟨x', x, hx'L, hxL, hsub, hq⟩, hp⟩
    have hp1 : e x' ∈ H.perp (H.X f₃') :=
      perp_map H e hiso _ _ (locInA_Xs' H e hiso hf') x'.2
    have hp2 : e x ∈ H.perp (H.X t₁.f) :=
      perp_map H e hiso _ _ (locInA_Xs H e hiso t₁ hf) x.2
    refine ⟨⟨e x', hp1⟩, ⟨e x, hp2⟩, (hL _).2 ?_, (hL _).2 ?_, ?_, ?_⟩
    · show e.symm (e (x' : V)) ∈ Lam₂
      rw [LinearEquiv.symm_apply_apply]
      exact hx'L
    · show e.symm (e (x : V)) ∈ Lam₂
      rw [LinearEquiv.symm_apply_apply]
      exact hxL
    · show e (x : V) - e x' ∈ H.smulLat (algebraMap F E (g.q : F)) Lam₃
      rw [← map_sub]
      exact locInA_smulLat H e hL _ hsub
    · rw [← hp, hq]
      exact Prod.ext (locInA_q_mk H e hiso hf' x' ⟨e x', hp1⟩ rfl)
        (locInA_mk_e H e hiso t₁ hX x ⟨e x, hp2⟩ rfl).symm
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
