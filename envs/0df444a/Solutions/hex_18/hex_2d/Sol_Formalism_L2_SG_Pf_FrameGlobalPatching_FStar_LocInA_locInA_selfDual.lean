-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.locInA_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:27:04.856151+00:00
-- url     : https://prove2.me/submissions/86ccd856-0f38-4a0e-867f-e8a81484377b

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
import Theorems.hex_9d.hex_07.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_mem
import Theorems.hex_4c.hex_55.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_map_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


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
variable {abelian₂ Lam' : Submodule M.L.O V} (hL : ∀ x, x ∈ Lam' ↔ e.symm x ∈ abelian₂)
include hL
include hiso
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
theorem _root_.solution (h : H.IsSelfDual abelian₂) : H.IsSelfDual Lam' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [locInA_map_eq e hL]
    exact h1.map _
  · rw [eq_top_iff]
    intro x _
    have hx : e.symm x ∈ Submodule.span E (abelian₂ : Set V) := by
      rw [h2]
      exact Submodule.mem_top
    have key : Submodule.span E (abelian₂ : Set V) ≤
        (Submodule.span E (Lam' : Set V)).comap (e : V →ₗ[E] V) := by
      rw [Submodule.span_le]
      intro y hy
      show e y ∈ Submodule.span E (Lam' : Set V)
      exact Submodule.subset_span (locInA_mem e hL y hy)
    have h5 : e (e.symm x) ∈ Submodule.span E (Lam' : Set V) := key hx
    rwa [LinearEquiv.apply_symm_apply] at h5
  · intro x
    rw [hL x, h3]
    constructor
    · intro hH y hy
      have h6 := hH (e.symm y) ((hL y).1 hy)
      rwa [← hiso, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h6
    · intro hH y hy
      rw [← hiso, LinearEquiv.apply_symm_apply]
      exact hH (e y) (locInA_mem e hL y hy)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
