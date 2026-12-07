-- Prove2me | solution 2 for Formalism.IndefR.Eqv.KerDiag.ksub_closure_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:51:07.589439+00:00
-- url     : https://prove2.me/submissions/bad9c945-081c-4d04-8e44-5295bb991439

import Definitions.hex_3f.hex_9e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_VanishTranslates
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
import Definitions.hex_27.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_DensLow
import Theorems.hex_0f.hex_cc.Thm_Formalism_IndefR_Eqv_KerDiag_one_uh
import Theorems.hex_da.hex_a3.Thm_P2M_Formalism_IndefR_Eqv_KerDiag_rep_one__8f883818cedd
import Theorems.hex_65.hex_f1.Thm_Formalism_IndefR_Eqv_KerDiag_ksub_rep
import Theorems.hex_a4.hex_05.Thm_Formalism_IndefR_SchurOrthogonalityAlt_exists_gt_of_UJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix Topology Filter
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.SchurOrthogonalityAlt
open scoped InnerProductSpace ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)
namespace Formalism.IndefR.Eqv.KerDiag
theorem _root_.solution (hlow : ∃ w0 : lowT M τ, ((w0 : M.sm τ) : M.H τ) ≠ 0) :
    (Ksub M τ).topologicalClosure = ⊤ := by
  obtain ⟨w0, hw0⟩ := hlow
  rcases (M.ds τ).2.2.2.1 (Ksub M τ).topologicalClosure (Submodule.isClosed_topologicalClosure _) (by
      intro h hh v hv
      obtain ⟨g, hg⟩ := exists_gt_of_UJ M τ hh
      rw [← hg]
      have hc : Continuous (M.rep τ (gm g)) := (M.rep τ (gm g)).continuous
      have hsub : (M.rep τ (gm g)) '' (Ksub M τ : Set (M.H τ)) ⊆ (Ksub M τ : Set (M.H τ)) := by
        rintro _ ⟨x, hx, rfl⟩; exact ksub_rep M τ (gm_mem g) x hx
      have hv' : v ∈ closure (Ksub M τ : Set (M.H τ)) := by
        rwa [← Submodule.topologicalClosure_coe]
      have := image_closure_subset_closure_image hc ⟨v, hv', rfl⟩
      have h2 := closure_mono hsub this
      rw [← Submodule.topologicalClosure_coe] at h2
      exact h2) with h | h
  · exfalso
    have hmem : ((w0 : M.sm τ) : M.H τ) ∈ (Ksub M τ).topologicalClosure := by
      apply Submodule.le_topologicalClosure
      refine Submodule.subset_span ⟨1, one_uh τ, w0, ?_⟩
      rw [rep_one' M τ, ContinuousLinearMap.one_apply]
    rw [h, Submodule.mem_bot] at hmem
    exact hw0 hmem
  · exact h
end Formalism.IndefR.Eqv.KerDiag
