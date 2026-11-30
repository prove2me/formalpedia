-- Prove2me | solution 1 for GroundTheory.Automorphic.ContragredientTranspose.comp_transposeGL_mem_relT_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:58:43.195602+00:00
-- url     : https://prove2.me/submissions/ba9a95ad-5839-492d-a9f6-bb8b31e6c0d8

import Mathlib
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_90.hex_e1.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_MatrixSimilarity
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Theorems.hex_1b.hex_c3.Thm_GroundTheory_Automorphic_ContragredientTranspose_transposeHomeo_apply
import Theorems.hex_b6.hex_7c.Thm_GroundTheory_Automorphic_ContragredientTranspose_comp_transposeGL_mem
import Theorems.hex_50.hex_f6.Thm_GroundTheory_Automorphic_ContragredientTranspose_transl_comp_transposeGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_df.hex_e6.Thm_GroundTheory_Automorphic_Whittaker_sub_mem_relSpan
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply


attribute [local simp] GroundTheory.Automorphic.ContragredientTranspose.transposeHomeo_apply

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose
open Set Filter Topology MulAction Matrix GroundTheory.Automorphic.Whittaker
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
omit [IsTopologicalRing F]
namespace GroundTheory.Automorphic.ContragredientTranspose
theorem _root_.solution {f : GL (Fin n) F → ℂ}
    (hf : f ∈ relT (univ : Set (GL (Fin n) F))) :
    (fun x => f (transposeGL x)) ∈ relT (univ : Set (GL (Fin n) F)) := by
  let m : (GL (Fin n) F → ℂ) →ₗ[ℂ] (GL (Fin n) F → ℂ) := LinearMap.funLeft ℂ ℂ transposeGL
  suffices relT (univ : Set (GL (Fin n) F)) ≤ (relT univ).comap m from this hf
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, f, hf, rfl⟩
    show (fun x => (transl k f - (1 : ConjAct (GL (Fin n) F) →* ℂ) k • f) (transposeGL x)) ∈ relT univ
    rw [MonoidHom.one_apply, one_smul]
    have e : (fun x => (transl k f - f) (transposeGL x)) =
        transl (thetaC k) (fun x => f (transposeGL x)) - (fun x => f (transposeGL x)) := by
      rw [← transl_comp_transposeGL]
      rfl
    rw [e]
    have := sub_mem_relSpan (1 : ConjAct (GL (Fin n) F) →* ℂ) (thetaC k)
      (comp_transposeGL_mem (fun _ => Iff.rfl) hf)
    rw [MonoidHom.one_apply, one_smul] at this
    exact le_sup_left (b := tauSpan univ) this
  · rintro _ ⟨f, hf, rfl⟩
    show (fun x => (f + fun x => f (transposeGL x)) (transposeGL x)) ∈ relT univ
    have e : (fun x => (f + fun x => f (transposeGL x)) (transposeGL x)) =
        (fun x => f (transposeGL x)) + fun x => (fun x => f (transposeGL x)) (transposeGL x) := by
      funext x
      simp only [Pi.add_apply, transposeGL_transposeGL]
    rw [e]
    exact le_sup_right (a := relSpan (1 : ConjAct (GL (Fin n) F) →* ℂ) univ)
      (Submodule.subset_span ⟨_, comp_transposeGL_mem (fun _ => Iff.rfl) hf, rfl⟩)
end GroundTheory.Automorphic.ContragredientTranspose
