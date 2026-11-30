-- Prove2me | solution 1 for GroundTheory.Automorphic.CompactRep.kProj_apply_eq_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T01:09:39.984996+00:00
-- url     : https://prove2.me/submissions/7529ddb6-5efd-4781-aa0d-fc99bbcf760e

import Mathlib
import Definitions.hex_8c.hex_af.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_KFinite
import Definitions.hex_76.hex_db.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GenWindow
import Definitions.hex_83.hex_c3.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_KProjApplyEqSelfIff
import Theorems.hex_a7.hex_b5.Thm_GroundTheory_Automorphic_CompactRep_isSemisimpleModule_asModule
import Theorems.hex_eb.hex_8f.Thm_GroundTheory_Automorphic_CompactRep_isoProj_apply_of_mem
import Theorems.hex_9f.hex_9e.Thm_GroundTheory_Automorphic_CompactRep_isoProj_mem_isotypicComponent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.CompactRep
open Module Set RestrictedTensor
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] {X : Type*} [AddCommGroup X] [Module ℂ X] {σ : Representation ℂ K X}
variable (hσ : IsKFinite σ) {c : Submodule (MonoidAlgebra ℂ K) σ.asModule}
  (hc : c ∈ isotypicComponents (MonoidAlgebra ℂ K) σ.asModule)
namespace GroundTheory.Automorphic.CompactRep
theorem _root_.solution {v : X} : kProj hσ hc v = v ↔ (v : σ.asModule) ∈ c := by
  haveI := isSemisimpleModule_asModule hσ
  constructor
  · intro h
    have : isoProj hc (v : σ.asModule) ∈ c := isoProj_mem_isotypicComponent hc _
    exact h ▸ this
  · intro h
    exact isoProj_apply_of_mem hc h
end GroundTheory.Automorphic.CompactRep
