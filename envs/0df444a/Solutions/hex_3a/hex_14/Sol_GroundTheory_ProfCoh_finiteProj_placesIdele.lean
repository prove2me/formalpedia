-- Prove2me | solution 1 for GroundTheory.ProfCoh.finiteProj_placesIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:56:26.901516+00:00
-- url     : https://prove2.me/submissions/a05a5eb7-d1f4-4f01-9892-66a03477381f

import Mathlib
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Definitions.hex_29.hex_cc.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSPresentation
import Theorems.hex_e4.hex_5a.Thm_GroundTheory_ProfCoh_placesIdele_apply
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_17.hex_b3.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding_of_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
open Classical
namespace GroundTheory.ProfCoh
theorem _root_.solution [Finite S] (a : ∀ w : S, (w.1.adicCompletion K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    finiteProj v (placesIdele S a) = if h : v ∈ S then a ⟨v, h⟩ else 1 := by
  let := Fintype.ofFinite S
  rw [placesIdele_apply, map_prod]
  split_ifs with h
  · rw [Finset.prod_eq_single ⟨v, h⟩
      (fun w _ hw ↦ finiteProj_finiteEmbedding_of_ne (fun e ↦ hw (Subtype.ext e.symm)) _)
      (fun h' ↦ absurd (Finset.mem_univ _) h'), finiteProj_finiteEmbedding]
  · refine Finset.prod_eq_one fun w _ ↦ finiteProj_finiteEmbedding_of_ne ?_ _
    intro e
    rw [e] at h
    exact h w.2
end GroundTheory.ProfCoh
