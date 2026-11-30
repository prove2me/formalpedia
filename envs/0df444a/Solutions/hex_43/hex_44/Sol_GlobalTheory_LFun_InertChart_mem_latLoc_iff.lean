-- Prove2me | solution 1 for GlobalTheory.LFun.InertChart.mem_latLoc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:15:22.949667+00:00
-- url     : https://prove2.me/submissions/8fdac057-3f8d-4d78-bc04-d5537c18981b

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_4b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleC
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Theorems.hex_21.hex_ab.Thm_GlobalTheory_LFun_InertChart_mem_intLoc_iff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_9f.hex_fd.Thm_GlobalTheory_LFun_complMap_mem
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_64.hex_3a.Thm_GlobalTheory_UnitarySwap_SelfDual_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
open GlobalTheory.LFun.InertChart
variable {σ : E →ₐ[F] E}
variable {h : w.under (𝓞 F) = v} {c : w.adicCompletion E →+* w.adicCompletion E}
variable {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.LFun.InertChart
theorem _root_.solution (hw : IsInertAt F E v w) (h : w.under (𝓞 F) = v) (y : Fin n → Fv F v ⊗[F] E) :
    y ∈ latLoc F L v ↔ toCompl h ∘ y ∈ latAt w L := by
  constructor
  · refine latLoc_induction (p := fun y => toCompl h ∘ y ∈ latAt w L) (fun a ha x hx => ?_) ?_
      (fun y z hy hz => ?_) fun y hy => ?_
    · exact (latAt w L).smul_mem ⟨_, complMap_mem h ha⟩ (Submodule.subset_span ⟨x, hx, rfl⟩)
    · convert zero_mem (latAt w L) using 1
      exact funext fun i => map_zero _
    · convert add_mem hy hz using 1
      exact funext fun i => map_add _ _ _
    · convert neg_mem hy using 1
      exact funext fun i => map_neg _ _
  · let e := complEquiv hw h
    have key : ∀ z ∈ latAt w L, e.symm ∘ z ∈ latLoc F L v := fun z hz => by
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z, hz, rfl⟩ := hx
        convert tmul_mem_latLoc (one_mem _) hz using 1
        exact funext fun i => e.symm_apply_eq.2 ((toCompl_tmul h 1 _).trans (by rw [map_one, one_mul])).symm
      | zero =>
        convert zero_mem (latLoc F L v) using 1
        exact funext fun i => map_zero _
      | add a b _ _ ha hb =>
        convert add_mem ha hb using 1
        exact funext fun i => map_add _ _ _
      | smul a b _ hb =>
        convert (latLoc F L v).smul_mem ⟨e.symm a, (mem_intLoc_iff hw h _).2
          ((e.apply_symm_apply a).symm ▸ a.2 : e (e.symm a) ∈ Ov E w)⟩ hb using 1
        exact funext fun i => map_mul e.symm _ _
    intro hy
    convert key _ hy using 1
    exact funext fun i => (e.symm_apply_apply _).symm
end GlobalTheory.LFun.InertChart
