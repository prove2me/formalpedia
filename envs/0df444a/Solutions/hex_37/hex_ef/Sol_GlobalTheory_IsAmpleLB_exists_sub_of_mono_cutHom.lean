-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.exists_sub_of_mono_cutHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:18:43.581816+00:00
-- url     : https://prove2.me/submissions/cd83db14-bf5b-44e2-b0a5-afca5ecbf3b2

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_15.hex_8a.Thm_GlobalTheory_IsAmpleLB_eventually_exists_mono_cutHom
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_77.hex_98.Thm_GlobalTheory_cls_triv
import Theorems.hex_7b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_triv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
open CechPic
variable {X : Scheme.{0}} {L M : LB X} [IsLocallyNoetherian X]
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution (h : IsAmpleLB L) (F : X.Modules) [IsFiniteQC F]
    (c : Pic X) : ∃ (A B : LB X) (hA : A.IsLB) (hB : B.IsLB) (s : A.Sec) (t : B.Sec),
      Mono (cutHom F hA s) ∧ Mono (cutHom F hB t) ∧ c = cls A hA - cls B hB := by
  obtain ⟨M, hM, rfl⟩ := cls_surj c
  obtain ⟨n, h₁, h₂⟩ := ((h.eventually_exists_mono_cutHom hM F).and
    (h.eventually_exists_mono_cutHom (LB.isLB_triv X) F)).exists
  obtain ⟨A, hA, eA⟩ := cls_surj (cls M hM + n • cls L h.isLB)
  obtain ⟨B, hB, eB⟩ := cls_surj (cls _ (LB.isLB_triv X) + n • cls L h.isLB)
  obtain ⟨s, hs⟩ := h₁ A hA eA
  obtain ⟨t, ht⟩ := h₂ B hB eB
  exact ⟨A, B, hA, hB, s, t, hs, ht, by rw [eA, eB, cls_triv, zero_add, add_sub_cancel_right]⟩
end IsAmpleLB
end GlobalTheory
