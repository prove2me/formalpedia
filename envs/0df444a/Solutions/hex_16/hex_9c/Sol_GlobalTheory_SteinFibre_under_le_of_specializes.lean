-- Prove2me | solution 1 for GlobalTheory.SteinFibre.under_le_of_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:24.522109+00:00
-- url     : https://prove2.me/submissions/94cbd4d5-0643-4bb9-ad5c-b30a74347483

import Mathlib
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_SteinFibre_mem_under_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.SteinFibre
namespace GlobalTheory.SteinFibre
theorem _root_.solution {X : Scheme.{0}} {z x : X} (h : z ⤳ x) : under z ≤ under x := by
  intro a ha
  rw [mem_under_iff] at ha ⊢
  intro hu
  apply ha
  have e := X.presheaf.germ_stalkSpecializes (U := ⊤) trivial h
  rw [← e, CommRingCat.comp_apply]
  exact hu.map (X.presheaf.stalkSpecializes h).hom
end GlobalTheory.SteinFibre
