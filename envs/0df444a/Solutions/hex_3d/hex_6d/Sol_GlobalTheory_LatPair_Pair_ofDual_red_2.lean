-- Prove2me | solution 2 for GlobalTheory.LatPair.Pair.ofDual_red
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:00.399211+00:00
-- url     : https://prove2.me/submissions/91a56147-9fae-41aa-a300-f5c061031079

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_8b.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsGlOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix IsLocalRing
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.LatPair
variable (k : Type*) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}
variable {n n' : Type*}
variable (L : Submodule 𝒪[k] (n → k)) [hL : L.IsLattice k]
theorem solution (P : Pair k n) : ofDual P.lat ⟨P.red, P.red_ne⟩ = P := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
