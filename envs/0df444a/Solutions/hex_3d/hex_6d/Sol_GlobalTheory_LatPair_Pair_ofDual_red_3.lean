-- Prove2me | solution 3 for GlobalTheory.LatPair.Pair.ofDual_red
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:44.598248+00:00
-- url     : https://prove2.me/submissions/590bd28e-2422-425a-bb3c-3d9ee78d7833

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ofDual; try unfold P.lat; try unfold P.red; first | rfl | ring | abel | norm_num | simp_all | grind)
