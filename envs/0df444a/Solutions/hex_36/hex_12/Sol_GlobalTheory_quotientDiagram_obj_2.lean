-- Prove2me | solution 2 for GlobalTheory.quotientDiagram_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:27:26.105264+00:00
-- url     : https://prove2.me/submissions/f1b28a0b-da0a-4d28-8ed4-d55db11f786f

import Mathlib
import Definitions.hex_4d.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsInvariantSectionMemBasicOpenIff
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory
variable {G : Type v} [Group G] {X Y Z : Scheme.{u}}
variable (ρ : G →* Aut X)
theorem solution (U : StableAffineOpens ρ) :
    (quotientDiagram ρ).obj U = Spec (.of (invariantSections ρ U.toOpens U.stable)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
