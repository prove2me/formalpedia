-- Prove2me | solution 1 for GroundTheory.ProfCoh.kummerModNHom_cohomologyConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:40.571877+00:00
-- url     : https://prove2.me/submissions/de7a3b6f-cd4b-4f28-ac2e-e29af6117c8c

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
noncomputable section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {n : ℕ} {f : T ⟶ O} {w : f ≫ (n • 𝟙 O) = 0} (hS : (ShortComplex.mk f (n • 𝟙 O) w).ShortExact)
variable [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (i : ℕ) (g : G) (y : cohomology (Rep.res N.subtype O) i) :
    kummerModNHom N hS i (Submodule.Quotient.mk ((cohomologyConj O N i g).hom y)) =
      (cohomologyConj T N (i + 1) g).hom (kummerModNHom N hS i (Submodule.Quotient.mk y)) :=
  (congrArg (fun φ => φ.hom y) (δ_comp_cohomologyConj N hS i (i + 1) rfl g)).symm
end GroundTheory.ProfCoh
