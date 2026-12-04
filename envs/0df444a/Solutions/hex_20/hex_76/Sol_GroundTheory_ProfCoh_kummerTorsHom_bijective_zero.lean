-- Prove2me | solution 1 for GroundTheory.ProfCoh.kummerTorsHom_bijective_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:12.372816+00:00
-- url     : https://prove2.me/submissions/b4750902-60b9-44e2-b15e-00742bab380a

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
import Theorems.hex_15.hex_74.Thm_GroundTheory_ProfCoh_kummerTorsHom_surjective
import Theorems.hex_a4.hex_35.Thm_GroundTheory_ProfCoh_cohomologyMap_res_f_injective_zero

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
namespace GroundTheory.ProfCoh
theorem _root_.solution : Function.Bijective (kummerTorsHom N hS 0) :=
  ⟨fun _ _ hxy => cohomologyMap_res_f_injective_zero N hS (congrArg Subtype.val hxy),
    kummerTorsHom_surjective N hS 0⟩
end GroundTheory.ProfCoh
