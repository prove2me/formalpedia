-- Prove2me | solution 1 for GroundTheory.ProfCoh.GroupDualityHypotheses.injective_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:04:26.0812+00:00
-- url     : https://prove2.me/submissions/aa558e09-cb4f-425f-80e1-819ec3feeaf2

import Mathlib
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_6e.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_CupPairingEvalPairingCohomologyMap
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Theorems.hex_95.hex_04.Thm_GroundTheory_ProfCoh_injective_cohomologyMap_zero
import Theorems.hex_95.hex_2b.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_finite_D
import Theorems.hex_0b.hex_6d.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_exists_devissage
import Theorems.hex_4d.hex_2b.Thm_GroundTheory_ProfCoh_dualityMap_cohomologyMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) Γ} [IsDiscreteRep D]
  {t : cohomology D 2 →+ ZMod n}
open GroundTheory.ProfCoh.GroupDualityHypotheses
variable (H : GroupDualityHypotheses n D t)
include H
namespace GroundTheory.ProfCoh.GroupDualityHypotheses
theorem _root_.solution (M : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep M] [Finite M]
    (hM : ∀ m : M, n • m = 0) : Function.Injective (dualityMap D (rfl : 0 + 2 = 2) t M) := by
  have := H.finite_D
  obtain ⟨I, Q, _, _, _, _, i, p, w, hS, hnI, hnQ, hI0, hI1⟩ := H.exists_devissage M hM
  have hi : Function.Injective i.hom := (Rep.mono_iff_injective i).1 hS.mono_f
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : dualityMap D (rfl : 0 + 2 = 2) t I ((cohomologyMap i 0).hom x) = 0 := by
    ext y
    rw [dualityMap_cohomologyMap D (rfl : 0 + 2 = 2) t i x y, hx]
    rfl
  have h2 : (cohomologyMap i 0).hom x = 0 := (injective_iff_map_eq_zero _).1 hI0.1 _ h1
  exact (injective_iff_map_eq_zero _).1 (injective_cohomologyMap_zero i hi) x h2
end GroundTheory.ProfCoh.GroupDualityHypotheses
