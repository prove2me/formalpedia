-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cupPairing_cohomology__b6b01cd09a90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:40.520062+00:00
-- url     : https://prove2.me/submissions/aa0b21b5-d2e0-4236-bf06-18ae6cc861cc

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Theorems.hex_8b.hex_6e.Thm_GroundTheory_ProfCoh_cupPairing_apply
import Theorems.hex_c5.hex_ed.Thm_P2M_GroundTheory_ProfCoh_cohomologyMap_cohomology__80579e690d8c
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C] {p q n : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution (μ : A ⊗ B ⟶ C) (h : p + q = n) (x : _root_.GroundTheory.ProfCoh.cocycles A p)
    (y : _root_.GroundTheory.ProfCoh.cocycles B q) :
    cupPairing μ h (cohomologyπ A p x) (cohomologyπ B q y) =
      cohomologyπ C n (HomologicalComplex.cyclesMap (cochainsMap μ) n (cupCocycles h x y)) := by
  rw [cupPairing_apply, cup_cohomologyπ, cohomologyMap_cohomologyπ]
end GroundTheory.ProfCoh
