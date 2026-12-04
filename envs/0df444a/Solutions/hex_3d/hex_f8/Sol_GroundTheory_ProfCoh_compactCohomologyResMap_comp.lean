-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactCohomologyResMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:29:03.962819+00:00
-- url     : https://prove2.me/submissions/ac6039e6-a65e-41ab-84f8-0bdedb7a7c86

import Mathlib
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Theorems.hex_43.hex_11.Thm_GroundTheory_ProfCoh_compactCochainsResMap_comp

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
open CategoryTheory MonoidalCategory Limits GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
namespace GroundTheory.ProfCoh
theorem _root_.solution (g : A ⟶ B) (g' : B ⟶ C) (n : ℕ) :
    compactCohomologyResMap φ (g ≫ g') n =
      compactCohomologyResMap φ g n ≫ compactCohomologyResMap φ g' n := by
  rw [compactCohomologyResMap, compactCochainsResMap_comp, HomologicalComplex.homologyMap_comp]
  rfl
end GroundTheory.ProfCoh
