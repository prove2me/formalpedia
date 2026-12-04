-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMap_braiding_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:30:53.388912+00:00
-- url     : https://prove2.me/submissions/b9a8b75c-6652-4352-8070-a5496b693554

import Mathlib
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Theorems.hex_4a.hex_d9.Thm_P2M_GroundTheory_ProfCoh_cohomologyMap_inflation__467e552c1d9b
import Theorems.hex_d9.hex_47.Thm_GroundTheory_ProfCoh_map_invariantsMap_braiding_map_invariantsTensorHom_cupH
import Theorems.hex_be.hex_e0.Thm_GroundTheory_ProfCoh_cup_inflation
import Theorems.hex_ff.hex_a9.Thm_GroundTheory_ProfCoh_exists_inflation_eq
import Theorems.hex_9f.hex_17.Thm_GroundTheory_ProfCoh_transition_comp_inflation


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
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] {p q n : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution (h : p + q = n) (h' : q + p = n) (x : cohomology A p)
    (y : cohomology B q) :
    cohomologyMap (β_ A B).hom n (cup h x y) = (-1 : k) ^ (p * q) • cup h' y x := by
  obtain ⟨U, x₀, rfl⟩ := exists_inflation_eq A p x
  obtain ⟨V, y₀, rfl⟩ := exists_inflation_eq B q y
  have hx := ConcreteCategory.congr_hom (transition_comp_inflation A (inf_le_left : U ⊓ V ≤ U) p) x₀
  have hy := ConcreteCategory.congr_hom (transition_comp_inflation B (inf_le_right : U ⊓ V ≤ V) q) y₀
  rw [ConcreteCategory.comp_apply] at hx hy
  rw [← hx, ← hy]
  generalize (transition A (inf_le_left : U ⊓ V ≤ U) p) x₀ = x₁
  generalize (transition B (inf_le_right : U ⊓ V ≤ V) q) y₀ = y₁
  rw [cup_inflation (U ⊓ V) A B h, cup_inflation (U ⊓ V) B A h', cohomologyMap_inflation',
    map_invariantsMap_braiding_map_invariantsTensorHom_cupH _ h h', map_smul]
end GroundTheory.ProfCoh
