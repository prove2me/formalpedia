-- Prove2me | solution 1 for GroundTheory.ProfCoh.cochainsMapAlong_eq_of_forall_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:42:20.109016+00:00
-- url     : https://prove2.me/submissions/d4877090-b697-4b61-9242-57642e255026

import Mathlib
import Definitions.hex_58.hex_a0.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_Descent
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_46.hex_9f.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_DescentMaps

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
variable {k : Type u} [CommRing k] {H G' G : Type u} [Group H] [Group G'] [Group G] [TopologicalSpace H]
  [TopologicalSpace G'] [TopologicalSpace G] [IsTopologicalGroup H] [IsTopologicalGroup G'] [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {A : Rep.{u} k G} {C : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep C]
    (φ ψ : H →* G) (hφ : Continuous φ) (hψ : Continuous ψ) (f : Rep.res φ A ⟶ C) (g : Rep.res ψ A ⟶ C)
    (h : ∀ σ, φ σ = ψ σ) (hfg : ∀ a : A, f.hom a = g.hom a) :
    cochainsMapAlong φ hφ f = cochainsMapAlong ψ hψ g := by
  ext n x : 3
  apply Subtype.ext
  funext s
  change f.hom (((cochainsComplexι A).f n).hom x (⇑φ ∘ s)) = g.hom (((cochainsComplexι A).f n).hom x (⇑ψ ∘ s))
  have e : ⇑φ ∘ s = ⇑ψ ∘ s := funext fun i => h (s i)
  rw [e, hfg]
end GroundTheory.ProfCoh
