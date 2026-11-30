-- Prove2me | solution 1 for GroundTheory.ProfCoh.tateCompactCohomologyMap_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:39:15.36223+00:00
-- url     : https://prove2.me/submissions/d3bd0894-584c-4e1b-b34e-b5b21f803db3

import Mathlib
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap
import Definitions.hex_c4.hex_57.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingCriterion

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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
attribute [local instance 2000] Rep.hV2
namespace GroundTheory.ProfCoh
theorem _root_.solution {A : Rep.{u} k G} [IsDiscreteRep A] {Aᵥ : ∀ v, Rep.{u} k (H v)}
    [∀ v, IsDiscreteRep (Aᵥ v)] {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v}
    {Aᵣ : ∀ w, Rep.{u} k (F w)} [∀ w, IsDiscreteRep (Aᵣ w)] {ar : ∀ w, Rep.res (ψ w).toMonoidHom A ⟶ Aᵣ w}
    (g : A ⟶ A) (gᵥ : ∀ v, Aᵥ v ⟶ Aᵥ v) (gᵣ : ∀ w, Aᵣ w ⟶ Aᵣ w)
    (hg : ∀ v, a v ≫ gᵥ v = (Rep.resFunctor (φ v).toMonoidHom).map g ≫ a v)
    (hgr : ∀ w, ar w ≫ gᵣ w = (Rep.resFunctor (ψ w).toMonoidHom).map g ≫ ar w)
    (e : g = 𝟙 A) (eᵥ : ∀ v, gᵥ v = 𝟙 _) (eᵣ : ∀ w, gᵣ w = 𝟙 _) (n : ℕ) :
    tateCompactCohomologyMap φ ψ g gᵥ gᵣ hg hgr n = 𝟙 _ := by
  subst e
  obtain rfl : gᵥ = fun v => 𝟙 (Aᵥ v) := funext eᵥ
  obtain rfl : gᵣ = fun w => 𝟙 (Aᵣ w) := funext eᵣ
  exact tateCompactCohomologyMap_id φ ψ n
end GroundTheory.ProfCoh
