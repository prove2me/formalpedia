-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_homology__homology__eq_localToCompact_04fc722eb07e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:14:35.654649+00:00
-- url     : https://prove2.me/submissions/f677c7ee-c315-41f0-b1b3-33314fd35cc4

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_55.hex_3b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseCupCone
import Theorems.hex_89.hex_64.Thm_GroundTheory_ProfCoh_piHomologyIso_hom_apply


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
open CategoryTheory Limits MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {Aᵥ Cᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)] [∀ v, IsDiscreteRep (Cᵥ v)]
  {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v} {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v}
omit [IsDiscreteRep A] [IsDiscreteRep B] [∀ v, IsDiscreteRep (Aᵥ v)]
namespace GroundTheory.ProfCoh
theorem _root_.solution {m : ℕ}
    (w : (piComplex fun v => cochainsComplex (Cᵥ v)).cycles m) :
    (mappingCoconeNat.homologyδ (localRes φ C Cᵥ c) m).hom
        (((piComplex fun v => cochainsComplex (Cᵥ v)).homologyπ m).hom w) =
      (localToCompact φ C Cᵥ c m).hom (fun v => ((cochainsComplex (Cᵥ v)).homologyπ m).hom
        ((HomologicalComplex.cyclesMap (piProj (fun v => cochainsComplex (Cᵥ v)) v) m).hom w)) := by
  have e : (localCohomologyIso Cᵥ m).hom.hom
      (((piComplex fun v => cochainsComplex (Cᵥ v)).homologyπ m).hom w) =
      fun v => ((cochainsComplex (Cᵥ v)).homologyπ m).hom
        ((HomologicalComplex.cyclesMap (piProj (fun v => cochainsComplex (Cᵥ v)) v) m).hom w) :=
    funext fun v => (piHomologyIso_hom_apply _ m _ v).trans (homologyMap_homologyπ_apply _ m w)
  rw [← e, localToCompact]
  exact (hom_apply_hom_apply_of_comp_eq (Iso.hom_inv_id_assoc (localCohomologyIso Cᵥ m) _) _).symm
end GroundTheory.ProfCoh
