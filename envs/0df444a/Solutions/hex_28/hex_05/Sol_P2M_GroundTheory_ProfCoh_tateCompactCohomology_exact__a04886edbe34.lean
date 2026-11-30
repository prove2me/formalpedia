-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_tateCompactCohomology_exact__a04886edbe34
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:47:02.638302+00:00
-- url     : https://prove2.me/submissions/3701cc8f-bd7f-479b-b9fe-38693474018c

import Mathlib
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap
import Theorems.hex_cb.hex_7e.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__4c91b0b7bf6d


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
variable (S : ShortComplex (Rep.{u} k G)) [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] (Sᵥ : ∀ v, ShortComplex (Rep.{u} k (H v))) [∀ v, IsDiscreteRep (Sᵥ v).X₁]
  [∀ v, IsDiscreteRep (Sᵥ v).X₂] [∀ v, IsDiscreteRep (Sᵥ v).X₃]
  (s : ∀ v, S.map (Rep.resFunctor (φ v).toMonoidHom) ⟶ Sᵥ v)
  (Sᵣ : ∀ w, ShortComplex (Rep.{u} k (F w))) [∀ w, IsDiscreteRep (Sᵣ w).X₁]
  [∀ w, IsDiscreteRep (Sᵣ w).X₂] [∀ w, IsDiscreteRep (Sᵣ w).X₃]
  (sr : ∀ w, S.map (Rep.resFunctor (ψ w).toMonoidHom) ⟶ Sᵣ w)
variable {S Sᵥ Sᵣ}
variable (hS : S.ShortExact) (hSᵥ : ∀ v, (Sᵥ v).ShortExact) (hSᵣ : ∀ w, (Sᵣ w).ShortExact)
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    (ShortComplex.mk _ _ (tateCompactδ_tateCompactCohomologyMap₁₂ φ ψ s sr hS hSᵥ hSᵣ n)).Exact := by
  have h := (tateCompactCochains_shortExact φ ψ s sr hS hSᵥ hSᵣ).homology_exact₁ n (n + 1) rfl
  refine (ShortComplex.exact_iff_of_iso ?_).1 h
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans ((congrArg (HomologicalComplex.homologyMap · _)
      (mapShortComplex_tateResShortComplex_f φ ψ S Sᵥ s Sᵣ sr)).symm.trans (Category.comp_id _).symm))
end GroundTheory.ProfCoh
