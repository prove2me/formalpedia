-- Prove2me | solution 1 for GroundTheory.ProfCoh.tateCompactCupResLeibniz_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:34.903574+00:00
-- url     : https://prove2.me/submissions/09130703-1fe5-4065-890b-440ce48170dd

import Mathlib
import Definitions.hex_2f.hex_e3.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageDefs
import Definitions.hex_d7.hex_02.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageNatural
import Theorems.hex_58.hex_e6.Thm_GroundTheory_ProfCoh_cupCochain_naturality
import Theorems.hex_f3.hex_91.Thm_GroundTheory_ProfCoh_normHomotopy_compat_left
import Theorems.hex_8a.hex_eb.Thm_GroundTheory_ProfCoh_resFunctor_map_naturality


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
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  {A A' B B' C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep A'] [IsDiscreteRep B]
  [IsDiscreteRep B'] [IsDiscreteRep C]
namespace GroundTheory.ProfCoh
theorem _root_.solution (μ : A ⊗ B ⟶ C) (μ' : A' ⊗ B' ⟶ C) (g : A' ⟶ A)
    (f : B ⟶ B') (hμ : (g ⊗ₘ 𝟙 B) ≫ μ = (𝟙 A' ⊗ₘ f) ≫ μ') {r s n : ℕ} (h : r + s = n)
    (p : (tateCompactCochains φ ψ A' (fun v => Rep.res (φ v).toMonoidHom A') (fun _ => 𝟙 _)
      (fun w => Rep.res (ψ w).toMonoidHom A') (fun _ => 𝟙 _)).X r)
    (z : (cochainsComplex B).X s) :
    (tateCompactCupResLeibniz φ ψ μ).μ h (((tateCompactCochainsResMap φ ψ g).f r).hom p) z =
      (tateCompactCupResLeibniz φ ψ μ').μ h p (((cochainsMap f).f s).hom z) := by
  revert p
  intro (p : (tateGlobalComplex A' fun w => Rep.res (ψ w).toMonoidHom A').X r ×
    shiftNegOneX (tateLocalComplex (fun v => Rep.res (φ v).toMonoidHom A')
      fun w => Rep.res (ψ w).toMonoidHom A') r)
  obtain ⟨⟨x0, e⟩, b⟩ := p
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · apply cochainOf_injective
    funext σ
    exact (cupCochain_naturality μ μ' g f hμ h (cochainOf _ x0) (cochainOf _ z) σ).symm
  · rcases r with _ | r
    · rcases s with _ | s
      · obtain rfl : n = 0 := by omega
        funext w
        exact congrArg (fun φ' => Rep.Hom.hom φ' ((e w ⊗ₜ[k] cochainOf B z (fun i => i.elim0) :
          (Rep.res (ψ w).toMonoidHom A' ⊗ Rep.res (ψ w).toMonoidHom B : Rep k (F w)))))
          (resFunctor_map_naturality (ψ w).toMonoidHom μ μ' g f hμ)
      · rfl
    · rfl
  · rcases r with _ | r
    · rcases s with _ | t
      · obtain rfl : n = 0 := by omega
        exact Subsingleton.elim (α := PUnit) _ _
      · obtain rfl : n = t + 1 := by omega
        change (0 : (tateLocalComplex (fun v => Rep.res (φ v).toMonoidHom C)
              fun w => Rep.res (ψ w).toMonoidHom C).X t) +
            tateCupHomotopyL ψ (fun w => (Rep.resFunctor (ψ w).toMonoidHom).map μ)
              (Cᵥ := fun v => Rep.res (φ v).toMonoidHom C) (rfl : t + 1 = t + 1)
              ((piRepHom fun w => (Rep.resFunctor (ψ w).toMonoidHom).map g).hom e) z =
          (0 : (tateLocalComplex (fun v => Rep.res (φ v).toMonoidHom C)
              fun w => Rep.res (ψ w).toMonoidHom C).X t) +
            tateCupHomotopyL ψ (fun w => (Rep.resFunctor (ψ w).toMonoidHom).map μ')
              (Cᵥ := fun v => Rep.res (φ v).toMonoidHom C) (rfl : t + 1 = t + 1) e
              (((cochainsMap f).f (t + 1)).hom z)
        erw [tateCupHomotopyL_apply, tateCupHomotopyL_apply]
        refine congrArg _ (Prod.ext rfl (funext fun w => congrArg Neg.neg ?_))
        have key := normHomotopy_compat_left ((Rep.resFunctor (ψ w).toMonoidHom).map μ')
          ((Rep.resFunctor (ψ w).toMonoidHom).map μ) ((Rep.resFunctor (ψ w).toMonoidHom).map g)
          ((Rep.resFunctor (ψ w).toMonoidHom).map f)
          (resFunctor_map_naturality (ψ w).toMonoidHom μ μ' g f hμ) (rfl : t + 1 = t + 1) (e w)
          (((localRes ψ B (fun w => Rep.res (ψ w).toMonoidHom B) fun _ => 𝟙 _).f (t + 1)).hom z w)
        exact key
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨r + s, by omega⟩
      change (tateLocalCup φ ψ (fun v => (Rep.resFunctor (φ v).toMonoidHom).map μ)
            (fun w => (Rep.resFunctor (ψ w).toMonoidHom).map μ)).μ (show r + s = m by omega)
            ((tateLocalMap (fun v => (Rep.resFunctor (φ v).toMonoidHom).map g)
              fun w => (Rep.resFunctor (ψ w).toMonoidHom).map g).f r |>.hom b)
            (((tateLocalResB φ ψ B).f s).hom z) + 0 =
          (tateLocalCup φ ψ (fun v => (Rep.resFunctor (φ v).toMonoidHom).map μ')
            (fun w => (Rep.resFunctor (ψ w).toMonoidHom).map μ')).μ (show r + s = m by omega) b
            (((tateLocalResB φ ψ B').f s).hom (((cochainsMap f).f s).hom z)) + 0
      rw [add_zero, add_zero]
      refine Prod.ext (funext fun v => ?_) (funext fun w => ?_)
      · apply cochainOf_injective
        funext σ
        exact (cupCochain_naturality ((Rep.resFunctor (φ v).toMonoidHom).map μ)
          ((Rep.resFunctor (φ v).toMonoidHom).map μ') ((Rep.resFunctor (φ v).toMonoidHom).map g)
          ((Rep.resFunctor (φ v).toMonoidHom).map f)
          (resFunctor_map_naturality (φ v).toMonoidHom μ μ' g f hμ) (show r + s = m by omega)
          (cochainOf _ (b.1 v)) (fun τ => cochainOf B z (⇑(φ v).toMonoidHom ∘ τ)) σ).symm
      · apply cochainOf_injective
        funext σ
        exact (cupCochain_naturality ((Rep.resFunctor (ψ w).toMonoidHom).map μ)
          ((Rep.resFunctor (ψ w).toMonoidHom).map μ') ((Rep.resFunctor (ψ w).toMonoidHom).map g)
          ((Rep.resFunctor (ψ w).toMonoidHom).map f)
          (resFunctor_map_naturality (ψ w).toMonoidHom μ μ' g f hμ) (show r + s = m by omega)
          (cochainOf _ (b.2 w)) (fun τ => cochainOf B z (⇑(ψ w).toMonoidHom ∘ τ)) σ).symm
end GroundTheory.ProfCoh
