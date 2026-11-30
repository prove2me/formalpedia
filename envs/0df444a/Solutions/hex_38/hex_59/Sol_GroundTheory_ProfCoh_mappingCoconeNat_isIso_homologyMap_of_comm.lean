-- Prove2me | solution 1 for GroundTheory.ProfCoh.mappingCoconeNat.isIso_homologyMap_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:08:51.446714+00:00
-- url     : https://prove2.me/submissions/76a34069-d6e6-4581-9600-82adc9ca2ba8

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
import Theorems.hex_7a.hex_86.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology__naturality_of_inr_1550b1f5537e
import Theorems.hex_41.hex_a5.Thm_GroundTheory_ProfCoh_mappingCoconeNat_mono_homologyMap_fst_zero
import Theorems.hex_ab.hex_fe.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__4a4c0e3502eb
import Theorems.hex_cb.hex_7e.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__4c91b0b7bf6d
import Theorems.hex_39.hex_d8.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__a689aa106523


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
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L K' L' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'}
  {α : K ⟶ K'} {β : L ⟶ L'}
open HomologicalComplex
namespace GroundTheory.ProfCoh.mappingCoconeNat
theorem _root_.solution (Φ : mappingCoconeNat f ⟶ mappingCoconeNat f')
    (hfst : Φ ≫ fst f' = fst f ≫ α) (hinr : inr f ≫ Φ = shiftNegOneMap β ≫ inr f')
    (hsq : ∀ n, homologyMap f n ≫ homologyMap β n = homologyMap α n ≫ homologyMap f' n)
    (hα : ∀ n, IsIso (homologyMap α n)) (hβ : ∀ n, IsIso (homologyMap β n)) (n : ℕ) :
    IsIso (homologyMap Φ n) := by
  have bα : ∀ m, Function.Bijective (homologyMap α m).hom := fun m => by
    have := hα m
    exact ConcreteCategory.bijective_of_isIso _
  have bβ : ∀ m, Function.Bijective (homologyMap β m).hom := fun m => by
    have := hβ m
    exact ConcreteCategory.bijective_of_isIso _

  have sfst : ∀ m x, (homologyMap (fst f') m).hom ((homologyMap Φ m).hom x) =
      (homologyMap α m).hom ((homologyMap (fst f) m).hom x) := fun m x =>
    hom_apply_hom_apply_eq_of_comp_eq (by rw [← homologyMap_comp, hfst, homologyMap_comp]) x
  have sδ : ∀ m y, (homologyMap Φ (m + 1)).hom ((homologyδ f m).hom y) =
      (homologyδ f' m).hom ((homologyMap β m).hom y) := fun m y =>
    hom_apply_hom_apply_eq_of_comp_eq (homologyδ_naturality_of_inr Φ hinr m) y
  have sf : ∀ m z, (homologyMap f' m).hom ((homologyMap α m).hom z) =
      (homologyMap β m).hom ((homologyMap f m).hom z) := fun m z =>
    (hom_apply_hom_apply_eq_of_comp_eq (hsq m) z).symm

  have e1 := fun m => (ShortComplex.moduleCat_exact_iff _).1 (homology_exact₁ f m)
  have e2 := fun m => (ShortComplex.moduleCat_exact_iff _).1 (homology_exact₂ f m)
  have e3 := fun m => (ShortComplex.moduleCat_exact_iff _).1 (homology_exact₃ f m)
  have e1' := fun m => (ShortComplex.moduleCat_exact_iff _).1 (homology_exact₁ f' m)
  have e2' := fun m => (ShortComplex.moduleCat_exact_iff _).1 (homology_exact₂ f' m)
  have inj_fst0 : ∀ {K₀ L₀ : CochainComplex (ModuleCat.{u} k) ℕ} (g : K₀ ⟶ L₀),
      Function.Injective (homologyMap (fst g) 0).hom := fun g => by
    have := mono_homologyMap_fst_zero g
    exact (ModuleCat.mono_iff_injective _).1 this
  refine @isIso_of_mono_of_epi _ _ _ _ _ _ ((ModuleCat.mono_iff_injective _).2 ?_)
    ((ModuleCat.epi_iff_surjective _).2 ?_)
  · rw [injective_iff_map_eq_zero]
    intro x hx
    cases n with
    | zero =>
      apply inj_fst0 f
      rw [map_zero]
      apply (bα 0).1
      rw [← sfst, hx, map_zero, map_zero]
    | succ m =>
      have h1 : (homologyMap (fst f) (m + 1)).hom x = 0 := by
        apply (bα (m + 1)).1
        rw [← sfst, hx, map_zero, map_zero]
      obtain ⟨y, rfl⟩ := e2 m x h1
      have h2 : (homologyδ f' m).hom ((homologyMap β m).hom y) = 0 := by
        rw [← sδ]
        exact hx
      obtain ⟨z', hz'⟩ := e1' m _ h2
      obtain ⟨z, rfl⟩ := (bα m).2 z'
      have h3 : (homologyMap f m).hom z = y := by
        apply (bβ m).1
        rw [← sf]
        exact hz'
      change (homologyδ f m).hom y = 0
      rw [← h3]
      exact hom_apply_hom_apply_of_comp_eq (homologyMap_homologyδ f m) z
  · intro y'
    cases n with
    | zero =>
      obtain ⟨w, hw⟩ := (bα 0).2 ((homologyMap (fst f') 0).hom y')
      have h1 : (homologyMap f 0).hom w = 0 := by
        apply (bβ 0).1
        rw [← sf, hw, map_zero]
        exact hom_apply_hom_apply_of_comp_eq (homologyMap_fst_homologyMap f' 0) y'
      obtain ⟨x, rfl⟩ := e3 0 w h1
      refine ⟨x, inj_fst0 f' ?_⟩
      rw [sfst]
      exact hw
    | succ m =>
      obtain ⟨w, hw⟩ := (bα (m + 1)).2 ((homologyMap (fst f') (m + 1)).hom y')
      have h1 : (homologyMap f (m + 1)).hom w = 0 := by
        apply (bβ (m + 1)).1
        rw [← sf, hw, map_zero]
        exact hom_apply_hom_apply_of_comp_eq (homologyMap_fst_homologyMap f' (m + 1)) y'
      obtain ⟨x, rfl⟩ := e3 (m + 1) w h1
      have h2 : (homologyMap (fst f') (m + 1)).hom (y' - (homologyMap Φ (m + 1)).hom x) = 0 := by
        rw [map_sub, sfst, hw, sub_self]
      obtain ⟨u', hu'⟩ := e2' m _ h2
      obtain ⟨u, rfl⟩ := (bβ m).2 u'
      refine ⟨x + (homologyδ f m).hom u, ?_⟩
      rw [map_add, sδ]
      rw [show (homologyδ f' m).hom ((homologyMap β m).hom u) =
        y' - (homologyMap Φ (m + 1)).hom x from hu']
      abel
end GroundTheory.ProfCoh.mappingCoconeNat
