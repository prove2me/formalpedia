-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LiePull.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:54:27.809592+00:00
-- url     : https://prove2.me/submissions/4963c8de-08da-45c7-8b49-5a9643be9193

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_3d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFreeOverLocalRingStatement
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Theorems.hex_36.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_bc
import Theorems.hex_5a.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_ext_up
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_T_lie_model_free_over_local_ring
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LiePull
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω'] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω' ⟶ X'} {f : X' ⟶ X}
  {i : Ω →+* Ω'} {G : Over X} {G' : Over X'} [GrpObj G] [GrpObj G'] {φ : G'.left ⟶ G.left}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V']
  {M : LieModel G ξ V} {M' : LieModel G' ξ' V'} {j : V →+ V'}
  {A A' : Type} [CommRing A] [CommRing A'] {g : A →+* Ω} {g' : A' →+* Ω'} {ρ : A →+* A'}
  {x : Sp A ⟶ X} {x' : Sp A' ⟶ X'}
namespace GlobalTheory.CompanionTheory.Ar.LiePull
theorem _root_.solution [IsLocalRing A] (hs : Smooth G.hom) (hG : IsGrpPullback G' G f φ)
    (hj : ∀ e, (M'.pt (j e)).left ≫ φ = Spec.map (CommRingCat.ofHom (dualMap i)) ≫ (M.pt e).left)
    (hg : Function.Injective g) (hg' : Function.Injective g')
    (hρ : Spec.map (CommRingCat.ofHom ρ) ≫ x = x' ≫ f) (hρ' : g'.comp ρ = i.comp g)
    (hx : Spec.map (CommRingCat.ofHom g) ≫ x = ξ) (hx' : Spec.map (CommRingCat.ofHom g') ≫ x' = ξ')
    {e' : V'} {v' : epsAt x' ⟶ G'} (hv' : Ext g' x' M' e' v') :
    ∃ (n : ℕ) (b : Fin n → V) (c : Fin n → A'), (∀ k, ∃ v, Ext g x M (b k) v) ∧
      e' = ∑ k, g' (c k) • j (b k) := by
  obtain ⟨n, ⟨b⟩⟩ := GlobalTheory.T.lie_model_free_over_local_ring X G hs A x (ExtE hx M) (extModel hg hx M)
  have up : ∀ k, ∃ u : epsAt x' ⟶ G', Ext g' x' M' (j (val (b k))) u ∧
      u.left ≫ φ = Spec.map (CommRingCat.ofHom (dualMap ρ)) ≫ (vec (b k)).left :=
    fun k => ext_up hG hj hρ hρ' hx' (vec_spec (b k))
  choose u hu huφ using up
  let b' : Fin n → ExtE hx' M' := fun k => ⟨j (val (b k)), u k, hu k⟩
  obtain ⟨-, hsp⟩ := bc hs ρ x (x' ≫ f) hρ (extModel hg hx M) (LieMove.pushModel hG (extModel hg' hx' M')) b b'
    (fun k => by
      have e₁ : vec (b' k) = u k := (vec_spec (b' k)).unique hg' (hu k)
      show (vec (b' k)).left ≫ φ = _
      rw [e₁]
      exact huφ k)
  obtain ⟨y, rfl⟩ : ∃ y : ExtE hx' M', val y = e' := ⟨⟨e', v', hv'⟩, rfl⟩
  have hy : y ∈ Submodule.span A' (Set.range b') := by rw [hsp]; trivial
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A').1 hy
  exact ⟨n, fun k => val (b k), c, fun k => val_spec (b k), map_sum val _ _⟩
end GlobalTheory.CompanionTheory.Ar.LiePull
