-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LiePull.indep_of_bases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:01:41.834945+00:00
-- url     : https://prove2.me/submissions/5792c036-7b37-4ab3-a145-7e44d41fbc18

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
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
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
theorem _root_.solution {F : Type} [AddCommGroup F] [Module Ω' F] {m : ℕ} (b₁ : Module.Basis (Fin m) Ω V) (j : V →+ F)
    (hall : ∀ (m : ℕ) (B : Module.Basis (Fin m) Ω V), LinearIndependent Ω' fun k => j (B k))
    {n : ℕ} (b : Fin n → V) (hb : LinearIndependent Ω b) : LinearIndependent Ω' fun k => j (b k) := by
  have hs : LinearIndepOn Ω id (Set.range b) := hb.linearIndepOn_id
  let B := Module.Basis.extend hs
  haveI : Module.Finite Ω V := Module.Finite.of_basis b₁
  haveI := Module.Finite.finite_basis B
  let eq := Finite.equivFin (hs.extend (Set.subset_univ _))
  have h := (hall _ (B.reindex eq)).comp
    (fun k => eq ⟨b k, hs.subset_extend _ (Set.mem_range_self k)⟩)
    (fun a c hac => hb.injective (congrArg Subtype.val (eq.injective hac)))
  convert h using 2 with k
  simp only [Function.comp, B, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.extend_apply_self]
end GlobalTheory.CompanionTheory.Ar.LiePull
