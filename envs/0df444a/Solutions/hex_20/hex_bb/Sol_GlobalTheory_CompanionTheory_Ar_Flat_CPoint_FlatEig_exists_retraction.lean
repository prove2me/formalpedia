-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig.exists_retraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:21:15.094604+00:00
-- url     : https://prove2.me/submissions/3ea40135-c799-4828-bfa5-a7984cead71e

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_d0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FractionFieldEigenBasisDescends

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {M : Type}
    [AddCommGroup M] [Module O M] [Module.Finite O M] (N : Submodule O M)
    (hN : ∀ (c : O) (x : M), c ≠ 0 → c • x ∈ N → x ∈ N) :
    ∃ r : M →ₗ[O] N, r ∘ₗ N.subtype = LinearMap.id := by
  haveI : NoZeroSMulDivisors O (M ⧸ N) := by
    refine ⟨fun {c y} h => ?_⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N y
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
      exact (Submodule.Quotient.mk_eq_zero N).2 (hN c x hc h)
  haveI : Module.Free O (M ⧸ N) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  refine ⟨LinearMap.codRestrict N (LinearMap.id - s ∘ₗ N.mkQ) ?_, ?_⟩
  · intro x
    have h1 : N.mkQ (s (N.mkQ x)) = N.mkQ x := LinearMap.congr_fun hs _
    refine (Submodule.Quotient.mk_eq_zero N).1 ?_
    change N.mkQ (x - s (N.mkQ x)) = 0
    rw [map_sub, h1, sub_self]
  · refine LinearMap.ext fun y => Subtype.ext ?_
    have h0 : N.mkQ (y : M) = 0 := (Submodule.Quotient.mk_eq_zero N).2 y.2
    change (y : M) - s (N.mkQ y) = y
    rw [h0, map_zero, sub_zero]
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig
