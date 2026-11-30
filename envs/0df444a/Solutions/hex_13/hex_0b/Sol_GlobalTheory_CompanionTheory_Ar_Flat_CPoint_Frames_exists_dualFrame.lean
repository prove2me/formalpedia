-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames.exists_dualFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:18.423541+00:00
-- url     : https://prove2.me/submissions/d2b9c2b4-b881-4305-9f4a-238f3e1aa94c

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_60.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigProjMemOfFree
import Definitions.hex_5c.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeEigenDecompositionLocal
import Theorems.hex_c5.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_eigProj_act
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
variable {E : Type} [Field E] [NumberField E] {Ω Vs : Type} [Field Ω] [AddCommGroup Vs] [Module Ω Vs]
  {ρ : 𝓞 E →+* Module.End Ω Vs} {ρH : 𝓞 E →+* Module.End Ω (Vs × Module.Dual Ω Vs)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
theorem _root_.solution {q : ℕ} {b : Fin q → Vs} (hb : LinearIndependent Ω b) {τ : E →+* Ω}
    (hspan : Submodule.span Ω (Set.range b) = HT.eigSp ρ τ) :
    ∃ f : Fin q → Module.Dual Ω Vs, (∀ x, HT.eigProj ρ τ x = ∑ j, f j x • b j) ∧
      (∀ j j', f j (b j') = if j = j' then 1 else 0) ∧ (∀ j, f j ∘ₗ HT.eigProj ρ τ = f j) ∧
      ∀ j (c : 𝓞 E), f j ∘ₗ ρ c = τ (c : E) • f j := by
  classical
  let B := Module.Basis.span hb
  let π : Vs →ₗ[Ω] Submodule.span Ω (Set.range b) := (HT.eigProj ρ τ).codRestrict _ fun x => by
    rw [hspan]
    exact HT.LatBasic.eigProj_mem ρ τ x
  have hπ : ∀ x, ((π x : Submodule.span Ω (Set.range b)) : Vs) = HT.eigProj ρ τ x := fun x => rfl
  have hfix : ∀ x ∈ HT.eigSp ρ τ, HT.eigProj ρ τ x = x := fun x hx => HT.LatBasic.eigProj_of_mem hx
  have h3 : ∀ j, (B.coord j ∘ₗ π) ∘ₗ HT.eigProj ρ τ = B.coord j ∘ₗ π := fun j => by
    ext x
    have : π (HT.eigProj ρ τ x) = π x := Subtype.ext (hfix _ (HT.LatBasic.eigProj_mem ρ τ x))
    simp [this]
  refine ⟨fun j => B.coord j ∘ₗ π, fun x => ?_, fun j j' => ?_, h3, fun j c => ?_⟩
  · have h1 := congrArg Subtype.val (B.sum_repr (π x))
    rw [hπ] at h1
    rw [← h1, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [B, Module.Basis.span_apply]
  · have h1 : π (b j') = B j' := Subtype.ext (by
      rw [hπ, Module.Basis.span_apply]
      exact hfix _ (hspan ▸ Submodule.subset_span ⟨j', rfl⟩))
    simp [h1, Finsupp.single_apply, eq_comm]
  · ext x
    have h1 := LinearMap.congr_fun (h3 j) (ρ c x)
    rw [LinearMap.comp_apply, HodgeDeterminantLattice.eigProj_act, map_smul, ← LinearMap.comp_apply (B.coord j ∘ₗ π), h3] at h1
    simpa using h1.symm
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
