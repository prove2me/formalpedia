-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:21:24.516881+00:00
-- url     : https://prove2.me/submissions/eb96de16-b458-468a-992c-cd18fb563e86

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_81.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeExtendScalars
import Theorems.hex_cb.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsIso_refl
import Theorems.hex_c6.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_refl
import Theorems.hex_05.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_prod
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
variable {Ω Vs : Type} [Field Ω] [AddCommGroup Vs] [Module Ω Vs] {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
theorem _root_.solution (ℓ : Fin g → Vs) (hli : LinearIndependent Ω ℓ) (hsp : Submodule.span Ω (Set.range ℓ) = ⊤)
    (R : Subring Ω) (HL : Submodule R (Vs × Module.Dual Ω Vs))
    (hfst : HL.map ((LinearMap.fst Ω Vs (Module.Dual Ω Vs)).restrictScalars R) = Submodule.span R (Set.range ℓ)) :
    ∃ (b : Module.Basis (Fin g) Ω Vs) (B : Module.Basis (Fin g ⊕ Fin g) Ω (Vs × Module.Dual Ω Vs)),
      (⇑b = ℓ) ∧ (∀ i, B (Sum.inl i) ∈ HL ∧ (B (Sum.inl i)).1 = ℓ i) ∧
      (∀ i, B (Sum.inr i) = (0, b.coord i)) ∧
      (∀ h i, B.repr h (Sum.inl i) = b.repr h.1 i) ∧
      (∀ f i, B.repr ((0 : Vs), f) (Sum.inr i) = f (ℓ i)) := by
  let b : Module.Basis (Fin g) Ω Vs := Module.Basis.mk hli hsp.ge
  have hb : ⇑b = ℓ := Module.Basis.coe_mk hli hsp.ge
  have hl : ∀ i, ∃ y ∈ HL, y.1 = ℓ i := fun i => by
    have : ℓ i ∈ HL.map ((LinearMap.fst Ω Vs (Module.Dual Ω Vs)).restrictScalars R) := by
      rw [hfst]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨y, hy, e⟩ := this
    exact ⟨y, hy, e⟩
  choose y hy hy1 using hl
  let Λ : Vs →ₗ[Ω] Module.Dual Ω Vs := b.constr Ω (fun i => (y i).2)
  let S : (Vs × Module.Dual Ω Vs) ≃ₗ[Ω] (Vs × Module.Dual Ω Vs) :=
    LinearEquiv.skewProd (LinearEquiv.refl Ω Vs) (LinearEquiv.refl Ω (Module.Dual Ω Vs)) Λ
  have hS : ∀ p, S p = (p.1, p.2 + Λ p.1) := fun p => rfl
  have hSs : ∀ p, S.symm p = (p.1, p.2 - Λ p.1) := fun p => by
    apply S.injective
    rw [S.apply_symm_apply, hS]
    simp
  have hΛ : ∀ i, Λ (b i) = (y i).2 := fun i => b.constr_basis Ω _ i
  let B := (b.prod b.dualBasis).map S
  have hBl : ∀ i, B (Sum.inl i) = y i := fun i => by
    simp only [B, Module.Basis.map_apply, hS, Module.Basis.prod_apply, Sum.elim_inl]
    have h' : Λ (ℓ i) = (y i).2 := hb ▸ hΛ i
    simp [h', hb, hy1, Prod.ext_iff]
  refine ⟨b, B, hb, fun i => ?_, fun i => ?_, fun h i => ?_, fun f i => ?_⟩
  · rw [hBl]; exact ⟨hy i, hy1 i⟩
  · simp only [B, Module.Basis.map_apply, hS, Module.Basis.prod_apply, Sum.elim_inr]
    simp
  · simp only [B, Module.Basis.map_repr, LinearEquiv.trans_apply, hSs]
    simp
  · simp only [B, Module.Basis.map_repr, LinearEquiv.trans_apply, hSs]
    simp [hb]
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
