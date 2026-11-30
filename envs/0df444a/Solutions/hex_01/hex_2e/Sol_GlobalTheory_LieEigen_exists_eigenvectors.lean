-- Prove2me | solution 1 for GlobalTheory.LieEigen.exists_eigenvectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:27:00.711605+00:00
-- url     : https://prove2.me/submissions/3583c1c1-dd2b-41f6-93f2-3772eaf67971

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_54.hex_78.Thm_GlobalTheory_EigenSplit_isInternal_eigenSub
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LieEigen
open EigenSplit
namespace GlobalTheory.LieEigen
theorem _root_.solution {O R k I κ : Type} [CommRing O] [Module.Finite ℤ O] [CommRing R] [Field k]
    [Finite I] [Fintype κ] {σ : I → O →+* R} (hσ : IsSplitting σ) {n : ℕ}
    (ρ : O →+* Module.End R (Fin n → R)) (f : R →+* k) (ρk : O →+* Module.End k (Fin n → k))
    (hf : ∀ a x, f ∘ ρ a x = ρk a (f ∘ x)) (ty : κ → I)
    (hm : ∀ τ, Module.finrank k (eigenSub ρk (f.comp (σ τ))) = Nat.card {i // ty i = τ}) :
    ∃ x : κ → Fin n → R, (∀ i, x i ∈ eigenSub ρ (σ (ty i))) ∧
      ∃ b : Module.Basis κ k (Fin n → k), ∀ i, b i = f ∘ x i := by
  classical
  let _ := f.toAlgebra
  let F : (Fin n → R) →ₗ[R] (Fin n → k) := (Algebra.linearMap R k).compLeft (Fin n)
  have hb : IsBaseChange k F := IsBaseChange.finitePow (Fin n) (IsBaseChange.linearMap R k)
  have hs : ∀ τ, eigenSub ρk (f.comp (σ τ)) = Submodule.span k (F '' eigenSub ρ (σ τ)) := fun τ =>
    eigenSub_eq_span_of_factor (σ := σ) (ρ := ρ) (ρ' := ρk) (f := F) R hσ hf hb τ
  have key : ∀ τ, ∃ c : Module.Basis {i // ty i = τ} k (eigenSub ρk (f.comp (σ τ))),
      ∀ i, (c i : Fin n → k) ∈ F '' eigenSub ρ (σ τ) := fun τ => by
    obtain ⟨s, hs1, hs2, hs3⟩ := exists_linearIndependent k (F '' eigenSub ρ (σ τ))
    let c := (Module.Basis.span hs3).map
      (LinearEquiv.ofEq _ _ (by rw [Subtype.range_coe, hs2, hs]) : _ ≃ₗ[k] eigenSub ρk (f.comp (σ τ)))
    have : Finite s := Module.Finite.finite_basis c
    have hc : Nat.card s = Nat.card {i // ty i = τ} := by
      rw [← hm, Module.finrank_eq_nat_card_basis c]
    obtain ⟨e⟩ := Finite.card_eq.1 hc
    refine ⟨c.reindex e, fun i => hs1 ?_⟩
    simp [c, Module.Basis.span_apply]
  choose c hc using key
  choose x hx hx' using hc
  refine ⟨fun i => x (ty i) ⟨i, rfl⟩, fun i => hx _ _,
    ((isInternal_eigenSub (hσ.map f) ρk).collectedBasis c).reindex (Equiv.sigmaFiberEquiv ty),
    fun i => ?_⟩
  rw [Module.Basis.reindex_apply, DirectSum.IsInternal.collectedBasis_coe]
  exact (hx' _ _).symm
end GlobalTheory.LieEigen
