-- Prove2me | solution 1 for GlobalTheory.UnifPoint.exists_fibre_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:58:41.586568+00:00
-- url     : https://prove2.me/submissions/fb2648ef-72e3-470d-bb43-f95ecbb8dc3c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_67.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqIffIsometry
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_17.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PointEqIffIsometry
import Theorems.hex_7a.hex_5e.Thm_GlobalTheory_UnifPoint_exists_linearEquiv_of_period
import Theorems.hex_15.hex_95.Thm_GlobalTheory_UnifPoint_exists_pointEquiv
import Theorems.hex_87.hex_ba.Thm_GlobalTheory_UnifPoint_weilIs_congr
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.UnifPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S : Scheme.{0}} {g : ℕ}
namespace GlobalTheory.UnifPoint
theorem _root_.solution {t : SAB H S} {y : Sp ℂ ⟶ S} {t₁ : SAB H (Sp ℂ)} (m : SABMap t₁ t y)
    {D : Datum H} {ty : Fin g → (E →+* ℂ)} {P : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty P)
    {e : (Fin g → ℂ) → (Over.mk y ⟶ t.G)} (he : IsExp e) (hr : ReadsPeriods t unitOn D ty P e) :
    ∃ e₁ : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ t₁.G), (∀ z, (e₁ z).left ≫ m.φ = (e z).left) ∧
      (∀ z w, e₁ (z + w) = e₁ z * e₁ w) ∧ Function.Surjective e₁ ∧ ReadsPeriods t₁ unitOn D ty P e₁ ∧
      ∀ (g₀ : ℕ) (u : HolUnif t₁.G t₁.PP.L g₀), ∃ h : (Fin g₀ → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ z, e₁ (h z) = u.ex z := by
  obtain ⟨β, hβ⟩ := exists_pointEquiv m.cart
  have hiso : LBIso t₁.PP.L (t.PP.L.pull m.cm.F) := by
    obtain ⟨w, hw, -⟩ := m.lin
    exact ⟨w, hw⟩
  refine ⟨fun z => β.symm (e z), ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have h1 := hβ (β.symm (e z))
    rw [MulEquiv.apply_symm_apply] at h1
    exact h1.symm
  · intro z w
    simp only [he.1 z w, map_mul]
  · intro x
    obtain ⟨z, hz⟩ := he.2.1 (β x)
    exact ⟨z, by simp [hz]⟩
  · refine ⟨fun z => ?_, fun a z => ?_, fun k a a₂ c hk hc => ?_⟩
    · rw [MulEquiv.map_eq_one_iff]
      exact hr.1 z
    · apply β.injective
      rw [MulEquiv.apply_symm_apply, hr.2.1 a z]
      apply Over.OverMorphism.ext
      rw [hβ, Over.comp_left, Over.comp_left, Category.assoc, m.act a, ← Category.assoc, ← hβ,
        MulEquiv.apply_symm_apply]
    · have H := hr.2.2 k a a₂ c hk hc
      have hL : t.PP.L.IsLB := t.PP.isLB
      have hL₁ : t₁.PP.L.IsLB := t₁.PP.isLB
      let T : Over (Sp ℂ) := 𝟙_ (Over (Sp ℂ))
      have hy : y = T.hom ≫ y := (Category.id_comp y).symm
      let lift : (Over.mk y ⟶ t.G) → (Over.mk (T.hom ≫ y) ⟶ t.G) := fun x =>
        Over.homMk x.left (by simp [T])
      rw [GlobalTheory.weilIs_grpPullback_of_comm S (Sp ℂ) t.G t₁.G y m.cm.F t.PP.L t₁.PP.L hL hL₁ m.cart hiso T (k : ℤ)
        _ _ (lift (e ((k : ℂ)⁻¹ • P a))) (lift (e ((k : ℂ)⁻¹ • P a₂))) (unitOn c)
        (by rw [← hβ, MulEquiv.apply_symm_apply]; rfl) (by rw [← hβ, MulEquiv.apply_symm_apply]; rfl)]
      exact weilIs_congr hy rfl rfl H
  · intro g₀ u
    have hc : {z | β (u.ex z) = 1}.Countable := by
      have := u.discrete
      have : Countable u.Λ := (TopologicalSpace.separableSpace_iff_countable).mp inferInstance
      have h2 : {z | β (u.ex z) = 1} = (u.Λ : Set (Fin g₀ → ℂ)) := by
        ext z
        simp only [Set.mem_ofPred_eq, MulEquiv.map_eq_one_iff, SetLike.mem_coe]
        exact u.ker z
      rw [h2]
      exact Set.countable_coe_iff.mp this
    have hhol : IsHolTo Set.univ (fun z => (β (u.ex z)).left) := by
      unfold IsHolTo
      intro U f
      have h1 := u.hol (m.cm.F ⁻¹ᵁ U) ((m.cm.F.app U).hom f)
      simp only [hβ, Set.mem_univ, true_and]
      exact h1
    obtain ⟨h, hh⟩ := exists_linearEquiv_of_period hP he hr.1 (e₀ := fun z => β (u.ex z))
      (fun z w => by simp only [u.ex_add, map_mul]) (β.surjective.comp u.ex_onto) hhol hc
    exact ⟨h, fun z => by rw [MulEquiv.symm_apply_eq]; exact hh z⟩
end GlobalTheory.UnifPoint
