-- Prove2me | Definitions.hex_d4.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RgProd
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_RgProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:21:25.440701+00:00
-- url     : https://prove2.me/theorems/d424f9d1-94df-5858-8471-6bcda4e500d7
-- title:
--   Rg Prod
-- statement:
--   Definitions and structural lemmas for Rg Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RgProd.lean

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace PositivityTheory.HtPt.Rg
open scoped TensorProduct
section
variable {R : Type} [CommRing R] {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [GrpObj G']
theorem pow_eq_one_iff' {X : Over (Spec (CommRingCat.of R))} (z : X ⟶ G ⊗ G') (p : ℕ) :
    z ^ p = 1 ↔ (z ≫ fst G G') ^ p = 1 ∧ (z ≫ snd G G') ^ p = 1 := by
  have key : z ^ p = lift ((z ≫ fst G G') ^ p) ((z ≫ snd G G') ^ p) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.pow_comp]
  have one : (1 : X ⟶ G ⊗ G') = lift 1 1 := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.one_comp]
  rw [key, one]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (· ≫ fst G G') h, by simpa using congrArg (· ≫ snd G G') h⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
theorem lift_right {A B S : Type} [CommRing A] [CommRing B] [CommRing S] [Algebra R A] [Algebra R B]
    [Algebra R S] (f : A →ₐ[R] S) (g : B →ₐ[R] S) (h : ∀ x y, Commute (f x) (g y)) :
    (Algebra.TensorProduct.lift f g h).comp Algebra.TensorProduct.includeRight = g :=
  Algebra.TensorProduct.lift_comp_includeRight f g h
variable {p : ℕ}
def prodPt (T : TorsRep G p) (T' : TorsRep G' p) : sp (R₀ := R) (T.A ⊗[R] T'.A) ⟶ G ⊗ G' :=
  lift (spMap (Algebra.TensorProduct.includeLeft : T.A →ₐ[R] T.A ⊗[R] T'.A) ≫ T.y)
    (spMap (Algebra.TensorProduct.includeRight : T'.A →ₐ[R] T.A ⊗[R] T'.A) ≫ T'.y)
theorem prodPt_iff (T : TorsRep G p) (T' : TorsRep G' p) {S : Type} [CommRing S] [Algebra R S]
    (φ : T.A ⊗[R] T'.A →ₐ[R] S) (z : sp (R₀ := R) S ⟶ G ⊗ G') :
    spMap φ ≫ prodPt T T' = z ↔
      spMap (φ.comp Algebra.TensorProduct.includeLeft) ≫ T.y = z ≫ fst G G' ∧
      spMap (φ.comp Algebra.TensorProduct.includeRight) ≫ T'.y = z ≫ snd G G' := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [prodPt, Category.assoc, lift_fst, ← Category.assoc, Chart.spMap_comp]
    · rw [prodPt, Category.assoc, lift_snd, ← Category.assoc, Chart.spMap_comp]
  · rintro ⟨h1, h2⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [prodPt, Category.assoc, lift_fst, ← Category.assoc, Chart.spMap_comp, h1]
    · rw [prodPt, Category.assoc, lift_snd, ← Category.assoc, Chart.spMap_comp, h2]
def prodRep (T : TorsRep G p) (T' : TorsRep G' p) : TorsRep (G ⊗ G') p where
  A := T.A ⊗[R] T'.A
  free := by
    have := T.free
    have := T'.free
    infer_instance
  fin := by
    have := T.fin
    have := T'.fin
    infer_instance
  y := prodPt T T'
  y_p := by
    rw [pow_eq_one_iff', prodPt, lift_fst, lift_snd, ← MonObj.comp_pow, ← MonObj.comp_pow, T.y_p, T'.y_p]
    exact ⟨MonObj.comp_one _, MonObj.comp_one _⟩
  univ := by
    intro S _ _ z hz
    rw [pow_eq_one_iff'] at hz
    obtain ⟨φ, hφ, uφ⟩ := T.univ S _ hz.1
    obtain ⟨ψ, hψ, uψ⟩ := T'.univ S _ hz.2
    refine ⟨Algebra.TensorProduct.lift φ ψ fun _ _ => Commute.all _ _, ?_, ?_⟩
    · show _ ≫ _ = _
      rw [prodPt_iff, Algebra.TensorProduct.lift_comp_includeLeft, lift_right]
      exact ⟨hφ, hψ⟩
    · intro χ hχ
      obtain ⟨h, h'⟩ := (prodPt_iff T T' χ z).1 hχ
      apply Algebra.TensorProduct.ext
      · rw [Algebra.TensorProduct.lift_comp_includeLeft]
        exact uφ _ h
      · exact (uψ _ h').trans (Algebra.TensorProduct.lift_comp_includeRight _ _ _).symm
end
end PositivityTheory.HtPt.Rg


