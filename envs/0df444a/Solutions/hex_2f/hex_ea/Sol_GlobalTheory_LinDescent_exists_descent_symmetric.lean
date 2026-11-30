-- Prove2me | solution 1 for GlobalTheory.LinDescent.exists_descent_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:09:53.155897+00:00
-- url     : https://prove2.me/submissions/45d36227-17fe-4d26-9fe1-603a2cac33e8

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_5c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDescentSymmetricLinearisedBundle
import Theorems.hex_b5.hex_ee.Thm_GlobalTheory_LinDescent_exists_descent_compat_of_galois
import Theorems.hex_fb.hex_7f.Thm_GlobalTheory_LinDescent_descend_iso
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c9.hex_21.Thm_GlobalTheory_LinDescent_comp_transl
import Theorems.hex_00.hex_57.Thm_GlobalTheory_LinDescent_exists_local_section
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.LinDescent
namespace GlobalTheory.LinDescent
theorem _root_.solution :
    ∀ (S : Scheme.{0}) (A B : Over S) [GrpObj A] [GrpObj B] [IsCommMonObj A] [IsCommMonObj B] (ψ : A ⟶ B) (C : Type) [CommGroup C] [Finite C] (i : C →* (𝟙_ (Over S) ⟶ A)) (L : LB A.left), L.IsLB → IsMonHom ψ → IsFinite ψ.left → Etale ψ.left → Surjective ψ.left → (∀ c, i c ≫ ψ = 1) → (∀ (k : Type) [Field k] [IsAlgClosed k] (t : Sp k ⟶ S), (∀ x : Over.mk t ⟶ A, x ≫ ψ = 1 ↔ ∃ c, x = toUnit _ ≫ i c) ∧ ∀ c, toUnit (Over.mk t) ≫ i c = 1 → c = 1) → ∀ (u : ∀ c, LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 A.left, ((toUnit A ≫ i c) * 𝟙 A).left] ![1, -1])) (j : LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 A.left, (GrpObj.inv : A ⟶ A).left] ![1, -1])), ((∀ c, (u c).IsGen) ∧ (∀ c c', LB.Gen.Corr L _ _ _ _ (u (c * c')) (LB.mulGen L _ _ _ _ (u c) (LB.pullGen L _ _ (u c') ((toUnit A ≫ i c) * 𝟙 A).left))) ∧ j.IsGen ∧ ∀ c (T : Over S) (x : T ⟶ A) (z : T.left) (J), Good L z J → val (u c) x.left z J * val j ((toUnit T ≫ i c) * x).left z J = val j x.left z J * val (u c⁻¹) (x⁻¹).left z J) → ∃ M : LB B.left, M.IsLB ∧ LBIso L (M.pull ψ.left) ∧ LBIso M (M.pull (GrpObj.inv : B ⟶ B).left) := by
  rintro S A B _ _ _ _ ψ C _ _ i L hL hψ _ _ _ hi hk u j ⟨hu, hc, hj, huj⟩
  have hπ : ∀ c, ((toUnit A ≫ i c) * 𝟙 A).left ≫ ψ.left = ψ.left := fun c => by
    rw [← Over.comp_left, MonObj.mul_comp, Category.assoc, hi, MonObj.comp_one, _root_.one_mul,
      Category.id_comp]
  have hT : LocTransitive (fun c => ((toUnit A ≫ i c) * 𝟙 A).left) ψ.left := fun Z g₁ g₂ e z => by
    let Z' : Over S := Over.mk (g₂ ≫ A.hom)
    let k₂ : Z' ⟶ A := Over.homMk g₂ rfl
    let k₁ : Z' ⟶ A := Over.homMk g₁ (by
      change g₁ ≫ A.hom = g₂ ≫ A.hom
      rw [← Over.w ψ, reassoc_of% e])
    have e' : k₁ ≫ ψ = k₂ ≫ ψ := Over.OverMorphism.ext e
    obtain ⟨c, W, a, ha, ⟨w, hw⟩, h⟩ := exists_local_section ψ i hi
      (fun k _ _ t x hx => ((hk k t).1 x).1 hx) (k₁ * k₂⁻¹)
      (by rw [MonObj.mul_comp, GrpObj.inv_comp, e', mul_inv_cancel]) z
    rw [MonObj.comp_mul, GrpObj.comp_inv, mul_inv_eq_iff_eq_mul, ← comp_transl] at h
    exact ⟨c, W.left, a.left, ha, w, hw, congrArg (·.left) h⟩
  have hinv : ∀ {T : Over S} (x : T ⟶ A), x ≫ GrpObj.inv = x⁻¹ := fun x => rfl
  obtain ⟨M, hM, w, hw, hw'⟩ := exists_descent_compat_of_galois
    (t := fun c => ((toUnit A ≫ i c) * 𝟙 A).left) hL (by
      beta_reduce
      rw [map_one, MonObj.comp_one, _root_.one_mul, Over.id_left])
    (fun c c' => by
      rw [← Over.comp_left, comp_transl, ← _root_.mul_assoc, ← MonObj.comp_mul, ← map_mul,
        mul_comm c']) hπ hT (fun k _ _ r c c' e => by
      let x : Over.mk (r ≫ A.hom) ⟶ A := Over.homMk r rfl
      have e' : x ≫ ((toUnit A ≫ i c) * 𝟙 A) = x ≫ ((toUnit A ≫ i c') * 𝟙 A) :=
        Over.OverMorphism.ext e
      rw [comp_transl, comp_transl, mul_left_inj, ← mul_inv_eq_one, ← GrpObj.comp_inv,
        ← MonObj.comp_mul, ← map_inv, ← map_mul] at e'
      exact mul_inv_eq_one.1 ((hk k _).2 _ e')) hu hc
  refine ⟨M, hM, ⟨w, hw⟩, descend_iso hL hπ hT hw hw' ?_ (fun c => c⁻¹) (fun c => ?_) hj
    fun c Z r z J hJ => ?_⟩
  · rw [← Over.comp_left, ← Over.comp_left, GrpObj.inv_hom]
  · rw [← Over.comp_left, ← Over.comp_left, comp_transl, hinv, map_inv, GrpObj.comp_inv, mul_inv,
      ← hinv (𝟙 A), Category.id_comp]
  · let x : Over.mk (r ≫ A.hom) ⟶ A := Over.homMk r rfl
    have := huj c _ x z J hJ
    rw [← comp_transl x (i c), ← hinv x] at this
    exact this
end GlobalTheory.LinDescent
