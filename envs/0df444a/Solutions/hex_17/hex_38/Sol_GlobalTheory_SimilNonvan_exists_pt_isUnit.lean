-- Prove2me | solution 1 for GlobalTheory.SimilNonvan.exists_pt_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:55:23.497079+00:00
-- url     : https://prove2.me/submissions/f0e2f1b4-a307-4814-9caa-e2f46e6b60ab

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_18.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPointThetaPullbacksIsUnit
import Theorems.hex_92.hex_61.Thm_GlobalTheory_SimilNonvan_isUnit_gs_of_mem
import Theorems.hex_ee.hex_c4.Thm_GlobalTheory_SimilNonvan_mul_transpose_eq
import Theorems.hex_7d.hex_94.Thm_GlobalTheory_SimilNonvan_exists_pt_mem
import Theorems.hex_19.hex_6e.Thm_GlobalTheory_SimilNonvan_exists_pow_eq
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilNonvan
variable {K : Type} [Field K] [IsAlgClosed K]
namespace GlobalTheory.SimilNonvan
theorem _root_.solution : Out.Laws → ∀ (K : Type) [Field K] [IsAlgClosed K] (x : KeyIn K) (m : ℕ) (al : Matrix (Fin 4) (Fin 4) ℤ) (ξ : Fin 4 → Pt x), (m : K) ≠ 0 → al.transpose * al = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) → ∃ y : 𝟙_ (Over (Sp K)) ⟶ Out.powObj x.P.A 4, ∀ (p : (𝟙_ (Over (Sp K))).left) J, Good x.P.L p J → ∀ r, IsUnit (gs (y.left ≫ (alMap x al r (ξ r)).left) p (x.P.L.U (J (y.left ≫ (alMap x al r (ξ r)).left))) (x.th.f (J (y.left ≫ (alMap x al r (ξ r)).left)))) := by
  intro laws K _ _ x m al ξ hm hal
  have hm0 : m ≠ 0 := by rintro rfl; exact hm Nat.cast_zero
  have hal' := mul_transpose_eq (Int.natCast_ne_zero.2 hm0) hal
  haveI := x.P.isAb.comm
  obtain ⟨z, hz⟩ := exists_pt_mem x
  choose u hu using fun r => exists_pow_eq laws.mulN x hm0 (z * (ξ r)⁻¹)
  let v : Fin 4 → Pt x := fun c => ∏ r', u r' ^ al r' c
  let y : 𝟙_ (Over (Sp K)) ⟶ Out.powObj x.P.A 4 := (Out.powIsLimit x.P.A 4).lift (Fan.mk _ v)
  have hy : ∀ c, y ≫ Out.powPr x.P.A c = v c := fun c => (Out.powIsLimit x.P.A 4).fac (Fan.mk _ v) ⟨c⟩
  have key : ∀ r, y ≫ alMap x al r (ξ r) = z := fun r => by
    have e₁ : y ≫ alMap x al r (ξ r) = (∏ c, v c ^ al r c) * ξ r := by
      have e₀ : y ≫ toUnit _ = 𝟙 _ := toUnit_unique _ _
      simp only [alMap, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, MonObj.comp_mul,
        GrpObj.comp_zpow, MonObj.comp_one, hy, reassoc_of% e₀, Fin.prod_univ_succ, Fin.prod_univ_zero]
    have e₂ : ∏ c, v c ^ al r c = u r ^ m := by
      simp only [v, ← Finset.prod_zpow, ← zpow_mul]
      rw [Finset.prod_comm]
      have e₃ : ∀ r', ∏ c, u r' ^ (al r' c * al r c) = if r' = r then u r' ^ m else 1 := fun r' => by
        have h := congrFun (congrFun hal' r') r
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
        rw [Fin.sum_univ_four] at h
        rw [Fin.prod_univ_four, ← zpow_add, ← zpow_add, ← zpow_add, h]
        split_ifs <;> simp
      simp only [e₃, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    rw [e₁, e₂, hu, inv_mul_cancel_right]
  refine ⟨y, fun p J hJ r => ?_⟩
  refine isUnit_gs_of_mem x.th _ p (hJ _) ?_
  have e : y.left ≫ (alMap x al r (ξ r)).left = z.left := congrArg (·.left) (key r)
  rw [e]
  exact hz p
end GlobalTheory.SimilNonvan
