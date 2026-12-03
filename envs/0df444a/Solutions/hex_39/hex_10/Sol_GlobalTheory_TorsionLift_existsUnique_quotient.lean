-- Prove2me | solution 1 for GlobalTheory.TorsionLift.existsUnique_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:12:06.934915+00:00
-- url     : https://prove2.me/submissions/f9c80b05-acb1-444f-a0c6-1adf50a7adb4

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteOfIsClosedSplitTorusOfPowEqOne
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Theorems.hex_a5.hex_fb.Thm_GlobalTheory_TorsionLift_existsUnique_of_ker
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_ff.hex_8a.Thm_GlobalTheory_sqZero_reduction_of_isLocalRing
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap spMap_left spMap_comp spMap_id)
open IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorsionLift
variable {R : Type} [CommRing R] [IsLocalRing R] (G : Over (Spec (CommRingCat.of R))) [GrpObj G]
  [IsCommMonObj G] [Smooth G.hom]
namespace GlobalTheory.TorsionLift
theorem _root_.solution {A : Type} [CommRing A] [Algebra R A] (J : Ideal A) (hJ : J ^ 2 = ⊥)
    {N : ℕ} (hN : IsUnit (N : A)) (y₀ : sp (R₀ := R) (A ⧸ J) ⟶ G) (hy₀ : y₀ ^ N = 1) :
    ∃! y : sp A ⟶ G, y ^ N = 1 ∧ spMap (Ideal.Quotient.mkₐ R J) ≫ y = y₀ := by
  obtain ⟨n, hn⟩ := sqZero_reduction_of_isLocalRing (R := R) G
  obtain ⟨⟨e⟩, hsurj, -⟩ := hn A J hJ
  have hbij : Function.Bijective fun c : Fin n → J => N • c := by
    have h := MulAction.bijective (β := Fin n → J) hN.unit
    convert h using 1
    funext c
    rw [Units.smul_def, IsUnit.unit_spec, Nat.cast_smul_eq_nsmul]
  have key : ∀ z : SqZero.redKer (R := R) G J,
      e (Additive.ofMul (z ^ N)) = N • e (Additive.ofMul z) := fun z => by
    rw [ofMul_pow, map_nsmul]
  have h := existsUnique_of_ker (SqZero.pointsMap G (Ideal.Quotient.mkₐ R J))
    (fun z => by
      obtain ⟨y, hy⟩ := hsurj z
      exact ⟨y, by rw [SqZero.ptsMap_apply]; exact hy⟩)
    (N := N) ?_ y₀ hy₀
  · simpa only [SqZero.ptsMap_apply] using h
  · show Function.Bijective fun z : SqZero.redKer (R := R) G J => z ^ N
    refine ⟨fun z w hzw => ?_, fun w => ?_⟩
    · have h1 : N • e (Additive.ofMul z) = N • e (Additive.ofMul w) := by
        rw [← key, ← key]
        exact congrArg (fun u => e (Additive.ofMul u)) hzw
      exact Additive.ofMul.injective (e.injective (hbij.1 h1))
    · obtain ⟨c, hc⟩ := hbij.2 (e (Additive.ofMul w))
      refine ⟨Additive.toMul (e.symm c), ?_⟩
      apply Additive.ofMul.injective
      apply e.injective
      show e (Additive.ofMul (Additive.toMul (e.symm c) ^ N)) = _
      rw [key]
      simpa using hc
end GlobalTheory.TorsionLift
