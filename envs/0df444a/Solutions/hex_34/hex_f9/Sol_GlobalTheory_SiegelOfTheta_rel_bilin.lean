-- Prove2me | solution 1 for GlobalTheory.SiegelOfTheta.rel_bilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:29:59.560079+00:00
-- url     : https://prove2.me/submissions/636ca9cd-6329-42de-a35e-61dc04c9f78b

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_60.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedOfChart
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticFormBasisChange
import Theorems.hex_de.hex_4c.Thm_GlobalTheory_SiegelOfTheta_rel_prod
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SiegelOfTheta
open GlobalTheory.CechPic
variable {G U : Type} [CommGroup G] [CommGroup U]
namespace GlobalTheory.SiegelOfTheta
theorem _root_.solution (R : G → G → U → Prop) (h₁ : R 1 1 1) (h₀ : ∀ x y c, R x y c → R 1 y 1)
    (hm : ∀ x x' y c c', R x y c → R x' y c' → R (x * x') y (c * c')) (hs : ∀ x y c, R x y c → R y x c⁻¹)
    {k : ℕ} (hk : 1 ≤ k) {z : U} (hz : z ^ k = 1) {I : Type} [Fintype I] (p : I → G) (hp : ∀ i, p i ^ k = 1)
    (ω : I → I → ℤ) (h : ∀ i j, R (p i) (p j) (z ^ ω i j)) (a b : I → ℤ) :
    R (∏ i, p i ^ a i) (∏ j, p j ^ b j) (z ^ ∑ i, ∑ j, a i * b j * ω i j) := by
  have e₁ : ∀ j, R (∏ i, p i ^ a i) (p j) (z ^ ∑ i, a i * ω i j) := fun j =>
    rel_prod (fun x c => R x (p j) c) (h₀ _ _ _ (h j j)) (fun _ _ _ _ => hm _ _ _ _ _) hk hz p hp _ (fun i => h i j) a
  have e₀ : R (∏ i, p i ^ a i) 1 (z ^ ∑ i, a i * 0) :=
    rel_prod (fun x c => R x 1 c) h₁ (fun _ _ _ _ => hm _ _ _ _ _) hk hz p hp _
      (fun i => by simpa using hs _ _ _ (h₀ _ _ _ (h i i))) a
  have e₂ := rel_prod (fun y c => R y (∏ i, p i ^ a i) c) (by simpa using hs _ _ _ e₀)
    (fun _ _ _ _ => hm _ _ _ _ _) hk hz p hp (fun j => -∑ i, a i * ω i j)
    (fun j => by simpa using hs _ _ _ (e₁ j)) b
  have e₃ := hs _ _ _ e₂
  rw [← zpow_neg] at e₃
  convert e₃ using 2
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_neg, neg_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end GlobalTheory.SiegelOfTheta
