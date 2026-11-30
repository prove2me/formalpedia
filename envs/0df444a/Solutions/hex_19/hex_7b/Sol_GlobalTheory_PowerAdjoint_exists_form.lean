-- Prove2me | solution 1 for GlobalTheory.PowerAdjoint.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:05:10.868865+00:00
-- url     : https://prove2.me/submissions/226aa3d6-2965-44ea-9b01-c9b2f47b7667

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_90.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegPreBundleMulLeft
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerIntegerMatrixPrimitiveAdjoint
import Theorems.hex_aa.hex_68.Thm_GlobalTheory_PowerAdjoint_form_polar
import Theorems.hex_81.hex_d9.Thm_GlobalTheory_PowerAdjoint_exists_biadditive
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PowerAdjoint
open GlobalTheory.CechPic
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B]
namespace GlobalTheory.PowerAdjoint
theorem _root_.solution {P : LB (G2 B).left} (hP : P.IsLB) (hs : LBIso P (P.pull (lift (snd B B) (fst B B)).left))
    (T : Over S) (hb : ∀ x x' y : T ⟶ B, ∃ t : LB.Gen (LB.LinComb P (K := Fin 3)
      ![(lift (x * x') y).left, (lift x y).left, (lift x' y).left] ![1, -1, -1]), t.IsGen)
    {Q : Over S} [GrpObj Q] [IsCommMonObj Q] {n : Type} [Fintype n] (pr : n → (Q ⟶ B)) (hpr : ∀ u, IsMonHom (pr u))
    {L : LB Q.left} (hL : L.IsLB) (W : Matrix n n ℤ)
    (hW : LBIso L (LB.LinComb P (K := n × n) (fun uv => (lift (pr uv.1) (pr uv.2)).left) (fun uv => W uv.1 uv.2))) :
    ∃ β : Additive (T ⟶ B) →+ Additive (T ⟶ B) →+ Pic T.left,
      (∀ x : T ⟶ Q, pull x.left (cls L hL) =
        form β W (fun u => .ofMul (x ≫ pr u)) (fun u => .ofMul (x ≫ pr u))) ∧
      ∀ (x y : T ⟶ Q) hh, cls (cubeLB Q ![x, y] L) hh =
        form β (W + W.transpose) (fun u => .ofMul (x ≫ pr u)) (fun u => .ofMul (y ≫ pr u)) := by
  obtain ⟨β, hβs, hβ⟩ := exists_biadditive hP hs T hb
  have hpt : ∀ x : T ⟶ Q, pull x.left (cls L hL) =
      form β W (fun u => .ofMul (x ≫ pr u)) (fun u => .ofMul (x ≫ pr u)) := by
    intro x
    rw [(cls_eq_iff hL (LB.isLB_linComb hP _ _)).2 hW, cls_linComb hP, map_sum, Fintype.sum_prod_type]
    simp only [form]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [map_zsmul, ← pull_comp, ← Over.comp_left, comp_lift, hβ]
  refine ⟨β, hpt, fun x y hh => ?_⟩
  have hxy : (fun u => Additive.ofMul ((x * y) ≫ pr u)) =
      (fun u => Additive.ofMul (x ≫ pr u)) + fun u => Additive.ofMul (y ≫ pr u) := by
    funext u
    have := hpr u
    simp [MonObj.mul_comp]
  have h1 : (fun u => Additive.ofMul ((1 : T ⟶ Q) ≫ pr u)) = 0 := by
    funext u
    have := hpr u
    simp [MonObj.one_comp]
  rw [cls_cube_two hL x y hh, lam, hpt, hpt, hpt, hpt, hxy, h1]
  exact form_polar β hβs W _ _
end GlobalTheory.PowerAdjoint
