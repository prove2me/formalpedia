-- Prove2me | Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedAdjointRingActionScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedAdjointRingActionScheme
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:23:08.501538+00:00
-- url     : https://prove2.me/theorems/913bafd8-0288-4dde-af39-f697747db2a9
-- title:
--   Formally Unramified Adjoint Ring Action Scheme
-- statement:
--   Definitions and structural lemmas for Formally Unramified Adjoint Ring Action Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormallyUnramifiedAdjointRingActionScheme.lean

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_56.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfPullbackQuotientEq
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Theorems.hex_24.hex_30.Thm_GlobalTheory_EndLoc_IsRAct_toOAct_act
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_EndLoc_IsRAct_toRingAct_act
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toOAct_act
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toRingAct_act
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.EndLoc.ActUnr
section Chart
variable {X Y₁ Y₂ Z W : Scheme.{0}}
def chartPullPullAlong (L : LB X) (a₁ : Y₁ ⟶ X) (a₂ : Z ⟶ Y₁) (c₁ : Y₂ ⟶ X) (c₂ : W ⟶ Y₂) (h : Z ⟶ W)
    (e : a₂ ≫ a₁ = h ≫ c₂ ≫ c₁) : ChartPull ((L.pull a₁).pull a₂) ((L.pull c₁).pull c₂) h where
  idx J := fun _ _ => J PUnit.unit PUnit.unit
  le J y hy := by
    have h₁ := mem_pull.1 (mem_pull.1 hy)
    have h₂ : (a₂ ≫ a₁) y ∈ L.U (J PUnit.unit PUnit.unit) := by simpa using h₁
    rw [e] at h₂
    exact mem_pull.2 (mem_pull.2 (by simpa using h₂))
  g y J J' hj hj' := by
    have hc : ∀ K : PUnit → PUnit → L.ι, y ∈ ((L.pull a₁).pull a₂).U K →
        h y ∈ ((L.pull c₁).pull c₂).U (fun _ _ => K PUnit.unit PUnit.unit) := fun K hK => by
      have h₁ := mem_pull.1 (mem_pull.1 hK)
      have h₂ : (a₂ ≫ a₁) y ∈ L.U (K PUnit.unit PUnit.unit) := by simpa using h₁
      rw [e] at h₂
      exact mem_pull.2 (mem_pull.2 (by simpa using h₂))
    have l₁ := gm_pull_g (L.pull a₁) a₂ (𝟙 Z) y J J' hj hj'
    rw [Category.id_comp] at l₁
    have l₂ := gm_pull_g L a₁ a₂ y (J PUnit.unit) (J' PUnit.unit) (mem_pull.1 hj) (mem_pull.1 hj')
    have l₃ := gm_pull_g (L.pull c₁) c₂ h y (fun _ _ => J PUnit.unit PUnit.unit)
      (fun _ _ => J' PUnit.unit PUnit.unit) (hc J hj) (hc J' hj')
    have l₄ := gm_pull_g L c₁ (h ≫ c₂) y (fun _ => J PUnit.unit PUnit.unit) (fun _ => J' PUnit.unit PUnit.unit)
      (mem_pull.1 (hc J hj)) (mem_pull.1 (hc J' hj'))
    rw [l₁, l₂, l₃, l₄, e, Category.assoc]
end Chart
section Square
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {G : Over S} {B : Over S'} {φ : B.left ⟶ G.left}
def sqMap (w : φ ≫ G.hom = B.hom ≫ f) : (B ⊗ B).left ⟶ (G ⊗ G).left :=
  (lift (pushPt w (fst B B)) (pushPt w (snd B B))).left
end Square
section Act
variable {O : Type} [Ring O]
end Act
end GlobalTheory.EndLoc.ActUnr
namespace GlobalTheory.EndLoc
end GlobalTheory.EndLoc


