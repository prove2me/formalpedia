-- Prove2me | Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
-- name    : NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T02:02:32.210331+00:00
-- url     : https://prove2.me/theorems/14865298-a3ab-5ed4-8a8b-43c409dbe665
-- title:
--   Cup Product Powers
-- statement:
--   Definitions and structural lemmas for Cup Product Powers, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_5d.hex_e2.Thm_SphereOddDegree_cochainCup_naturality
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_26.hex_92.Thm_SphereOddDegree_cochainPullback_eval
import Theorems.hex_6f.hex_56.Thm_SphereOddDegree_cochain_ext
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainCup_one
attribute [local simp] SphereOddDegree.cochainCup_zero_left
attribute [local simp] SphereOddDegree.cochainCup_zero_right
attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero
attribute [local simp] SphereOddDegree.cochainOne_eval
attribute [local simp] SphereOddDegree.cochainPow_succ
attribute [local simp] SphereOddDegree.cochainPow_zero
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
namespace SphereOddDegree
structure GradedCupPullback (A : ℕ → Type*) where
  /-- The degreewise product `A p → A q → A (p+q)`. -/
  cup : ∀ {p q : ℕ}, A p → A q → A (p + q)
  /-- The degree-`0` unit. -/
  one : A 0
  /-- The degreewise pullback self-map. -/
  pull : ∀ {p : ℕ}, A p → A p
  /-- The pullback fixes the unit. -/
  pull_one : pull one = one
  /-- The pullback is multiplicative for the graded product. -/
  pull_cup : ∀ {p q : ℕ} (a : A p) (b : A q), pull (cup a b) = cup (pull a) (pull b)
namespace GradedCupPullback
variable {A : ℕ → Type*}
def pow (G : GradedCupPullback A) (x : A 1) : (n : ℕ) → A n
  | 0 => G.one
  | (n + 1) => G.cup (G.pow x n) x
end GradedCupPullback
@[simp] theorem cochainPullback_one {R : Type} [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y) :
    cochainPullback f 0 (cochainOne (R := R) (Z := Y)) = cochainOne (R := R) (Z := X) := by
  apply cochain_ext; intro σ
  rw [cochainPullback_eval, cochainOne_eval, cochainOne_eval]
noncomputable def cochainCupPullback {R : Type} [CommRing R] {X : TopCat.{0}} (f : X ⟶ X) :
    GradedCupPullback (fun p => singularCochainGroup R X p) where
  cup {p q} φ ψ := cochainCup p q φ ψ
  one := cochainOne
  pull {p} φ := cochainPullback f p φ
  pull_one := cochainPullback_one f
  pull_cup {p q} φ ψ := cochainCup_naturality f p q φ ψ
end SphereOddDegree


