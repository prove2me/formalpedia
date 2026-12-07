-- Prove2me | Definitions.hex_63.hex_d1.Def_Development_AutomorphicArithmetic_SimultaneousEigenspaces_ExistsIsPullbackGeomFiberBaseChangeTower
-- name    : Development_AutomorphicArithmetic_SimultaneousEigenspaces_ExistsIsPullbackGeomFiberBaseChangeTower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:32:45.41462+00:00
-- url     : https://prove2.me/theorems/63d16770-82c1-5187-82a2-3ae4a80979e6
-- title:
--   Exists Is Pullback Geom Fiber Base Change Tower
-- statement:
--   Definitions and structural lemmas for Exists Is Pullback Geom Fiber Base Change Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SimultaneousEigenspaces/ExistsIsPullbackGeomFiberBaseChangeTower.lean

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV UpperTheory.Gal.Int.Geo TensorProduct
noncomputable section
section Gen
variable {C : Type*} [Category C] [HasPullbacks C] {S A B D X : C}
theorem uu_cond (p : X ⟶ S) (a : A ⟶ S) (b : B ⟶ S) (c : D ⟶ A) (d : D ⟶ B) (w : c ≫ a = d ≫ b)
    (p' : pullback p b ⟶ B) (hp : p' = pullback.snd p b) :
    (pullback.fst p' d ≫ pullback.fst p b) ≫ p = (pullback.snd p' d ≫ c) ≫ a := by
  subst hp
  rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, w]
def uu (p : X ⟶ S) (a : A ⟶ S) (b : B ⟶ S) (c : D ⟶ A) (d : D ⟶ B) (w : c ≫ a = d ≫ b)
    (p' : pullback p b ⟶ B) (hp : p' = pullback.snd p b) : pullback p' d ⟶ pullback p a :=
  pullback.lift (pullback.fst p' d ≫ pullback.fst p b) (pullback.snd p' d ≫ c) (uu_cond p a b c d w p' hp)
end Gen
end


