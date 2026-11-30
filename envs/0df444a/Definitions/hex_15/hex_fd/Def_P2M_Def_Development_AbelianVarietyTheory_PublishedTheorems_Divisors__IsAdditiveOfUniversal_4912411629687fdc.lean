-- Prove2me | Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:11.258918+00:00
-- url     : https://prove2.me/theorems/15fd8902-e61f-55e9-82bd-f7caedb3428d
-- title:
--   Is Additive Of Universal
-- statement:
--   Definitions and structural lemmas for Is Additive Of Universal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsAdditiveOfUniversal.lean

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AbDual
variable {S : Scheme.{0}} {A B T Y Z : Over S}
abbrev ev (M : LB (A ⊗ T).left) (a : Y ⟶ A) (t : Y ⟶ T) : LB Y.left := M.pull (lift a t).left
abbrev swap (P : LB (A ⊗ B).left) : LB (B ⊗ A).left := ev P (snd B A) (fst B A)
def evc {M : LB (A ⊗ T).left} (hM : M.IsLB) (a : Y ⟶ A) (t : Y ⟶ T) : Pic Y.left :=
  CechPic.pull (lift a t).left (cls M hM)
variable [GrpObj A] [GrpObj B]
def IsAdditive (M : LB (A ⊗ T).left) : Prop :=
  ∀ (Y : Over S) (a a' : Y ⟶ A) (t : Y ⟶ T), LBIso (ev M (a * a') t) (tens (ev M a t) (ev M a' t))
variable (A B) in

structure IsDual (P : LB (A ⊗ B).left) : Prop where
  isLB : P.IsLB
  additive : IsAdditive P
  zero : Triv (ev P (𝟙 A) (1 : A ⟶ B))
  univ : ∀ (T : Over S) (M : LB (A ⊗ T).left), M.IsLB → IsAdditive M →
    ∃! x : T ⟶ B, LBIso M (ev P (fst A T) (snd A T ≫ x))
variable (A B) in

structure IsPerfect (P : LB (A ⊗ B).left) : Prop where
  isLB : P.IsLB
  zero_left : Triv (ev P (1 : B ⟶ A) (𝟙 B))
  zero_right : Triv (ev P (𝟙 A) (1 : A ⟶ B))
  ker_left : ∀ (T : Over S) (x : T ⟶ A), Triv (ev P (fst T B ≫ x) (snd T B)) → x = 1
  ker_right : ∀ (T : Over S) (x : T ⟶ B), Triv (ev P (fst A T) (snd A T ≫ x)) → x = 1
end GlobalTheory.AbDual


